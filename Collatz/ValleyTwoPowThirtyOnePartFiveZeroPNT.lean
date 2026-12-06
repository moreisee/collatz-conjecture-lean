module

public import Collatz.BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

/-!
# Valley Floor Terras-10 Slice 5/12 (`base = 1073741824`, `W = 30`)

100% pure-kernel reduction slice (`2` branch theorem(s), `2102674` `T10` steps, `fuel = 25`).
-/

@[expose] public section

open BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

namespace ValleyTwoPowThirtyOnePartFiveZeroPNT

private theorem s_0 : checkTerras10BitTree 25 13 16384 1073741951 19683 1289945242 = true := rfl
private theorem s_1 : checkTerras10BitTree 25 11 65536 1073750143 531441 8707196816 = true := rfl
private theorem s_2 : checkTerras10BitTree 25 11 65536 1073782911 177147 2902487512 = true := rfl
private theorem s_3 : checkTerras10BitTree 25 12 32768 1073766527 59049 1934962150 = true := rfl
private theorem s_4 : checkTerras10BitTree 25 11 65536 1073743999 531441 8707146992 = true := rfl
private theorem s_5 : checkTerras10BitTree 25 11 65536 1073776767 177147 2902470904 = true := rfl
private theorem s_6 : checkTerras10BitTree 25 12 32768 1073760383 59049 1934951078 = true := rfl
private theorem s_7 : checkTerras10BitTree 25 10 131072 1073752191 4782969 39182460398 = true := rfl
private theorem s_8 : checkTerras10BitTree 25 10 131072 1073817727 1594323 13061617294 = true := rfl
private theorem s_9 : checkTerras10BitTree 25 11 65536 1073784959 531441 8707479142 = true := rfl
private theorem s_10 : checkTerras10BitTree 25 11 65536 1073768575 531441 8707346282 = true := rfl
private theorem s_11 : checkTerras10BitTree 25 11 65536 1073801343 177147 2902537334 = true := rfl
private theorem s_12 : checkTerras10BitTree 25 13 16384 1073748095 19683 1289952623 = true := rfl
private theorem s_13 : checkTerras10BitTree 25 12 32768 1073756287 59049 1934943697 = true := rfl
private theorem s_14 : checkTerras10BitTree 25 11 65536 1073772671 531441 8707379498 = true := rfl
private theorem s_15 : checkTerras10BitTree 25 11 65536 1073805439 177147 2902548406 = true := rfl
private theorem s_16 : checkTerras10BitTree 25 13 16384 1073742975 19683 1289946472 = true := rfl
private theorem s_17 : checkTerras10BitTree 25 11 65536 1073751167 177147 2902401706 = true := rfl
private theorem s_18 : checkTerras10BitTree 25 11 65536 1073783935 531441 8707470839 = true := rfl
private theorem s_19 : checkTerras10BitTree 25 12 32768 1073767551 59049 1934963995 = true := rfl
private theorem s_20 : checkTerras10BitTree 25 11 65536 1073747071 177147 2902390634 = true := rfl
private theorem s_21 : checkTerras10BitTree 25 11 65536 1073779839 531441 8707437623 = true := rfl
private theorem s_22 : checkTerras10BitTree 25 10 131072 1073763455 1594323 13060957144 = true := rfl
private theorem s_23 : checkTerras10BitTree 25 10 131072 1073828991 4782969 39185262917 = true := rfl
private theorem s_24 : checkTerras10BitTree 25 11 65536 1073796223 531441 8707570483 = true := rfl
private theorem s_25 : checkTerras10BitTree 25 11 65536 1073755263 531441 8707238333 = true := rfl
private theorem s_26 : checkTerras10BitTree 25 11 65536 1073788031 177147 2902501351 = true := rfl
private theorem s_27 : checkTerras10BitTree 25 12 32768 1073771647 59049 1934971376 = true := rfl
private theorem s_28 : checkTerras10BitTree 25 11 65536 1073745023 177147 2902385098 = true := rfl
private theorem s_29 : checkTerras10BitTree 25 11 65536 1073777791 531441 8707421015 = true := rfl
private theorem s_30 : checkTerras10BitTree 25 10 131072 1073761407 1594323 13060932232 = true := rfl
private theorem s_31 : checkTerras10BitTree 25 10 131072 1073826943 4782969 39185188181 = true := rfl
private theorem s_32 : checkTerras10BitTree 25 11 65536 1073794175 531441 8707553875 = true := rfl
private theorem s_33 : checkTerras10BitTree 25 10 131072 1073753215 4782969 39182497760 = true := rfl
private theorem s_34 : checkTerras10BitTree 25 10 131072 1073818751 1594323 13061629748 = true := rfl
private theorem s_35 : checkTerras10BitTree 25 10 131072 1073785983 4782969 39183693502 = true := rfl
private theorem s_36 : checkTerras10BitTree 25 9 262144 1073851519 14348907 58779127480 = true := rfl
private theorem s_37 : checkTerras10BitTree 25 9 262144 1073982591 43046721 176358905801 = true := rfl
private theorem s_38 : checkTerras10BitTree 25 10 131072 1073769599 1594323 13061031877 = true := rfl
private theorem s_39 : checkTerras10BitTree 25 10 131072 1073835135 4782969 39185487116 = true := rfl
private theorem s_40 : checkTerras10BitTree 25 11 65536 1073802367 531441 8707620305 = true := rfl
private theorem s_41 : checkTerras10BitTree 25 10 131072 1073749119 4782969 39182348294 = true := rfl
private theorem s_42 : checkTerras10BitTree 25 10 131072 1073814655 1594323 13061579926 = true := rfl
private theorem s_43 : checkTerras10BitTree 25 11 65536 1073781887 531441 8707454230 = true := rfl
private theorem s_44 : checkTerras10BitTree 25 11 65536 1073765503 531441 8707321370 = true := rfl
private theorem s_45 : checkTerras10BitTree 25 11 65536 1073798271 177147 2902529030 = true := rfl
private theorem s_46 : checkTerras10BitTree 25 12 32768 1073757311 59049 1934945542 = true := rfl
private theorem s_47 : checkTerras10BitTree 25 11 65536 1073773695 177147 2902462600 = true := rfl
private theorem s_48 : checkTerras10BitTree 25 11 65536 1073806463 531441 8707653521 = true := rfl
private theorem s_49 : checkTerras10BitTree 25 10 131072 1073742463 1594323 13060701802 = true := rfl
private theorem s_50 : checkTerras10BitTree 25 10 131072 1073807999 4782969 39184496891 = true := rfl
private theorem s_51 : checkTerras10BitTree 25 11 65536 1073775231 531441 8707400255 = true := rfl
private theorem s_52 : checkTerras10BitTree 25 10 131072 1073758847 4782969 39182703277 = true := rfl
private theorem s_53 : checkTerras10BitTree 25 9 262144 1073824383 43046721 176332926428 = true := rfl
private theorem s_54 : checkTerras10BitTree 25 9 262144 1073955455 14348907 58784816596 = true := rfl
private theorem s_55 : checkTerras10BitTree 25 10 131072 1073791615 1594323 13061299673 = true := rfl
private theorem s_56 : checkTerras10BitTree 25 10 131072 1073857151 4782969 39186290504 = true := rfl
private theorem s_57 : checkTerras10BitTree 25 11 65536 1073750655 531441 8707200965 = true := rfl
private theorem s_58 : checkTerras10BitTree 25 11 65536 1073783423 177147 2902488895 = true := rfl
private theorem s_59 : checkTerras10BitTree 25 11 65536 1073767039 531441 8707333825 = true := rfl
private theorem s_60 : checkTerras10BitTree 25 10 131072 1073799807 4782969 39184197956 = true := rfl
private theorem s_61 : checkTerras10BitTree 25 10 131072 1073865343 1594323 13062196480 = true := rfl
private theorem s_62 : checkTerras10BitTree 25 11 65536 1073746559 177147 2902389250 = true := rfl
private theorem s_63 : checkTerras10BitTree 25 11 65536 1073779327 531441 8707433471 = true := rfl
private theorem s_64 : checkTerras10BitTree 25 12 32768 1073762943 59049 1934955691 = true := rfl
private theorem s_65 : checkTerras10BitTree 25 11 65536 1073754751 531441 8707234180 = true := rfl
private theorem s_66 : checkTerras10BitTree 25 10 131072 1073787519 1594323 13061249851 = true := rfl
private theorem s_67 : checkTerras10BitTree 25 10 131072 1073853055 4782969 39186141038 = true := rfl
private theorem s_68 : checkTerras10BitTree 25 11 65536 1073771135 177147 2902455680 = true := rfl
private theorem s_69 : checkTerras10BitTree 25 11 65536 1073803903 531441 8707632761 = true := rfl
private theorem s_70 : checkTerras10BitTree 25 12 32768 1073744511 59049 1934922476 = true := rfl
private theorem s_71 : checkTerras10BitTree 25 11 65536 1073760895 177147 2902428001 = true := rfl
private theorem s_72 : checkTerras10BitTree 25 11 65536 1073793663 531441 8707549724 = true := rfl
private theorem s_73 : checkTerras10BitTree 25 11 65536 1073752703 531441 8707217573 = true := rfl
private theorem s_74 : checkTerras10BitTree 25 11 65536 1073785471 177147 2902494431 = true := rfl
private theorem s_75 : checkTerras10BitTree 25 11 65536 1073769087 531441 8707350433 = true := rfl
private theorem s_76 : checkTerras10BitTree 25 10 131072 1073801855 4782969 39184272692 = true := rfl
private theorem s_77 : checkTerras10BitTree 25 10 131072 1073867391 1594323 13062221392 = true := rfl
private theorem s_78 : checkTerras10BitTree 25 13 16384 1073748607 19683 1289953238 = true := rfl
private theorem s_79 : checkTerras10BitTree 25 11 65536 1073756799 531441 8707250789 = true := rfl
private theorem s_80 : checkTerras10BitTree 25 11 65536 1073789567 177147 2902505503 = true := rfl
private theorem s_81 : checkTerras10BitTree 25 12 32768 1073773183 59049 1934974144 = true := rfl
private theorem s_82 : checkTerras10BitTree 25 11 65536 1073743487 177147 2902380946 = true := rfl
private theorem s_83 : checkTerras10BitTree 25 11 65536 1073776255 531441 8707408559 = true := rfl
private theorem s_84 : checkTerras10BitTree 25 10 131072 1073759871 1594323 13060913548 = true := rfl
private theorem s_85 : checkTerras10BitTree 25 10 131072 1073825407 4782969 39185132129 = true := rfl
private theorem s_86 : checkTerras10BitTree 25 11 65536 1073792639 531441 8707541419 = true := rfl
private theorem s_87 : checkTerras10BitTree 25 10 131072 1073751679 4782969 39182441708 = true := rfl
private theorem s_88 : checkTerras10BitTree 25 10 131072 1073817215 1594323 13061611064 = true := rfl
private theorem s_89 : checkTerras10BitTree 25 10 131072 1073784447 4782969 39183637450 = true := rfl
private theorem s_90 : checkTerras10BitTree 25 9 262144 1073849983 14348907 58779043402 = true := rfl
private theorem s_91 : checkTerras10BitTree 25 9 262144 1073981055 43046721 176358653567 = true := rfl
private theorem s_92 : checkTerras10BitTree 25 10 131072 1073768063 1594323 13061013193 = true := rfl
private theorem s_93 : checkTerras10BitTree 25 10 131072 1073833599 4782969 39185431064 = true := rfl
private theorem s_94 : checkTerras10BitTree 25 11 65536 1073800831 531441 8707607849 = true := rfl
private theorem s_95 : checkTerras10BitTree 25 10 131072 1073747583 4782969 39182292242 = true := rfl
private theorem s_96 : checkTerras10BitTree 25 10 131072 1073813119 1594323 13061561242 = true := rfl
private theorem s_97 : checkTerras10BitTree 25 11 65536 1073780351 531441 8707441774 = true := rfl
private theorem s_98 : checkTerras10BitTree 25 11 65536 1073763967 531441 8707308914 = true := rfl
private theorem s_99 : checkTerras10BitTree 25 11 65536 1073796735 177147 2902524878 = true := rfl
private theorem s_100 : checkTerras10BitTree 25 12 32768 1073755775 59049 1934942774 = true := rfl
private theorem s_101 : checkTerras10BitTree 25 11 65536 1073772159 177147 2902458448 = true := rfl
private theorem s_102 : checkTerras10BitTree 25 11 65536 1073804927 531441 8707641065 = true := rfl
private theorem s_103 : checkTerras10BitTree 25 10 131072 1073745535 4782969 39182217506 = true := rfl
private theorem s_104 : checkTerras10BitTree 25 10 131072 1073811071 1594323 13061536330 = true := rfl
private theorem s_105 : checkTerras10BitTree 25 11 65536 1073778303 531441 8707425166 = true := rfl
private theorem s_106 : checkTerras10BitTree 25 9 262144 1073761919 14348907 58774223065 = true := rfl
private theorem s_107 : checkTerras10BitTree 25 9 262144 1073892991 43046721 176344192556 = true := rfl
private theorem s_108 : checkTerras10BitTree 25 10 131072 1073827455 4782969 39185206861 = true := rfl
private theorem s_109 : checkTerras10BitTree 25 10 131072 1073794687 4782969 39184011119 = true := rfl
private theorem s_110 : checkTerras10BitTree 25 10 131072 1073860223 1594323 13062134201 = true := rfl
private theorem s_111 : checkTerras10BitTree 25 10 131072 1073753727 4782969 39182516441 = true := rfl
private theorem s_112 : checkTerras10BitTree 25 10 131072 1073819263 1594323 13061635975 = true := rfl
private theorem s_113 : checkTerras10BitTree 25 10 131072 1073786495 4782969 39183712183 = true := rfl
private theorem s_114 : checkTerras10BitTree 25 9 262144 1073852031 43046721 176337466505 = true := rfl
private theorem s_115 : checkTerras10BitTree 25 9 262144 1073983103 14348907 58786329955 = true := rfl
private theorem s_116 : checkTerras10BitTree 25 9 262144 1073770111 129140163 528972043211 = true := rfl
private theorem s_117 : checkTerras10BitTree 25 9 262144 1073901183 43046721 176345537764 = true := rfl
private theorem s_118 : checkTerras10BitTree 25 9 262144 1073835647 43046721 176334776084 = true := rfl
private theorem s_119 : checkTerras10BitTree 25 9 262144 1073966719 14348907 58785433148 = true := rfl
private theorem s_120 : checkTerras10BitTree 25 10 131072 1073802879 4782969 39184310054 = true := rfl
private theorem s_121 : checkTerras10BitTree 25 9 262144 1073868415 14348907 58780052308 = true := rfl
private theorem s_122 : checkTerras10BitTree 25 9 262144 1073999487 43046721 176361680285 = true := rfl
private theorem s_123 : checkTerras10BitTree 25 11 65536 1073749631 531441 8707192661 = true := rfl
private theorem s_124 : checkTerras10BitTree 25 11 65536 1073782399 177147 2902486127 = true := rfl
private theorem s_125 : checkTerras10BitTree 25 11 65536 1073766015 531441 8707325521 = true := rfl
private theorem s_126 : checkTerras10BitTree 25 10 131072 1073798783 4782969 39184160588 = true := rfl
private theorem s_127 : checkTerras10BitTree 25 10 131072 1073864319 1594323 13062184024 = true := rfl
private theorem s_128 : checkTerras10BitTree 25 10 131072 1073757823 4782969 39182665909 = true := rfl
private theorem s_129 : checkTerras10BitTree 25 9 262144 1073823359 43046721 176332758272 = true := rfl
private theorem s_130 : checkTerras10BitTree 25 9 262144 1073954431 14348907 58784760544 = true := rfl
private theorem s_131 : checkTerras10BitTree 25 10 131072 1073790591 1594323 13061287217 = true := rfl
private theorem s_132 : checkTerras10BitTree 25 10 131072 1073856127 4782969 39186253136 = true := rfl
private theorem s_133 : checkTerras10BitTree 25 11 65536 1073774207 531441 8707391951 = true := rfl
private theorem s_134 : checkTerras10BitTree 25 10 131072 1073806975 4782969 39184459523 = true := rfl
private theorem s_135 : checkTerras10BitTree 25 10 131072 1073872511 1594323 13062283669 = true := rfl
private theorem s_136 : checkTerras10BitTree 25 11 65536 1073741887 177147 2902376623 = true := rfl
private theorem s_137 : checkTerras10BitTree 25 11 65536 1073774655 531441 8707395590 = true := rfl
private theorem s_138 : checkTerras10BitTree 25 12 32768 1073758271 59049 1934947273 = true := rfl
private theorem s_139 : checkTerras10BitTree 25 13 16384 1073750079 19683 1289955007 = true := rfl
private theorem s_140 : checkTerras10BitTree 25 11 65536 1073743935 531441 8707146475 = true := rfl
private theorem s_141 : checkTerras10BitTree 25 10 131072 1073776703 4782969 39183354881 = true := rfl
private theorem s_142 : checkTerras10BitTree 25 10 131072 1073842239 1594323 13061915455 = true := rfl
private theorem s_143 : checkTerras10BitTree 25 11 65536 1073760319 177147 2902426445 = true := rfl
private theorem s_144 : checkTerras10BitTree 25 11 65536 1073793087 531441 8707545056 = true := rfl
private theorem s_145 : checkTerras10BitTree 25 12 32768 1073752127 59049 1934936201 = true := rfl
private theorem s_146 : checkTerras10BitTree 25 11 65536 1073768511 531441 8707345766 = true := rfl
private theorem s_147 : checkTerras10BitTree 25 11 65536 1073801279 177147 2902537162 = true := rfl
private theorem s_148 : checkTerras10BitTree 25 12 32768 1073748031 59049 1934928820 = true := rfl
private theorem s_149 : checkTerras10BitTree 25 11 65536 1073764415 177147 2902437517 = true := rfl
private theorem s_150 : checkTerras10BitTree 25 11 65536 1073797183 531441 8707578272 = true := rfl
private theorem s_151 : checkTerras10BitTree 25 13 16384 1073756223 19683 1289962388 = true := rfl
private theorem s_152 : checkTerras10BitTree 25 13 16384 1073749055 19683 1289953777 = true := rfl
private theorem s_153 : checkTerras10BitTree 25 12 32768 1073757247 59049 1934945428 = true := rfl
private theorem s_154 : checkTerras10BitTree 25 11 65536 1073773631 177147 2902462429 = true := rfl
private theorem s_155 : checkTerras10BitTree 25 11 65536 1073806399 531441 8707653008 = true := rfl
private theorem s_156 : checkTerras10BitTree 25 12 32768 1073742143 59049 1934918209 = true := rfl
private theorem s_157 : checkTerras10BitTree 25 11 65536 1073758527 531441 8707264802 = true := rfl
private theorem s_158 : checkTerras10BitTree 25 11 65536 1073791295 177147 2902510174 = true := rfl
private theorem s_159 : checkTerras10BitTree 25 11 65536 1073750335 177147 2902399457 = true := rfl
private theorem s_160 : checkTerras10BitTree 25 11 65536 1073783103 531441 8707464092 = true := rfl
private theorem s_161 : checkTerras10BitTree 25 10 131072 1073766719 4782969 39182990543 = true := rfl
private theorem s_162 : checkTerras10BitTree 25 10 131072 1073832255 1594323 13061794009 = true := rfl
private theorem s_163 : checkTerras10BitTree 25 11 65536 1073799487 531441 8707596952 = true := rfl
private theorem s_164 : checkTerras10BitTree 25 11 65536 1073746239 531441 8707165156 = true := rfl
private theorem s_165 : checkTerras10BitTree 25 10 131072 1073779007 1594323 13061146315 = true := rfl
private theorem s_166 : checkTerras10BitTree 25 10 131072 1073844543 4782969 39185830430 = true := rfl
private theorem s_167 : checkTerras10BitTree 25 11 65536 1073762623 177147 2902432672 = true := rfl
private theorem s_168 : checkTerras10BitTree 25 11 65536 1073795391 531441 8707563737 = true := rfl
private theorem s_169 : checkTerras10BitTree 25 11 65536 1073754431 531441 8707231586 = true := rfl
private theorem s_170 : checkTerras10BitTree 25 10 131072 1073787199 1594323 13061245960 = true := rfl
private theorem s_171 : checkTerras10BitTree 25 10 131072 1073852735 4782969 39186129365 = true := rfl
private theorem s_172 : checkTerras10BitTree 25 10 131072 1073770815 4782969 39183140009 = true := rfl
private theorem s_173 : checkTerras10BitTree 25 10 131072 1073836351 1594323 13061843831 = true := rfl
private theorem s_174 : checkTerras10BitTree 25 10 131072 1073803583 4782969 39184335751 = true := rfl
private theorem s_175 : checkTerras10BitTree 25 9 262144 1073869119 43046721 176340272561 = true := rfl
private theorem s_176 : checkTerras10BitTree 25 9 262144 1074000191 14348907 58787265307 = true := rfl
private theorem s_177 : checkTerras10BitTree 25 13 16384 1073744191 19683 1289947933 = true := rfl
private theorem s_178 : checkTerras10BitTree 25 12 32768 1073752383 59049 1934936662 = true := rfl
private theorem s_179 : checkTerras10BitTree 25 11 65536 1073768767 177147 2902449280 = true := rfl
private theorem s_180 : checkTerras10BitTree 25 11 65536 1073801535 531441 8707613561 = true := rfl
private theorem s_181 : checkTerras10BitTree 25 11 65536 1073748287 531441 8707181764 = true := rfl
private theorem s_182 : checkTerras10BitTree 25 10 131072 1073781055 1594323 13061171227 = true := rfl
private theorem s_183 : checkTerras10BitTree 25 10 131072 1073846591 4782969 39185905166 = true := rfl
private theorem s_184 : checkTerras10BitTree 25 11 65536 1073764671 177147 2902438208 = true := rfl
private theorem s_185 : checkTerras10BitTree 25 11 65536 1073797439 531441 8707580345 = true := rfl
private theorem s_186 : checkTerras10BitTree 25 12 32768 1073756479 59049 1934944043 = true := rfl
private theorem s_187 : checkTerras10BitTree 25 11 65536 1073772863 531441 8707381055 = true := rfl
private theorem s_188 : checkTerras10BitTree 25 11 65536 1073805631 177147 2902548925 = true := rfl
private theorem s_189 : checkTerras10BitTree 25 13 16384 1073743167 19683 1289946703 = true := rfl
private theorem s_190 : checkTerras10BitTree 25 12 32768 1073751359 59049 1934934817 = true := rfl
private theorem s_191 : checkTerras10BitTree 25 11 65536 1073767743 531441 8707339538 = true := rfl
private theorem s_192 : checkTerras10BitTree 25 11 65536 1073800511 177147 2902535086 = true := rfl
private theorem s_193 : checkTerras10BitTree 25 12 32768 1073745215 59049 1934923745 = true := rfl
private theorem s_194 : checkTerras10BitTree 25 11 65536 1073761599 531441 8707289714 = true := rfl
private theorem s_195 : checkTerras10BitTree 25 11 65536 1073794367 177147 2902518478 = true := rfl
private theorem s_196 : checkTerras10BitTree 25 11 65536 1073753407 177147 2902407761 = true := rfl
private theorem s_197 : checkTerras10BitTree 25 11 65536 1073786175 531441 8707489004 = true := rfl
private theorem s_198 : checkTerras10BitTree 25 10 131072 1073769791 4782969 39183102647 = true := rfl
private theorem s_199 : checkTerras10BitTree 25 10 131072 1073835327 1594323 13061831377 = true := rfl
private theorem s_200 : checkTerras10BitTree 25 11 65536 1073802559 531441 8707621864 = true := rfl
private theorem s_201 : checkTerras10BitTree 25 13 16384 1073749311 19683 1289954084 = true := rfl
private theorem s_202 : checkTerras10BitTree 25 11 65536 1073757503 177147 2902418833 = true := rfl
private theorem s_203 : checkTerras10BitTree 25 11 65536 1073790271 531441 8707522220 = true := rfl
private theorem s_204 : checkTerras10BitTree 25 12 32768 1073773887 59049 1934975413 = true := rfl
private theorem s_205 : checkTerras10BitTree 25 13 16384 1073742655 19683 1289946088 = true := rfl
private theorem s_206 : checkTerras10BitTree 25 11 65536 1073750847 177147 2902400842 = true := rfl
private theorem s_207 : checkTerras10BitTree 25 11 65536 1073783615 531441 8707468247 = true := rfl
private theorem s_208 : checkTerras10BitTree 25 12 32768 1073767231 59049 1934963419 = true := rfl
private theorem s_209 : checkTerras10BitTree 25 11 65536 1073744703 177147 2902384234 = true := rfl
private theorem s_210 : checkTerras10BitTree 25 11 65536 1073777471 531441 8707418423 = true := rfl
private theorem s_211 : checkTerras10BitTree 25 12 32768 1073761087 59049 1934952347 = true := rfl
private theorem s_212 : checkTerras10BitTree 25 11 65536 1073752895 531441 8707219132 = true := rfl
private theorem s_213 : checkTerras10BitTree 25 10 131072 1073785663 1594323 13061227279 = true := rfl
private theorem s_214 : checkTerras10BitTree 25 10 131072 1073851199 4782969 39186073322 = true := rfl
private theorem s_215 : checkTerras10BitTree 25 11 65536 1073769279 177147 2902450664 = true := rfl
private theorem s_216 : checkTerras10BitTree 25 11 65536 1073802047 531441 8707617713 = true := rfl
private theorem s_217 : checkTerras10BitTree 25 13 16384 1073748799 19683 1289953469 = true := rfl
private theorem s_218 : checkTerras10BitTree 25 12 32768 1073756991 59049 1934944966 = true := rfl
private theorem s_219 : checkTerras10BitTree 25 11 65536 1073773375 177147 2902461736 = true := rfl
private theorem s_220 : checkTerras10BitTree 25 11 65536 1073806143 531441 8707650929 = true := rfl
private theorem s_221 : checkTerras10BitTree 25 11 65536 1073749823 531441 8707194224 = true := rfl
private theorem s_222 : checkTerras10BitTree 25 11 65536 1073782591 177147 2902486648 = true := rfl
private theorem s_223 : checkTerras10BitTree 25 12 32768 1073766207 59049 1934961574 = true := rfl
private theorem s_224 : checkTerras10BitTree 25 13 16384 1073758015 19683 1289964541 = true := rfl

/-- Pure-kernel Terras-10 branch certificate (`rem = 18`, `1330555` `T10` steps). -/
theorem w30_br_4323 : checkTerras10BitTree 25 18 512 1073741951 6561 13759415912 = true :=
  (checkTerras10BitTree_step_even 25 17 512 1073741951 6561 13759415912 rfl (checkTerras10BitTree_step_even 25 16 1024 1073741951 6561 6879707956 rfl (checkTerras10BitTree_step_even 25 15 2048 1073741951 6561 3439853978 rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 1073741951 6561 1719926989 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 1073741951 19683 2579890484 rfl s_0 (checkTerras10BitTree_step_odd 25 12 16384 1073750143 59049 3869865251 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073750143 177147 5804797877 rfl s_1 s_2) s_3))) (checkTerras10BitTree_step_odd 25 14 4096 1073743999 19683 5159790809 rfl (checkTerras10BitTree_step_even 25 13 8192 1073743999 59049 7739686214 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073743999 59049 3869843107 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073743999 177147 5804764661 rfl s_4 s_5) s_6) (checkTerras10BitTree_step_odd 25 12 16384 1073752191 177147 11609617895 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073752191 531441 17414426843 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073752191 1594323 26121640265 rfl s_7 s_8) s_9) (checkTerras10BitTree_step_odd 25 11 32768 1073768575 177147 5804897521 rfl s_10 s_11))) (checkTerras10BitTree_step_even 25 13 8192 1073748095 19683 2579905246 rfl s_12 (checkTerras10BitTree_step_even 25 12 16384 1073756287 59049 3869887394 rfl s_13 (checkTerras10BitTree_step_odd 25 11 32768 1073772671 177147 5804919665 rfl s_14 s_15))))) (checkTerras10BitTree_step_even 25 15 2048 1073742975 19683 10319571776 rfl (checkTerras10BitTree_step_even 25 14 4096 1073742975 19683 5159785888 rfl (checkTerras10BitTree_step_even 25 13 8192 1073742975 19683 2579892944 rfl s_16 (checkTerras10BitTree_step_odd 25 12 16384 1073751167 59049 3869868941 rfl (checkTerras10BitTree_step_even 25 11 32768 1073751167 177147 5804803412 rfl s_17 s_18) s_19)) (checkTerras10BitTree_step_odd 25 13 8192 1073747071 59049 7739708357 rfl (checkTerras10BitTree_step_even 25 12 16384 1073747071 177147 11609562536 rfl (checkTerras10BitTree_step_even 25 11 32768 1073747071 177147 5804781268 rfl s_20 s_21) (checkTerras10BitTree_step_odd 25 11 32768 1073763455 531441 17414609525 rfl (checkTerras10BitTree_step_even 25 10 65536 1073763455 1594323 26121914288 rfl s_22 s_23) s_24)) (checkTerras10BitTree_step_odd 25 12 16384 1073755263 59049 3869883703 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073755263 177147 5804825555 rfl s_25 s_26) s_27))) (checkTerras10BitTree_step_odd 25 14 4096 1073745023 59049 15479387189 rfl (checkTerras10BitTree_step_even 25 13 8192 1073745023 177147 23219080784 rfl (checkTerras10BitTree_step_even 25 12 16384 1073745023 177147 11609540392 rfl (checkTerras10BitTree_step_even 25 11 32768 1073745023 177147 5804770196 rfl s_28 s_29) (checkTerras10BitTree_step_odd 25 11 32768 1073761407 531441 17414576309 rfl (checkTerras10BitTree_step_even 25 10 65536 1073761407 1594323 26121864464 rfl s_30 s_31) s_32)) (checkTerras10BitTree_step_odd 25 12 16384 1073753215 531441 34828886897 rfl (checkTerras10BitTree_step_even 25 11 32768 1073753215 1594323 52243330346 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073753215 1594323 26121665173 rfl s_33 s_34) (checkTerras10BitTree_step_even 25 10 65536 1073785983 4782969 78367387004 rfl s_35 (checkTerras10BitTree_step_even 25 9 131072 1073851519 14348907 117558254960 rfl s_36 s_37))) (checkTerras10BitTree_step_odd 25 11 32768 1073769599 531441 17414709169 rfl (checkTerras10BitTree_step_even 25 10 65536 1073769599 1594323 26122063754 rfl s_38 s_39) s_40))) (checkTerras10BitTree_step_odd 25 13 8192 1073749119 59049 7739723119 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073749119 177147 11609584679 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073749119 531441 17414377019 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073749119 1594323 26121565529 rfl s_41 s_42) s_43) (checkTerras10BitTree_step_odd 25 11 32768 1073765503 177147 5804880913 rfl s_44 s_45)) (checkTerras10BitTree_step_even 25 12 16384 1073757311 59049 3869891084 rfl s_46 (checkTerras10BitTree_step_even 25 11 32768 1073773695 177147 5804925200 rfl s_47 s_48)))))) (checkTerras10BitTree_step_even 25 16 1024 1073742463 19683 20639133710 rfl (checkTerras10BitTree_step_odd 25 15 2048 1073742463 19683 10319566855 rfl (checkTerras10BitTree_step_odd 25 14 4096 1073742463 59049 15479350283 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073742463 177147 23219025425 rfl (checkTerras10BitTree_step_even 25 12 16384 1073742463 531441 34828538138 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073742463 531441 17414269069 rfl (checkTerras10BitTree_step_even 25 10 65536 1073742463 1594323 26121403604 rfl s_49 s_50) s_51) (checkTerras10BitTree_step_odd 25 11 32768 1073758847 1594323 52243604369 rfl (checkTerras10BitTree_step_even 25 10 65536 1073758847 4782969 78365406554 rfl s_52 (checkTerras10BitTree_step_odd 25 9 131072 1073824383 14348907 117555284285 rfl s_53 s_54)) (checkTerras10BitTree_step_even 25 10 65536 1073791615 1594323 26122599346 rfl s_55 s_56))) (checkTerras10BitTree_step_even 25 12 16384 1073750655 177147 11609601286 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073750655 177147 5804800643 rfl s_57 s_58) (checkTerras10BitTree_step_even 25 11 32768 1073767039 531441 17414667650 rfl s_59 (checkTerras10BitTree_step_odd 25 10 65536 1073799807 1594323 26122798637 rfl s_60 s_61)))) (checkTerras10BitTree_step_even 25 13 8192 1073746559 59049 7739704666 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073746559 59049 3869852333 rfl (checkTerras10BitTree_step_even 25 11 32768 1073746559 177147 5804778500 rfl s_62 s_63) s_64) (checkTerras10BitTree_step_odd 25 12 16384 1073754751 177147 11609645573 rfl (checkTerras10BitTree_step_even 25 11 32768 1073754751 531441 17414468360 rfl s_65 (checkTerras10BitTree_step_even 25 10 65536 1073787519 1594323 26122499702 rfl s_66 s_67)) (checkTerras10BitTree_step_even 25 11 32768 1073771135 177147 5804911360 rfl s_68 s_69)))) (checkTerras10BitTree_step_odd 25 14 4096 1073744511 19683 5159793269 rfl (checkTerras10BitTree_step_even 25 13 8192 1073744511 59049 7739689904 rfl (checkTerras10BitTree_step_even 25 12 16384 1073744511 59049 3869844952 rfl s_70 (checkTerras10BitTree_step_even 25 11 32768 1073760895 177147 5804856002 rfl s_71 s_72)) (checkTerras10BitTree_step_even 25 12 16384 1073752703 177147 11609623430 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073752703 177147 5804811715 rfl s_73 s_74) (checkTerras10BitTree_step_even 25 11 32768 1073769087 531441 17414700866 rfl s_75 (checkTerras10BitTree_step_odd 25 10 65536 1073801855 1594323 26122848461 rfl s_76 s_77)))) (checkTerras10BitTree_step_even 25 13 8192 1073748607 19683 2579906476 rfl s_78 (checkTerras10BitTree_step_odd 25 12 16384 1073756799 59049 3869889239 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073756799 177147 5804833859 rfl s_79 s_80) s_81)))) (checkTerras10BitTree_step_even 25 15 2048 1073743487 59049 30958730090 rfl (checkTerras10BitTree_step_odd 25 14 4096 1073743487 59049 15479365045 rfl (checkTerras10BitTree_step_even 25 13 8192 1073743487 177147 23219047568 rfl (checkTerras10BitTree_step_even 25 12 16384 1073743487 177147 11609523784 rfl (checkTerras10BitTree_step_even 25 11 32768 1073743487 177147 5804761892 rfl s_82 s_83) (checkTerras10BitTree_step_odd 25 11 32768 1073759871 531441 17414551397 rfl (checkTerras10BitTree_step_even 25 10 65536 1073759871 1594323 26121827096 rfl s_84 s_85) s_86)) (checkTerras10BitTree_step_odd 25 12 16384 1073751679 531441 34828837073 rfl (checkTerras10BitTree_step_even 25 11 32768 1073751679 1594323 52243255610 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073751679 1594323 26121627805 rfl s_87 s_88) (checkTerras10BitTree_step_even 25 10 65536 1073784447 4782969 78367274900 rfl s_89 (checkTerras10BitTree_step_even 25 9 131072 1073849983 14348907 117558086804 rfl s_90 s_91))) (checkTerras10BitTree_step_odd 25 11 32768 1073768063 531441 17414684257 rfl (checkTerras10BitTree_step_even 25 10 65536 1073768063 1594323 26122026386 rfl s_92 s_93) s_94))) (checkTerras10BitTree_step_odd 25 13 8192 1073747583 59049 7739712047 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073747583 177147 11609568071 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073747583 531441 17414352107 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073747583 1594323 26121528161 rfl s_95 s_96) s_97) (checkTerras10BitTree_step_odd 25 11 32768 1073763967 177147 5804872609 rfl s_98 s_99)) (checkTerras10BitTree_step_even 25 12 16384 1073755775 59049 3869885548 rfl s_100 (checkTerras10BitTree_step_even 25 11 32768 1073772159 177147 5804916896 rfl s_101 s_102)))) (checkTerras10BitTree_step_odd 25 14 4096 1073745535 177147 46438183709 rfl (checkTerras10BitTree_step_even 25 13 8192 1073745535 531441 69657275564 rfl (checkTerras10BitTree_step_even 25 12 16384 1073745535 531441 34828637782 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073745535 531441 17414318891 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073745535 1594323 26121478337 rfl s_103 s_104) s_105) (checkTerras10BitTree_step_odd 25 11 32768 1073761919 1594323 52243753835 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073761919 4782969 78365630753 rfl (checkTerras10BitTree_step_even 25 9 131072 1073761919 14348907 117548446130 rfl s_106 s_107) s_108) (checkTerras10BitTree_step_odd 25 10 65536 1073794687 1594323 26122674079 rfl s_109 s_110))) (checkTerras10BitTree_step_even 25 12 16384 1073753727 1594323 104486710508 rfl (checkTerras10BitTree_step_even 25 11 32768 1073753727 1594323 52243355254 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073753727 1594323 26121677627 rfl s_111 s_112) (checkTerras10BitTree_step_even 25 10 65536 1073786495 4782969 78367424366 rfl s_113 (checkTerras10BitTree_step_odd 25 9 131072 1073852031 14348907 117558311003 rfl s_114 s_115))) (checkTerras10BitTree_step_odd 25 11 32768 1073770111 4782969 156732457247 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073770111 14348907 235098685871 rfl (checkTerras10BitTree_step_odd 25 9 131072 1073770111 43046721 352648028807 rfl s_116 s_117) (checkTerras10BitTree_step_odd 25 9 131072 1073835647 14348907 117556517389 rfl s_118 s_119)) (checkTerras10BitTree_step_even 25 10 65536 1073802879 4782969 78368620108 rfl s_120 (checkTerras10BitTree_step_even 25 9 131072 1073868415 14348907 117560104616 rfl s_121 s_122))))) (checkTerras10BitTree_step_even 25 13 8192 1073749631 177147 23219180428 rfl (checkTerras10BitTree_step_even 25 12 16384 1073749631 177147 11609590214 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073749631 177147 5804795107 rfl s_123 s_124) (checkTerras10BitTree_step_even 25 11 32768 1073766015 531441 17414651042 rfl s_125 (checkTerras10BitTree_step_odd 25 10 65536 1073798783 1594323 26122773725 rfl s_126 s_127))) (checkTerras10BitTree_step_odd 25 12 16384 1073757823 531441 34829036363 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073757823 1594323 52243554545 rfl (checkTerras10BitTree_step_even 25 10 65536 1073757823 4782969 78365331818 rfl s_128 (checkTerras10BitTree_step_odd 25 9 131072 1073823359 14348907 117555172181 rfl s_129 s_130)) (checkTerras10BitTree_step_even 25 10 65536 1073790591 1594323 26122574434 rfl s_131 s_132)) (checkTerras10BitTree_step_even 25 11 32768 1073774207 531441 17414783902 rfl s_133 (checkTerras10BitTree_step_odd 25 10 65536 1073806975 1594323 26122973015 rfl s_134 s_135))))))))

/-- Pure-kernel Terras-10 branch certificate (`rem = 19`, `772119` `T10` steps). -/
theorem w30_br_3722 : checkTerras10BitTree 25 19 256 1073741887 729 3057647798 = true :=
  (checkTerras10BitTree_step_even 25 18 256 1073741887 729 3057647798 rfl (checkTerras10BitTree_step_odd_prune 25 17 512 1073741887 729 1528823899 rfl rfl rfl (checkTerras10BitTree_step_odd 25 16 1024 1073741887 2187 2293235849 rfl (checkTerras10BitTree_step_even 25 15 2048 1073741887 6561 3439853774 rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 1073741887 6561 1719926887 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 1073741887 19683 2579890331 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073741887 59049 3869835497 rfl (checkTerras10BitTree_step_even 25 11 32768 1073741887 177147 5804753246 rfl s_136 s_137) s_138) s_139)) (checkTerras10BitTree_step_odd 25 14 4096 1073743935 19683 5159790503 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073743935 59049 7739685755 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073743935 177147 11609528633 rfl (checkTerras10BitTree_step_even 25 11 32768 1073743935 531441 17414292950 rfl s_140 (checkTerras10BitTree_step_odd 25 10 65536 1073776703 1594323 26122236587 rfl s_141 s_142)) (checkTerras10BitTree_step_even 25 11 32768 1073760319 177147 5804852890 rfl s_143 s_144)) (checkTerras10BitTree_step_even 25 12 16384 1073752127 59049 3869872402 rfl s_145 (checkTerras10BitTree_step_odd 25 11 32768 1073768511 177147 5804897177 rfl s_146 s_147))) (checkTerras10BitTree_step_odd 25 13 8192 1073748031 19683 2579905093 rfl (checkTerras10BitTree_step_even 25 12 16384 1073748031 59049 3869857640 rfl s_148 (checkTerras10BitTree_step_even 25 11 32768 1073764415 177147 5804875034 rfl s_149 s_150)) s_151))) (checkTerras10BitTree_step_even_prune 25 15 2048 1073742911 2187 1146619018 rfl rfl rfl (checkTerras10BitTree_step_even_prune 25 14 4096 1073744959 6561 1719931808 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 1073749055 19683 2579907554 rfl s_152 (checkTerras10BitTree_step_even 25 12 16384 1073757247 59049 3869890856 rfl s_153 (checkTerras10BitTree_step_even 25 11 32768 1073773631 177147 5804924858 rfl s_154 s_155))))))) (checkTerras10BitTree_step_odd 25 17 512 1073742143 2187 4586472791 rfl (checkTerras10BitTree_step_odd 25 16 1024 1073742143 6561 6879709187 rfl (checkTerras10BitTree_step_odd 25 15 2048 1073742143 19683 10319563781 rfl (checkTerras10BitTree_step_even 25 14 4096 1073742143 59049 15479345672 rfl (checkTerras10BitTree_step_even 25 13 8192 1073742143 59049 7739672836 rfl (checkTerras10BitTree_step_even 25 12 16384 1073742143 59049 3869836418 rfl s_156 (checkTerras10BitTree_step_odd 25 11 32768 1073758527 177147 5804843201 rfl s_157 s_158)) (checkTerras10BitTree_step_even 25 12 16384 1073750335 177147 11609597828 rfl (checkTerras10BitTree_step_even 25 11 32768 1073750335 177147 5804798914 rfl s_159 s_160) (checkTerras10BitTree_step_odd 25 11 32768 1073766719 531441 17414662463 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073766719 1594323 26121993695 rfl s_161 s_162) s_163))) (checkTerras10BitTree_step_even 25 13 8192 1073746239 177147 23219107082 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073746239 177147 11609553541 rfl (checkTerras10BitTree_step_even 25 11 32768 1073746239 531441 17414330312 rfl s_164 (checkTerras10BitTree_step_even 25 10 65536 1073779007 1594323 26122292630 rfl s_165 s_166)) (checkTerras10BitTree_step_even 25 11 32768 1073762623 177147 5804865344 rfl s_167 s_168)) (checkTerras10BitTree_step_even 25 12 16384 1073754431 531441 34828926344 rfl (checkTerras10BitTree_step_even 25 11 32768 1073754431 531441 17414463172 rfl s_169 (checkTerras10BitTree_step_even 25 10 65536 1073787199 1594323 26122491920 rfl s_170 s_171)) (checkTerras10BitTree_step_even 25 11 32768 1073770815 1594323 52244186678 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073770815 1594323 26122093339 rfl s_172 s_173) (checkTerras10BitTree_step_even 25 10 65536 1073803583 4782969 78368671502 rfl s_174 (checkTerras10BitTree_step_odd 25 9 131072 1073869119 14348907 117560181707 rfl s_175 s_176)))))) (checkTerras10BitTree_step_even 25 14 4096 1073744191 19683 5159791732 rfl (checkTerras10BitTree_step_even 25 13 8192 1073744191 19683 2579895866 rfl s_177 (checkTerras10BitTree_step_even 25 12 16384 1073752383 59049 3869873324 rfl s_178 (checkTerras10BitTree_step_even 25 11 32768 1073768767 177147 5804898560 rfl s_179 s_180))) (checkTerras10BitTree_step_odd 25 13 8192 1073748287 59049 7739717123 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073748287 177147 11609575685 rfl (checkTerras10BitTree_step_even 25 11 32768 1073748287 531441 17414363528 rfl s_181 (checkTerras10BitTree_step_even 25 10 65536 1073781055 1594323 26122342454 rfl s_182 s_183)) (checkTerras10BitTree_step_even 25 11 32768 1073764671 177147 5804876416 rfl s_184 s_185)) (checkTerras10BitTree_step_even 25 12 16384 1073756479 59049 3869888086 rfl s_186 (checkTerras10BitTree_step_odd 25 11 32768 1073772863 177147 5804920703 rfl s_187 s_188))))) (checkTerras10BitTree_step_even 25 15 2048 1073743167 6561 3439857874 rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 1073743167 6561 1719928937 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 1073743167 19683 2579893406 rfl s_189 (checkTerras10BitTree_step_even 25 12 16384 1073751359 59049 3869869634 rfl s_190 (checkTerras10BitTree_step_odd 25 11 32768 1073767743 177147 5804893025 rfl s_191 s_192)))) (checkTerras10BitTree_step_odd 25 14 4096 1073745215 19683 5159796653 rfl (checkTerras10BitTree_step_even 25 13 8192 1073745215 59049 7739694980 rfl (checkTerras10BitTree_step_even 25 12 16384 1073745215 59049 3869847490 rfl s_193 (checkTerras10BitTree_step_odd 25 11 32768 1073761599 177147 5804859809 rfl s_194 s_195)) (checkTerras10BitTree_step_even 25 12 16384 1073753407 177147 11609631044 rfl (checkTerras10BitTree_step_even 25 11 32768 1073753407 177147 5804815522 rfl s_196 s_197) (checkTerras10BitTree_step_odd 25 11 32768 1073769791 531441 17414712287 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073769791 1594323 26122068431 rfl s_198 s_199) s_200))) (checkTerras10BitTree_step_even 25 13 8192 1073749311 19683 2579908168 rfl s_201 (checkTerras10BitTree_step_odd 25 12 16384 1073757503 59049 3869891777 rfl (checkTerras10BitTree_step_even 25 11 32768 1073757503 177147 5804837666 rfl s_202 s_203) s_204))))) (checkTerras10BitTree_step_odd 25 16 1024 1073742655 2187 2293237489 rfl (checkTerras10BitTree_step_even 25 15 2048 1073742655 6561 3439856234 rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 1073742655 6561 1719928117 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 1073742655 19683 2579892176 rfl s_205 (checkTerras10BitTree_step_odd 25 12 16384 1073750847 59049 3869867789 rfl (checkTerras10BitTree_step_even 25 11 32768 1073750847 177147 5804801684 rfl s_206 s_207) s_208))) (checkTerras10BitTree_step_odd 25 14 4096 1073744703 19683 5159794193 rfl (checkTerras10BitTree_step_even 25 13 8192 1073744703 59049 7739691290 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073744703 59049 3869845645 rfl (checkTerras10BitTree_step_even 25 11 32768 1073744703 177147 5804768468 rfl s_209 s_210) s_211) (checkTerras10BitTree_step_odd 25 12 16384 1073752895 177147 11609625509 rfl (checkTerras10BitTree_step_even 25 11 32768 1073752895 531441 17414438264 rfl s_212 (checkTerras10BitTree_step_even 25 10 65536 1073785663 1594323 26122454558 rfl s_213 s_214)) (checkTerras10BitTree_step_even 25 11 32768 1073769279 177147 5804901328 rfl s_215 s_216))) (checkTerras10BitTree_step_even 25 13 8192 1073748799 19683 2579906938 rfl s_217 (checkTerras10BitTree_step_even 25 12 16384 1073756991 59049 3869889932 rfl s_218 (checkTerras10BitTree_step_even 25 11 32768 1073773375 177147 5804923472 rfl s_219 s_220))))) (checkTerras10BitTree_step_even_prune 25 15 2048 1073743679 2187 1146619838 rfl rfl rfl (checkTerras10BitTree_step_even_prune 25 14 4096 1073745727 6561 1719933038 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 1073749823 19683 2579909399 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073749823 59049 3869864099 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073749823 177147 5804796149 rfl s_221 s_222) s_223) s_224))))))

end ValleyTwoPowThirtyOnePartFiveZeroPNT

end
