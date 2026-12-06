module

public import Collatz.BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

/-!
# Valley Floor Terras-10 Slice 12/12 (`base = 1073741824`, `W = 30`)

100% pure-kernel reduction slice (`3` branch theorem(s), `1993561` `T10` steps, `fuel = 25`).
-/

@[expose] public section

open BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

namespace ValleyTwoPowThirtyOnePartTwelveZeroPNT

private theorem s_0 : checkTerras10BitTree 25 13 16384 1073742239 19683 1289945588 = true := rfl
private theorem s_1 : checkTerras10BitTree 25 11 65536 1073750431 177147 2902399717 = true := rfl
private theorem s_2 : checkTerras10BitTree 25 11 65536 1073783199 531441 8707464872 = true := rfl
private theorem s_3 : checkTerras10BitTree 25 12 32768 1073766815 59049 1934962669 = true := rfl
private theorem s_4 : checkTerras10BitTree 25 11 65536 1073746335 177147 2902388645 = true := rfl
private theorem s_5 : checkTerras10BitTree 25 11 65536 1073779103 531441 8707431656 = true := rfl
private theorem s_6 : checkTerras10BitTree 25 10 131072 1073762719 4782969 39182844581 = true := rfl
private theorem s_7 : checkTerras10BitTree 25 10 131072 1073828255 1594323 13061745355 = true := rfl
private theorem s_8 : checkTerras10BitTree 25 11 65536 1073795487 531441 8707564516 = true := rfl
private theorem s_9 : checkTerras10BitTree 25 11 65536 1073754527 531441 8707232366 = true := rfl
private theorem s_10 : checkTerras10BitTree 25 11 65536 1073787295 177147 2902499362 = true := rfl
private theorem s_11 : checkTerras10BitTree 25 12 32768 1073770911 59049 1934970050 = true := rfl
private theorem s_12 : checkTerras10BitTree 25 12 32768 1073744287 59049 1934922073 = true := rfl
private theorem s_13 : checkTerras10BitTree 25 11 65536 1073760671 531441 8707282190 = true := rfl
private theorem s_14 : checkTerras10BitTree 25 11 65536 1073793439 177147 2902515970 = true := rfl
private theorem s_15 : checkTerras10BitTree 25 13 16384 1073752479 19683 1289957890 = true := rfl
private theorem s_16 : checkTerras10BitTree 25 11 65536 1073743263 177147 2902380341 = true := rfl
private theorem s_17 : checkTerras10BitTree 25 11 65536 1073776031 531441 8707406744 = true := rfl
private theorem s_18 : checkTerras10BitTree 25 10 131072 1073759647 4782969 39182732477 = true := rfl
private theorem s_19 : checkTerras10BitTree 25 10 131072 1073825183 1594323 13061707987 = true := rfl
private theorem s_20 : checkTerras10BitTree 25 11 65536 1073792415 531441 8707539604 = true := rfl
private theorem s_21 : checkTerras10BitTree 25 11 65536 1073751455 531441 8707207454 = true := rfl
private theorem s_22 : checkTerras10BitTree 25 11 65536 1073784223 177147 2902491058 = true := rfl
private theorem s_23 : checkTerras10BitTree 25 12 32768 1073767839 59049 1934964514 = true := rfl
private theorem s_24 : checkTerras10BitTree 25 11 65536 1073747359 531441 8707174238 = true := rfl
private theorem s_25 : checkTerras10BitTree 25 10 131072 1073780127 1594323 13061159938 = true := rfl
private theorem s_26 : checkTerras10BitTree 25 10 131072 1073845663 4782969 39185871299 = true := rfl
private theorem s_27 : checkTerras10BitTree 25 10 131072 1073763743 4782969 39182881943 = true := rfl
private theorem s_28 : checkTerras10BitTree 25 10 131072 1073829279 1594323 13061757809 = true := rfl
private theorem s_29 : checkTerras10BitTree 25 10 131072 1073796511 4782969 39184077685 = true := rfl
private theorem s_30 : checkTerras10BitTree 25 9 262144 1073862047 43046721 176339111264 = true := rfl
private theorem s_31 : checkTerras10BitTree 25 9 262144 1073993119 14348907 58786878208 = true := rfl
private theorem s_32 : checkTerras10BitTree 25 11 65536 1073755551 177147 2902413556 = true := rfl
private theorem s_33 : checkTerras10BitTree 25 11 65536 1073788319 531441 8707506389 = true := rfl
private theorem s_34 : checkTerras10BitTree 25 10 131072 1073771935 1594323 13061060293 = true := rfl
private theorem s_35 : checkTerras10BitTree 25 10 131072 1073837471 4782969 39185572364 = true := rfl
private theorem s_36 : checkTerras10BitTree 25 11 65536 1073804703 531441 8707639249 = true := rfl
private theorem s_37 : checkTerras10BitTree 25 12 32768 1073745311 59049 1934923918 = true := rfl
private theorem s_38 : checkTerras10BitTree 25 11 65536 1073761695 177147 2902430164 = true := rfl
private theorem s_39 : checkTerras10BitTree 25 11 65536 1073794463 531441 8707556213 = true := rfl
private theorem s_40 : checkTerras10BitTree 25 13 16384 1073753503 19683 1289959120 = true := rfl
private theorem s_41 : checkTerras10BitTree 25 12 32768 1073749407 59049 1934931299 = true := rfl
private theorem s_42 : checkTerras10BitTree 25 11 65536 1073765791 531441 8707323707 = true := rfl
private theorem s_43 : checkTerras10BitTree 25 11 65536 1073798559 177147 2902529809 = true := rfl
private theorem s_44 : checkTerras10BitTree 25 11 65536 1073757599 177147 2902419092 = true := rfl
private theorem s_45 : checkTerras10BitTree 25 11 65536 1073790367 531441 8707522997 = true := rfl
private theorem s_46 : checkTerras10BitTree 25 10 131072 1073773983 1594323 13061085205 = true := rfl
private theorem s_47 : checkTerras10BitTree 25 10 131072 1073839519 4782969 39185647100 = true := rfl
private theorem s_48 : checkTerras10BitTree 25 11 65536 1073806751 531441 8707655857 = true := rfl
private theorem s_49 : checkTerras10BitTree 25 11 65536 1073742751 531441 8707136876 = true := rfl
private theorem s_50 : checkTerras10BitTree 25 11 65536 1073775519 177147 2902467532 = true := rfl
private theorem s_51 : checkTerras10BitTree 25 12 32768 1073759135 59049 1934948830 = true := rfl
private theorem s_52 : checkTerras10BitTree 25 13 16384 1073750943 19683 1289956045 = true := rfl
private theorem s_53 : checkTerras10BitTree 25 11 65536 1073743775 177147 2902381726 = true := rfl
private theorem s_54 : checkTerras10BitTree 25 11 65536 1073776543 531441 8707410899 = true := rfl
private theorem s_55 : checkTerras10BitTree 25 12 32768 1073760159 59049 1934950675 = true := rfl
private theorem s_56 : checkTerras10BitTree 25 13 16384 1073751967 19683 1289957275 = true := rfl
private theorem s_57 : checkTerras10BitTree 25 11 65536 1073745823 531441 8707161784 = true := rfl
private theorem s_58 : checkTerras10BitTree 25 10 131072 1073778591 1594323 13061141257 = true := rfl
private theorem s_59 : checkTerras10BitTree 25 10 131072 1073844127 4782969 39185815256 = true := rfl
private theorem s_60 : checkTerras10BitTree 25 11 65536 1073762207 177147 2902431548 = true := rfl
private theorem s_61 : checkTerras10BitTree 25 11 65536 1073794975 531441 8707560365 = true := rfl
private theorem s_62 : checkTerras10BitTree 25 12 32768 1073754015 59049 1934939603 = true := rfl
private theorem s_63 : checkTerras10BitTree 25 11 65536 1073770399 531441 8707361075 = true := rfl
private theorem s_64 : checkTerras10BitTree 25 11 65536 1073803167 177147 2902542265 = true := rfl
private theorem s_65 : checkTerras10BitTree 25 12 32768 1073749919 59049 1934932222 = true := rfl
private theorem s_66 : checkTerras10BitTree 25 11 65536 1073766303 177147 2902442620 = true := rfl
private theorem s_67 : checkTerras10BitTree 25 11 65536 1073799071 531441 8707593581 = true := rfl
private theorem s_68 : checkTerras10BitTree 25 13 16384 1073758111 19683 1289964656 = true := rfl
private theorem s_69 : checkTerras10BitTree 25 13 16384 1073748351 19683 1289952931 = true := rfl
private theorem s_70 : checkTerras10BitTree 25 12 32768 1073756543 59049 1934944159 = true := rfl
private theorem s_71 : checkTerras10BitTree 25 11 65536 1073772927 531441 8707381577 = true := rfl
private theorem s_72 : checkTerras10BitTree 25 11 65536 1073805695 177147 2902549099 = true := rfl
private theorem s_73 : checkTerras10BitTree 25 10 131072 1073743231 1594323 13060711147 = true := rfl
private theorem s_74 : checkTerras10BitTree 25 10 131072 1073808767 4782969 39184524926 = true := rfl
private theorem s_75 : checkTerras10BitTree 25 11 65536 1073775999 531441 8707406485 = true := rfl
private theorem s_76 : checkTerras10BitTree 25 11 65536 1073759615 531441 8707273625 = true := rfl
private theorem s_77 : checkTerras10BitTree 25 11 65536 1073792383 177147 2902513115 = true := rfl
private theorem s_78 : checkTerras10BitTree 25 12 32768 1073751423 59049 1934934932 = true := rfl
private theorem s_79 : checkTerras10BitTree 25 11 65536 1073767807 177147 2902446685 = true := rfl
private theorem s_80 : checkTerras10BitTree 25 11 65536 1073800575 531441 8707605776 = true := rfl
private theorem s_81 : checkTerras10BitTree 25 12 32768 1073747327 59049 1934927551 = true := rfl
private theorem s_82 : checkTerras10BitTree 25 11 65536 1073763711 531441 8707306841 = true := rfl
private theorem s_83 : checkTerras10BitTree 25 11 65536 1073796479 177147 2902524187 = true := rfl
private theorem s_84 : checkTerras10BitTree 25 13 16384 1073755519 19683 1289961542 = true := rfl
private theorem s_85 : checkTerras10BitTree 25 13 16384 1073749375 19683 1289954161 = true := rfl
private theorem s_86 : checkTerras10BitTree 25 12 32768 1073757567 59049 1934946004 = true := rfl
private theorem s_87 : checkTerras10BitTree 25 11 65536 1073773951 177147 2902463293 = true := rfl
private theorem s_88 : checkTerras10BitTree 25 11 65536 1073806719 531441 8707655600 = true := rfl
private theorem s_89 : checkTerras10BitTree 25 12 32768 1073742719 59049 1934919247 = true := rfl
private theorem s_90 : checkTerras10BitTree 25 11 65536 1073759103 531441 8707269473 = true := rfl
private theorem s_91 : checkTerras10BitTree 25 11 65536 1073791871 177147 2902511731 = true := rfl
private theorem s_92 : checkTerras10BitTree 25 13 16384 1073750911 19683 1289956006 = true := rfl
private theorem s_93 : checkTerras10BitTree 25 12 32768 1073746815 59049 1934926628 = true := rfl
private theorem s_94 : checkTerras10BitTree 25 11 65536 1073763199 177147 2902434229 = true := rfl
private theorem s_95 : checkTerras10BitTree 25 11 65536 1073795967 531441 8707568408 = true := rfl
private theorem s_96 : checkTerras10BitTree 25 11 65536 1073755007 531441 8707236257 = true := rfl
private theorem s_97 : checkTerras10BitTree 25 11 65536 1073787775 177147 2902500659 = true := rfl
private theorem s_98 : checkTerras10BitTree 25 11 65536 1073771391 531441 8707369117 = true := rfl
private theorem s_99 : checkTerras10BitTree 25 10 131072 1073804159 4782969 39184356770 = true := rfl
private theorem s_100 : checkTerras10BitTree 25 10 131072 1073869695 1594323 13062249418 = true := rfl
private theorem s_101 : checkTerras10BitTree 25 10 131072 1073744767 1594323 13060729828 = true := rfl
private theorem s_102 : checkTerras10BitTree 25 10 131072 1073810303 4782969 39184580969 = true := rfl
private theorem s_103 : checkTerras10BitTree 25 11 65536 1073777535 531441 8707418939 = true := rfl
private theorem s_104 : checkTerras10BitTree 25 10 131072 1073761151 4782969 39182787355 = true := rfl
private theorem s_105 : checkTerras10BitTree 25 9 262144 1073826687 43046721 176333304779 = true := rfl
private theorem s_106 : checkTerras10BitTree 25 9 262144 1073957759 14348907 58784942713 = true := rfl
private theorem s_107 : checkTerras10BitTree 25 10 131072 1073793919 1594323 13061327699 = true := rfl
private theorem s_108 : checkTerras10BitTree 25 10 131072 1073859455 4782969 39186374582 = true := rfl
private theorem s_109 : checkTerras10BitTree 25 11 65536 1073752959 531441 8707219649 = true := rfl
private theorem s_110 : checkTerras10BitTree 25 11 65536 1073785727 177147 2902495123 = true := rfl
private theorem s_111 : checkTerras10BitTree 25 11 65536 1073769343 531441 8707352509 = true := rfl
private theorem s_112 : checkTerras10BitTree 25 10 131072 1073802111 4782969 39184282034 = true := rfl
private theorem s_113 : checkTerras10BitTree 25 10 131072 1073867647 1594323 13062224506 = true := rfl
private theorem s_114 : checkTerras10BitTree 25 11 65536 1073748863 177147 2902395478 = true := rfl
private theorem s_115 : checkTerras10BitTree 25 11 65536 1073781631 531441 8707452155 = true := rfl
private theorem s_116 : checkTerras10BitTree 25 12 32768 1073765247 59049 1934959843 = true := rfl
private theorem s_117 : checkTerras10BitTree 25 11 65536 1073757055 531441 8707252864 = true := rfl
private theorem s_118 : checkTerras10BitTree 25 10 131072 1073789823 1594323 13061277877 = true := rfl
private theorem s_119 : checkTerras10BitTree 25 10 131072 1073855359 4782969 39186225116 = true := rfl
private theorem s_120 : checkTerras10BitTree 25 11 65536 1073773439 177147 2902461908 = true := rfl
private theorem s_121 : checkTerras10BitTree 25 11 65536 1073806207 531441 8707651445 = true := rfl
private theorem s_122 : checkTerras10BitTree 25 11 65536 1073743743 531441 8707144916 = true := rfl
private theorem s_123 : checkTerras10BitTree 25 11 65536 1073776511 177147 2902470212 = true := rfl
private theorem s_124 : checkTerras10BitTree 25 11 65536 1073760127 531441 8707277776 = true := rfl
private theorem s_125 : checkTerras10BitTree 25 10 131072 1073792895 1594323 13061315245 = true := rfl
private theorem s_126 : checkTerras10BitTree 25 10 131072 1073858431 4782969 39186337220 = true := rfl
private theorem s_127 : checkTerras10BitTree 25 11 65536 1073751935 177147 2902403782 = true := rfl
private theorem s_128 : checkTerras10BitTree 25 11 65536 1073784703 531441 8707477067 = true := rfl
private theorem s_129 : checkTerras10BitTree 25 12 32768 1073768319 59049 1934965379 = true := rfl
private theorem s_130 : checkTerras10BitTree 25 11 65536 1073747839 531441 8707178132 = true := rfl
private theorem s_131 : checkTerras10BitTree 25 11 65536 1073780607 177147 2902481284 = true := rfl
private theorem s_132 : checkTerras10BitTree 25 12 32768 1073764223 59049 1934957998 = true := rfl
private theorem s_133 : checkTerras10BitTree 25 13 16384 1073756031 19683 1289962157 = true := rfl
private theorem s_134 : checkTerras10BitTree 25 13 16384 1073749887 19683 1289954776 = true := rfl
private theorem s_135 : checkTerras10BitTree 25 11 65536 1073758079 177147 2902420390 = true := rfl
private theorem s_136 : checkTerras10BitTree 25 11 65536 1073790847 531441 8707526891 = true := rfl
private theorem s_137 : checkTerras10BitTree 25 12 32768 1073774463 59049 1934976451 = true := rfl
private theorem s_138 : checkTerras10BitTree 25 11 65536 1073741871 531441 8707129739 = true := rfl
private theorem s_139 : checkTerras10BitTree 25 11 65536 1073774639 177147 2902465153 = true := rfl
private theorem s_140 : checkTerras10BitTree 25 12 32768 1073758255 59049 1934947244 = true := rfl
private theorem s_141 : checkTerras10BitTree 25 10 131072 1073750063 1594323 13060794253 = true := rfl
private theorem s_142 : checkTerras10BitTree 25 10 131072 1073815599 4782969 39184774244 = true := rfl
private theorem s_143 : checkTerras10BitTree 25 11 65536 1073782831 531441 8707461889 = true := rfl
private theorem s_144 : checkTerras10BitTree 25 11 65536 1073766447 531441 8707329029 = true := rfl
private theorem s_145 : checkTerras10BitTree 25 11 65536 1073799215 177147 2902531583 = true := rfl
private theorem s_146 : checkTerras10BitTree 25 13 16384 1073745967 19683 1289950067 = true := rfl
private theorem s_147 : checkTerras10BitTree 25 12 32768 1073754159 59049 1934939863 = true := rfl
private theorem s_148 : checkTerras10BitTree 25 11 65536 1073770543 531441 8707362245 = true := rfl
private theorem s_149 : checkTerras10BitTree 25 11 65536 1073803311 177147 2902542655 = true := rfl
private theorem s_150 : checkTerras10BitTree 25 11 65536 1073748015 531441 8707179563 = true := rfl
private theorem s_151 : checkTerras10BitTree 25 11 65536 1073780783 177147 2902481761 = true := rfl
private theorem s_152 : checkTerras10BitTree 25 12 32768 1073764399 59049 1934958316 = true := rfl
private theorem s_153 : checkTerras10BitTree 25 13 16384 1073756207 19683 1289962369 = true := rfl
private theorem s_154 : checkTerras10BitTree 25 11 65536 1073746991 177147 2902390420 = true := rfl
private theorem s_155 : checkTerras10BitTree 25 11 65536 1073779759 531441 8707436981 = true := rfl
private theorem s_156 : checkTerras10BitTree 25 12 32768 1073763375 59049 1934956471 = true := rfl
private theorem s_157 : checkTerras10BitTree 25 13 16384 1073755183 19683 1289961139 = true := rfl
private theorem s_158 : checkTerras10BitTree 25 12 32768 1073742383 59049 1934918642 = true := rfl
private theorem s_159 : checkTerras10BitTree 25 11 65536 1073758767 177147 2902422250 = true := rfl
private theorem s_160 : checkTerras10BitTree 25 11 65536 1073791535 531441 8707532471 = true := rfl
private theorem s_161 : checkTerras10BitTree 25 11 65536 1073750575 531441 8707200320 = true := rfl
private theorem s_162 : checkTerras10BitTree 25 11 65536 1073783343 177147 2902488680 = true := rfl
private theorem s_163 : checkTerras10BitTree 25 11 65536 1073766959 531441 8707333180 = true := rfl
private theorem s_164 : checkTerras10BitTree 25 10 131072 1073799727 1594323 13061398351 = true := rfl
private theorem s_165 : checkTerras10BitTree 25 10 131072 1073865263 4782969 39186586538 = true := rfl
private theorem s_166 : checkTerras10BitTree 25 13 16384 1073746479 19683 1289950682 = true := rfl
private theorem s_167 : checkTerras10BitTree 25 11 65536 1073754671 531441 8707233536 = true := rfl
private theorem s_168 : checkTerras10BitTree 25 11 65536 1073787439 177147 2902499752 = true := rfl
private theorem s_169 : checkTerras10BitTree 25 12 32768 1073771055 59049 1934970310 = true := rfl
private theorem s_170 : checkTerras10BitTree 25 12 32768 1073748527 59049 1934929714 = true := rfl
private theorem s_171 : checkTerras10BitTree 25 11 65536 1073764911 177147 2902438858 = true := rfl
private theorem s_172 : checkTerras10BitTree 25 11 65536 1073797679 531441 8707582295 = true := rfl
private theorem s_173 : checkTerras10BitTree 25 13 16384 1073756719 19683 1289962984 = true := rfl
private theorem s_174 : checkTerras10BitTree 25 10 131072 1073743407 1594323 13060713289 = true := rfl
private theorem s_175 : checkTerras10BitTree 25 10 131072 1073808943 4782969 39184531352 = true := rfl
private theorem s_176 : checkTerras10BitTree 25 11 65536 1073776175 531441 8707407913 = true := rfl
private theorem s_177 : checkTerras10BitTree 25 11 65536 1073759791 531441 8707275053 = true := rfl
private theorem s_178 : checkTerras10BitTree 25 11 65536 1073792559 177147 2902513591 = true := rfl
private theorem s_179 : checkTerras10BitTree 25 10 131072 1073751599 1594323 13060812934 = true := rfl
private theorem s_180 : checkTerras10BitTree 25 10 131072 1073817135 4782969 39184830287 = true := rfl
private theorem s_181 : checkTerras10BitTree 25 11 65536 1073784367 531441 8707474343 = true := rfl
private theorem s_182 : checkTerras10BitTree 25 10 131072 1073767983 4782969 39183036673 = true := rfl
private theorem s_183 : checkTerras10BitTree 25 9 262144 1073833519 43046721 176334426710 = true := rfl
private theorem s_184 : checkTerras10BitTree 25 9 262144 1073964591 14348907 58785316690 = true := rfl
private theorem s_185 : checkTerras10BitTree 25 10 131072 1073800751 1594323 13061410805 = true := rfl
private theorem s_186 : checkTerras10BitTree 25 10 131072 1073866287 4782969 39186623900 = true := rfl
private theorem s_187 : checkTerras10BitTree 25 11 65536 1073747503 531441 8707175408 = true := rfl
private theorem s_188 : checkTerras10BitTree 25 11 65536 1073780271 177147 2902480376 = true := rfl
private theorem s_189 : checkTerras10BitTree 25 11 65536 1073763887 531441 8707308268 = true := rfl
private theorem s_190 : checkTerras10BitTree 25 10 131072 1073796655 1594323 13061360983 = true := rfl
private theorem s_191 : checkTerras10BitTree 25 10 131072 1073862191 4782969 39186474434 = true := rfl
private theorem s_192 : checkTerras10BitTree 25 11 65536 1073755695 177147 2902413946 = true := rfl
private theorem s_193 : checkTerras10BitTree 25 11 65536 1073788463 531441 8707507559 = true := rfl
private theorem s_194 : checkTerras10BitTree 25 12 32768 1073772079 59049 1934972155 = true := rfl
private theorem s_195 : checkTerras10BitTree 25 10 131072 1073745455 1594323 13060738201 = true := rfl
private theorem s_196 : checkTerras10BitTree 25 10 131072 1073810991 4782969 39184606088 = true := rfl
private theorem s_197 : checkTerras10BitTree 25 11 65536 1073778223 531441 8707424521 = true := rfl
private theorem s_198 : checkTerras10BitTree 25 11 65536 1073761839 531441 8707291661 = true := rfl
private theorem s_199 : checkTerras10BitTree 25 11 65536 1073794607 177147 2902519127 = true := rfl
private theorem s_200 : checkTerras10BitTree 25 12 32768 1073753647 59049 1934938940 = true := rfl
private theorem s_201 : checkTerras10BitTree 25 11 65536 1073770031 177147 2902452697 = true := rfl
private theorem s_202 : checkTerras10BitTree 25 11 65536 1073802799 531441 8707623812 = true := rfl
private theorem s_203 : checkTerras10BitTree 25 12 32768 1073749551 59049 1934931559 = true := rfl
private theorem s_204 : checkTerras10BitTree 25 11 65536 1073765935 531441 8707324877 = true := rfl
private theorem s_205 : checkTerras10BitTree 25 11 65536 1073798703 177147 2902530199 = true := rfl
private theorem s_206 : checkTerras10BitTree 25 13 16384 1073757743 19683 1289964214 = true := rfl
private theorem s_207 : checkTerras10BitTree 25 13 16384 1073746223 19683 1289950375 = true := rfl
private theorem s_208 : checkTerras10BitTree 25 12 32768 1073754415 59049 1934940325 = true := rfl
private theorem s_209 : checkTerras10BitTree 25 11 65536 1073770799 531441 8707364324 = true := rfl
private theorem s_210 : checkTerras10BitTree 25 11 65536 1073803567 177147 2902543348 = true := rfl
private theorem s_211 : checkTerras10BitTree 25 13 16384 1073747247 19683 1289951605 = true := rfl
private theorem s_212 : checkTerras10BitTree 25 12 32768 1073755439 59049 1934942170 = true := rfl
private theorem s_213 : checkTerras10BitTree 25 11 65536 1073771823 177147 2902457542 = true := rfl
private theorem s_214 : checkTerras10BitTree 25 11 65536 1073804591 531441 8707638347 = true := rfl
private theorem s_215 : checkTerras10BitTree 25 12 32768 1073745199 59049 1934923717 = true := rfl
private theorem s_216 : checkTerras10BitTree 25 11 65536 1073761583 531441 8707289588 = true := rfl
private theorem s_217 : checkTerras10BitTree 25 11 65536 1073794351 177147 2902518436 = true := rfl
private theorem s_218 : checkTerras10BitTree 25 13 16384 1073753391 19683 1289958986 = true := rfl
private theorem s_219 : checkTerras10BitTree 25 12 32768 1073749295 59049 1934931098 = true := rfl
private theorem s_220 : checkTerras10BitTree 25 11 65536 1073765679 177147 2902440934 = true := rfl
private theorem s_221 : checkTerras10BitTree 25 11 65536 1073798447 531441 8707588523 = true := rfl
private theorem s_222 : checkTerras10BitTree 25 11 65536 1073757487 531441 8707256372 = true := rfl
private theorem s_223 : checkTerras10BitTree 25 11 65536 1073790255 177147 2902507364 = true := rfl
private theorem s_224 : checkTerras10BitTree 25 11 65536 1073773871 531441 8707389232 = true := rfl
private theorem s_225 : checkTerras10BitTree 25 10 131072 1073806639 1594323 13061482429 = true := rfl
private theorem s_226 : checkTerras10BitTree 25 10 131072 1073872175 4782969 39186838772 = true := rfl

/-- Pure-kernel Terras-10 branch certificate (`rem = 18`, `610947` `T10` steps). -/
theorem w30_br_3393 : checkTerras10BitTree 25 18 512 1073742239 2187 4586473201 = true :=
  (checkTerras10BitTree_step_odd 25 17 512 1073742239 2187 4586473201 rfl (checkTerras10BitTree_step_even 25 16 1024 1073742239 6561 6879709802 rfl (checkTerras10BitTree_step_odd 25 15 2048 1073742239 6561 3439854901 rfl (checkTerras10BitTree_step_even 25 14 4096 1073742239 19683 5159782352 rfl (checkTerras10BitTree_step_even 25 13 8192 1073742239 19683 2579891176 rfl s_0 (checkTerras10BitTree_step_odd 25 12 16384 1073750431 59049 3869866289 rfl (checkTerras10BitTree_step_even 25 11 32768 1073750431 177147 5804799434 rfl s_1 s_2) s_3)) (checkTerras10BitTree_step_odd 25 13 8192 1073746335 59049 7739703053 rfl (checkTerras10BitTree_step_even 25 12 16384 1073746335 177147 11609554580 rfl (checkTerras10BitTree_step_even 25 11 32768 1073746335 177147 5804777290 rfl s_4 s_5) (checkTerras10BitTree_step_odd 25 11 32768 1073762719 531441 17414597591 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073762719 1594323 26121896387 rfl s_6 s_7) s_8)) (checkTerras10BitTree_step_odd 25 12 16384 1073754527 59049 3869881051 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073754527 177147 5804821577 rfl s_9 s_10) s_11))) (checkTerras10BitTree_step_odd_prune 25 14 4096 1073744287 6561 1719930731 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 1073744287 19683 2579896097 rfl (checkTerras10BitTree_step_even 25 12 16384 1073744287 59049 3869844146 rfl s_12 (checkTerras10BitTree_step_odd 25 11 32768 1073760671 177147 5804854793 rfl s_13 s_14)) s_15))) (checkTerras10BitTree_step_odd 25 15 2048 1073743263 19683 10319574545 rfl (checkTerras10BitTree_step_even 25 14 4096 1073743263 59049 15479361818 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073743263 59049 7739680909 rfl (checkTerras10BitTree_step_even 25 12 16384 1073743263 177147 11609521364 rfl (checkTerras10BitTree_step_even 25 11 32768 1073743263 177147 5804760682 rfl s_16 s_17) (checkTerras10BitTree_step_odd 25 11 32768 1073759647 531441 17414547767 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073759647 1594323 26121821651 rfl s_18 s_19) s_20)) (checkTerras10BitTree_step_odd 25 12 16384 1073751455 59049 3869869979 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073751455 177147 5804804969 rfl s_21 s_22) s_23)) (checkTerras10BitTree_step_odd 25 13 8192 1073747359 177147 23219131301 rfl (checkTerras10BitTree_step_even 25 12 16384 1073747359 531441 34828696952 rfl (checkTerras10BitTree_step_even 25 11 32768 1073747359 531441 17414348476 rfl s_24 (checkTerras10BitTree_step_even 25 10 65536 1073780127 1594323 26122319876 rfl s_25 s_26)) (checkTerras10BitTree_step_even 25 11 32768 1073763743 1594323 52243842590 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073763743 1594323 26121921295 rfl s_27 s_28) (checkTerras10BitTree_step_even 25 10 65536 1073796511 4782969 78368155370 rfl s_29 (checkTerras10BitTree_step_odd 25 9 131072 1073862047 14348907 117559407509 rfl s_30 s_31)))) (checkTerras10BitTree_step_even 25 12 16384 1073755551 177147 11609654224 rfl (checkTerras10BitTree_step_even 25 11 32768 1073755551 177147 5804827112 rfl s_32 s_33) (checkTerras10BitTree_step_odd 25 11 32768 1073771935 531441 17414747057 rfl (checkTerras10BitTree_step_even 25 10 65536 1073771935 1594323 26122120586 rfl s_34 s_35) s_36)))) (checkTerras10BitTree_step_even 25 14 4096 1073745311 19683 5159797114 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073745311 19683 2579898557 rfl (checkTerras10BitTree_step_even 25 12 16384 1073745311 59049 3869847836 rfl s_37 (checkTerras10BitTree_step_even 25 11 32768 1073761695 177147 5804860328 rfl s_38 s_39)) s_40) (checkTerras10BitTree_step_even 25 13 8192 1073749407 59049 7739725196 rfl (checkTerras10BitTree_step_even 25 12 16384 1073749407 59049 3869862598 rfl s_41 (checkTerras10BitTree_step_odd 25 11 32768 1073765791 177147 5804882471 rfl s_42 s_43)) (checkTerras10BitTree_step_even 25 12 16384 1073757599 177147 11609676368 rfl (checkTerras10BitTree_step_even 25 11 32768 1073757599 177147 5804838184 rfl s_44 s_45) (checkTerras10BitTree_step_odd 25 11 32768 1073773983 531441 17414780273 rfl (checkTerras10BitTree_step_even 25 10 65536 1073773983 1594323 26122170410 rfl s_46 s_47) s_48)))))) (checkTerras10BitTree_step_even 25 16 1024 1073742751 2187 2293237694 rfl (checkTerras10BitTree_step_odd_prune 25 15 2048 1073742751 2187 1146618847 rfl rfl rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 1073742751 6561 1719928271 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 1073742751 19683 2579892407 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073742751 59049 3869838611 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073742751 177147 5804757917 rfl s_49 s_50) s_51) s_52))) (checkTerras10BitTree_step_even 25 15 2048 1073743775 6561 3439859822 rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 1073743775 6561 1719929911 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 1073743775 19683 2579894867 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073743775 59049 3869842301 rfl (checkTerras10BitTree_step_even 25 11 32768 1073743775 177147 5804763452 rfl s_53 s_54) s_55) s_56)) (checkTerras10BitTree_step_odd 25 14 4096 1073745823 19683 5159799575 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073745823 59049 7739699363 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073745823 177147 11609549045 rfl (checkTerras10BitTree_step_even 25 11 32768 1073745823 531441 17414323568 rfl s_57 (checkTerras10BitTree_step_even 25 10 65536 1073778591 1594323 26122282514 rfl s_58 s_59)) (checkTerras10BitTree_step_even 25 11 32768 1073762207 177147 5804863096 rfl s_60 s_61)) (checkTerras10BitTree_step_even 25 12 16384 1073754015 59049 3869879206 rfl s_62 (checkTerras10BitTree_step_odd 25 11 32768 1073770399 177147 5804907383 rfl s_63 s_64))) (checkTerras10BitTree_step_odd 25 13 8192 1073749919 19683 2579909629 rfl (checkTerras10BitTree_step_even 25 12 16384 1073749919 59049 3869864444 rfl s_65 (checkTerras10BitTree_step_even 25 11 32768 1073766303 177147 5804885240 rfl s_66 s_67)) s_68)))))

/-- Pure-kernel Terras-10 branch certificate (`rem = 18`, `612119` `T10` steps). -/
theorem w30_br_4595 : checkTerras10BitTree 25 18 512 1073742207 2187 4586473064 = true :=
  (checkTerras10BitTree_step_even 25 17 512 1073742207 2187 4586473064 rfl (checkTerras10BitTree_step_even 25 16 1024 1073742207 2187 2293236532 rfl (checkTerras10BitTree_step_even_prune 25 15 2048 1073742207 2187 1146618266 rfl rfl rfl (checkTerras10BitTree_step_even_prune 25 14 4096 1073744255 6561 1719930680 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 1073748351 19683 2579905862 rfl s_69 (checkTerras10BitTree_step_even 25 12 16384 1073756543 59049 3869888318 rfl s_70 (checkTerras10BitTree_step_odd 25 11 32768 1073772927 177147 5804921051 rfl s_71 s_72))))) (checkTerras10BitTree_step_odd 25 15 2048 1073743231 6561 3439858079 rfl (checkTerras10BitTree_step_odd 25 14 4096 1073743231 19683 5159787119 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073743231 59049 7739680679 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073743231 177147 11609521019 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073743231 531441 17414281529 rfl (checkTerras10BitTree_step_even 25 10 65536 1073743231 1594323 26121422294 rfl s_73 s_74) s_75) (checkTerras10BitTree_step_odd 25 11 32768 1073759615 177147 5804849083 rfl s_76 s_77)) (checkTerras10BitTree_step_even 25 12 16384 1073751423 59049 3869869864 rfl s_78 (checkTerras10BitTree_step_even 25 11 32768 1073767807 177147 5804893370 rfl s_79 s_80))) (checkTerras10BitTree_step_odd 25 13 8192 1073747327 19683 2579903401 rfl (checkTerras10BitTree_step_even 25 12 16384 1073747327 59049 3869855102 rfl s_81 (checkTerras10BitTree_step_odd 25 11 32768 1073763711 177147 5804871227 rfl s_82 s_83)) s_84)) (checkTerras10BitTree_step_even_prune 25 14 4096 1073745279 6561 1719932320 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 1073749375 19683 2579908322 rfl s_85 (checkTerras10BitTree_step_even 25 12 16384 1073757567 59049 3869892008 rfl s_86 (checkTerras10BitTree_step_even 25 11 32768 1073773951 177147 5804926586 rfl s_87 s_88)))))) (checkTerras10BitTree_step_odd 25 16 1024 1073742719 6561 6879712877 rfl (checkTerras10BitTree_step_even 25 15 2048 1073742719 19683 10319569316 rfl (checkTerras10BitTree_step_even 25 14 4096 1073742719 19683 5159784658 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073742719 19683 2579892329 rfl (checkTerras10BitTree_step_even 25 12 16384 1073742719 59049 3869838494 rfl s_89 (checkTerras10BitTree_step_odd 25 11 32768 1073759103 177147 5804846315 rfl s_90 s_91)) s_92) (checkTerras10BitTree_step_even 25 13 8192 1073746815 59049 7739706512 rfl (checkTerras10BitTree_step_even 25 12 16384 1073746815 59049 3869853256 rfl s_93 (checkTerras10BitTree_step_even 25 11 32768 1073763199 177147 5804868458 rfl s_94 s_95)) (checkTerras10BitTree_step_even 25 12 16384 1073755007 177147 11609648342 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073755007 177147 5804824171 rfl s_96 s_97) (checkTerras10BitTree_step_even 25 11 32768 1073771391 531441 17414738234 rfl s_98 (checkTerras10BitTree_step_odd 25 10 65536 1073804159 1594323 26122904513 rfl s_99 s_100))))) (checkTerras10BitTree_step_odd 25 14 4096 1073744767 59049 15479383499 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073744767 177147 23219075249 rfl (checkTerras10BitTree_step_even 25 12 16384 1073744767 531441 34828612874 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073744767 531441 17414306437 rfl (checkTerras10BitTree_step_even 25 10 65536 1073744767 1594323 26121459656 rfl s_101 s_102) s_103) (checkTerras10BitTree_step_odd 25 11 32768 1073761151 1594323 52243716473 rfl (checkTerras10BitTree_step_even 25 10 65536 1073761151 4782969 78365574710 rfl s_104 (checkTerras10BitTree_step_odd 25 9 131072 1073826687 14348907 117555536519 rfl s_105 s_106)) (checkTerras10BitTree_step_even 25 10 65536 1073793919 1594323 26122655398 rfl s_107 s_108))) (checkTerras10BitTree_step_even 25 12 16384 1073752959 177147 11609626198 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073752959 177147 5804813099 rfl s_109 s_110) (checkTerras10BitTree_step_even 25 11 32768 1073769343 531441 17414705018 rfl s_111 (checkTerras10BitTree_step_odd 25 10 65536 1073802111 1594323 26122854689 rfl s_112 s_113)))) (checkTerras10BitTree_step_even 25 13 8192 1073748863 59049 7739721274 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073748863 59049 3869860637 rfl (checkTerras10BitTree_step_even 25 11 32768 1073748863 177147 5804790956 rfl s_114 s_115) s_116) (checkTerras10BitTree_step_odd 25 12 16384 1073757055 177147 11609670485 rfl (checkTerras10BitTree_step_even 25 11 32768 1073757055 531441 17414505728 rfl s_117 (checkTerras10BitTree_step_even 25 10 65536 1073789823 1594323 26122555754 rfl s_118 s_119)) (checkTerras10BitTree_step_even 25 11 32768 1073773439 177147 5804923816 rfl s_120 s_121))))) (checkTerras10BitTree_step_odd 25 15 2048 1073743743 6561 3439859719 rfl (checkTerras10BitTree_step_odd 25 14 4096 1073743743 19683 5159789579 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073743743 59049 7739684369 rfl (checkTerras10BitTree_step_even 25 12 16384 1073743743 177147 11609526554 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073743743 177147 5804763277 rfl s_122 s_123) (checkTerras10BitTree_step_even 25 11 32768 1073760127 531441 17414555552 rfl s_124 (checkTerras10BitTree_step_even 25 10 65536 1073792895 1594323 26122630490 rfl s_125 s_126))) (checkTerras10BitTree_step_odd 25 12 16384 1073751935 59049 3869871709 rfl (checkTerras10BitTree_step_even 25 11 32768 1073751935 177147 5804807564 rfl s_127 s_128) s_129)) (checkTerras10BitTree_step_odd 25 13 8192 1073747839 19683 2579904631 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073747839 59049 3869856947 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073747839 177147 5804785421 rfl s_130 s_131) s_132) s_133)) (checkTerras10BitTree_step_even_prune 25 14 4096 1073745791 6561 1719933140 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 1073749887 19683 2579909552 rfl s_134 (checkTerras10BitTree_step_odd 25 12 16384 1073758079 59049 3869893853 rfl (checkTerras10BitTree_step_even 25 11 32768 1073758079 177147 5804840780 rfl s_135 s_136) s_137))))))

/-- Pure-kernel Terras-10 branch certificate (`rem = 20`, `770495` `T10` steps). -/
theorem w30_br_2146 : checkTerras10BitTree 25 20 128 1073741871 243 2038431835 = true :=
  (checkTerras10BitTree_step_odd_prune 25 19 128 1073741871 243 2038431835 rfl rfl rfl (checkTerras10BitTree_step_odd 25 18 256 1073741871 729 3057647753 rfl (checkTerras10BitTree_step_even 25 17 512 1073741871 2187 4586471630 rfl (checkTerras10BitTree_step_odd 25 16 1024 1073741871 2187 2293235815 rfl (checkTerras10BitTree_step_odd 25 15 2048 1073741871 6561 3439853723 rfl (checkTerras10BitTree_step_odd 25 14 4096 1073741871 19683 5159780585 rfl (checkTerras10BitTree_step_even 25 13 8192 1073741871 59049 7739670878 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073741871 59049 3869835439 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073741871 177147 5804753159 rfl s_138 s_139) s_140) (checkTerras10BitTree_step_odd 25 12 16384 1073750063 177147 11609594891 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073750063 531441 17414392337 rfl (checkTerras10BitTree_step_even 25 10 65536 1073750063 1594323 26121588506 rfl s_141 s_142) s_143) (checkTerras10BitTree_step_odd 25 11 32768 1073766447 177147 5804886019 rfl s_144 s_145))) (checkTerras10BitTree_step_even 25 13 8192 1073745967 19683 2579900134 rfl s_146 (checkTerras10BitTree_step_even 25 12 16384 1073754159 59049 3869879726 rfl s_147 (checkTerras10BitTree_step_odd 25 11 32768 1073770543 177147 5804908163 rfl s_148 s_149)))) (checkTerras10BitTree_step_even_prune 25 14 4096 1073743919 6561 1719930142 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 1073748015 19683 2579905055 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073748015 59049 3869857583 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073748015 177147 5804786375 rfl s_150 s_151) s_152) s_153))) (checkTerras10BitTree_step_odd_prune 25 15 2048 1073742895 2187 1146619001 rfl rfl rfl (checkTerras10BitTree_step_even_prune 25 14 4096 1073742895 6561 1719928502 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 1073746991 19683 2579902595 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073746991 59049 3869853893 rfl (checkTerras10BitTree_step_even 25 11 32768 1073746991 177147 5804780840 rfl s_154 s_155) s_156) s_157)))) (checkTerras10BitTree_step_even 25 16 1024 1073742383 6561 6879710726 rfl (checkTerras10BitTree_step_odd 25 15 2048 1073742383 6561 3439855363 rfl (checkTerras10BitTree_step_odd 25 14 4096 1073742383 19683 5159783045 rfl (checkTerras10BitTree_step_even 25 13 8192 1073742383 59049 7739674568 rfl (checkTerras10BitTree_step_even 25 12 16384 1073742383 59049 3869837284 rfl s_158 (checkTerras10BitTree_step_even 25 11 32768 1073758767 177147 5804844500 rfl s_159 s_160)) (checkTerras10BitTree_step_even 25 12 16384 1073750575 177147 11609600426 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073750575 177147 5804800213 rfl s_161 s_162) (checkTerras10BitTree_step_even 25 11 32768 1073766959 531441 17414666360 rfl s_163 (checkTerras10BitTree_step_even 25 10 65536 1073799727 1594323 26122796702 rfl s_164 s_165)))) (checkTerras10BitTree_step_even 25 13 8192 1073746479 19683 2579901364 rfl s_166 (checkTerras10BitTree_step_odd 25 12 16384 1073754671 59049 3869881571 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073754671 177147 5804822357 rfl s_167 s_168) s_169))) (checkTerras10BitTree_step_even_prune 25 14 4096 1073744431 6561 1719930962 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 1073748527 19683 2579906285 rfl (checkTerras10BitTree_step_even 25 12 16384 1073748527 59049 3869859428 rfl s_170 (checkTerras10BitTree_step_even 25 11 32768 1073764911 177147 5804877716 rfl s_171 s_172)) s_173))) (checkTerras10BitTree_step_odd 25 15 2048 1073743407 19683 10319575931 rfl (checkTerras10BitTree_step_odd 25 14 4096 1073743407 59049 15479363897 rfl (checkTerras10BitTree_step_even 25 13 8192 1073743407 177147 23219045846 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073743407 177147 11609522923 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073743407 531441 17414284385 rfl (checkTerras10BitTree_step_even 25 10 65536 1073743407 1594323 26121426578 rfl s_174 s_175) s_176) (checkTerras10BitTree_step_odd 25 11 32768 1073759791 177147 5804850035 rfl s_177 s_178)) (checkTerras10BitTree_step_even 25 12 16384 1073751599 531441 34828834490 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073751599 531441 17414417245 rfl (checkTerras10BitTree_step_even 25 10 65536 1073751599 1594323 26121625868 rfl s_179 s_180) s_181) (checkTerras10BitTree_step_odd 25 11 32768 1073767983 1594323 52244048897 rfl (checkTerras10BitTree_step_even 25 10 65536 1073767983 4782969 78366073346 rfl s_182 (checkTerras10BitTree_step_odd 25 9 131072 1073833519 14348907 117556284473 rfl s_183 s_184)) (checkTerras10BitTree_step_even 25 10 65536 1073800751 1594323 26122821610 rfl s_185 s_186)))) (checkTerras10BitTree_step_odd 25 13 8192 1073747503 59049 7739711473 rfl (checkTerras10BitTree_step_even 25 12 16384 1073747503 177147 11609567210 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073747503 177147 5804783605 rfl s_187 s_188) (checkTerras10BitTree_step_even 25 11 32768 1073763887 531441 17414616536 rfl s_189 (checkTerras10BitTree_step_even 25 10 65536 1073796655 1594323 26122721966 rfl s_190 s_191))) (checkTerras10BitTree_step_odd 25 12 16384 1073755695 59049 3869885261 rfl (checkTerras10BitTree_step_even 25 11 32768 1073755695 177147 5804827892 rfl s_192 s_193) s_194))) (checkTerras10BitTree_step_odd 25 14 4096 1073745455 19683 5159797807 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073745455 59049 7739696711 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073745455 177147 11609545067 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073745455 531441 17414317601 rfl (checkTerras10BitTree_step_even 25 10 65536 1073745455 1594323 26121476402 rfl s_195 s_196) s_197) (checkTerras10BitTree_step_odd 25 11 32768 1073761839 177147 5804861107 rfl s_198 s_199)) (checkTerras10BitTree_step_even 25 12 16384 1073753647 59049 3869877880 rfl s_200 (checkTerras10BitTree_step_even 25 11 32768 1073770031 177147 5804905394 rfl s_201 s_202))) (checkTerras10BitTree_step_odd 25 13 8192 1073749551 19683 2579908745 rfl (checkTerras10BitTree_step_even 25 12 16384 1073749551 59049 3869863118 rfl s_203 (checkTerras10BitTree_step_odd 25 11 32768 1073765935 177147 5804883251 rfl s_204 s_205)) s_206))))) (checkTerras10BitTree_step_odd_prune 25 17 512 1073742127 729 1528824241 rfl rfl rfl (checkTerras10BitTree_step_even 25 16 1024 1073742127 2187 2293236362 rfl (checkTerras10BitTree_step_odd_prune 25 15 2048 1073742127 2187 1146618181 rfl rfl rfl (checkTerras10BitTree_step_even_prune 25 14 4096 1073742127 6561 1719927272 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 1073746223 19683 2579900750 rfl s_207 (checkTerras10BitTree_step_even 25 12 16384 1073754415 59049 3869880650 rfl s_208 (checkTerras10BitTree_step_odd 25 11 32768 1073770799 177147 5804909549 rfl s_209 s_210))))) (checkTerras10BitTree_step_even 25 15 2048 1073743151 6561 3439857824 rfl (checkTerras10BitTree_step_even_prune 25 14 4096 1073743151 6561 1719928912 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 1073747247 19683 2579903210 rfl s_211 (checkTerras10BitTree_step_even 25 12 16384 1073755439 59049 3869884340 rfl s_212 (checkTerras10BitTree_step_even 25 11 32768 1073771823 177147 5804915084 rfl s_213 s_214)))) (checkTerras10BitTree_step_even 25 14 4096 1073745199 19683 5159796578 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073745199 19683 2579898289 rfl (checkTerras10BitTree_step_even 25 12 16384 1073745199 59049 3869847434 rfl s_215 (checkTerras10BitTree_step_odd 25 11 32768 1073761583 177147 5804859725 rfl s_216 s_217)) s_218) (checkTerras10BitTree_step_even 25 13 8192 1073749295 59049 7739724392 rfl (checkTerras10BitTree_step_even 25 12 16384 1073749295 59049 3869862196 rfl s_219 (checkTerras10BitTree_step_even 25 11 32768 1073765679 177147 5804881868 rfl s_220 s_221)) (checkTerras10BitTree_step_even 25 12 16384 1073757487 177147 11609675162 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073757487 177147 5804837581 rfl s_222 s_223) (checkTerras10BitTree_step_even 25 11 32768 1073773871 531441 17414778464 rfl s_224 (checkTerras10BitTree_step_even 25 10 65536 1073806639 1594323 26122964858 rfl s_225 s_226))))))))))

end ValleyTwoPowThirtyOnePartTwelveZeroPNT

end
