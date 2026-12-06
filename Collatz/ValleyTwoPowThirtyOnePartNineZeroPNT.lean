module

public import Collatz.BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

/-!
# Valley Floor Terras-10 Slice 9/12 (`base = 1073741824`, `W = 30`)

100% pure-kernel reduction slice (`3` branch theorem(s), `2265894` `T10` steps, `fuel = 25`).
-/

@[expose] public section

open BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

namespace ValleyTwoPowThirtyOnePartNineZeroPNT

private theorem s_0 : checkTerras10BitTree 25 11 65536 1073742335 177147 2902377832 = true := rfl
private theorem s_1 : checkTerras10BitTree 25 11 65536 1073775103 531441 8707399217 = true := rfl
private theorem s_2 : checkTerras10BitTree 25 10 131072 1073758719 1594323 13060899535 = true := rfl
private theorem s_3 : checkTerras10BitTree 25 10 131072 1073824255 4782969 39185090090 = true := rfl
private theorem s_4 : checkTerras10BitTree 25 11 65536 1073791487 531441 8707532077 = true := rfl
private theorem s_5 : checkTerras10BitTree 25 10 131072 1073750527 4782969 39182399669 = true := rfl
private theorem s_6 : checkTerras10BitTree 25 10 131072 1073816063 1594323 13061597051 = true := rfl
private theorem s_7 : checkTerras10BitTree 25 10 131072 1073783295 4782969 39183595411 = true := rfl
private theorem s_8 : checkTerras10BitTree 25 9 262144 1073848831 43046721 176336941031 = true := rfl
private theorem s_9 : checkTerras10BitTree 25 9 262144 1073979903 14348907 58786154797 = true := rfl
private theorem s_10 : checkTerras10BitTree 25 10 131072 1073766911 1594323 13060999180 = true := rfl
private theorem s_11 : checkTerras10BitTree 25 10 131072 1073832447 4782969 39185389025 = true := rfl
private theorem s_12 : checkTerras10BitTree 25 11 65536 1073799679 531441 8707598507 = true := rfl
private theorem s_13 : checkTerras10BitTree 25 10 131072 1073746431 4782969 39182250203 = true := rfl
private theorem s_14 : checkTerras10BitTree 25 10 131072 1073811967 1594323 13061547229 = true := rfl
private theorem s_15 : checkTerras10BitTree 25 11 65536 1073779199 531441 8707432432 = true := rfl
private theorem s_16 : checkTerras10BitTree 25 11 65536 1073762815 531441 8707299572 = true := rfl
private theorem s_17 : checkTerras10BitTree 25 11 65536 1073795583 177147 2902521764 = true := rfl
private theorem s_18 : checkTerras10BitTree 25 12 32768 1073754623 59049 1934940698 = true := rfl
private theorem s_19 : checkTerras10BitTree 25 11 65536 1073771007 177147 2902455334 = true := rfl
private theorem s_20 : checkTerras10BitTree 25 11 65536 1073803775 531441 8707631723 = true := rfl
private theorem s_21 : checkTerras10BitTree 25 10 131072 1073744383 4782969 39182175467 = true := rfl
private theorem s_22 : checkTerras10BitTree 25 10 131072 1073809919 1594323 13061522317 = true := rfl
private theorem s_23 : checkTerras10BitTree 25 11 65536 1073777151 531441 8707415824 = true := rfl
private theorem s_24 : checkTerras10BitTree 25 9 262144 1073760767 43046721 176322480020 = true := rfl
private theorem s_25 : checkTerras10BitTree 25 9 262144 1073891839 14348907 58781334460 = true := rfl
private theorem s_26 : checkTerras10BitTree 25 10 131072 1073826303 4782969 39185164822 = true := rfl
private theorem s_27 : checkTerras10BitTree 25 10 131072 1073793535 4782969 39183969080 = true := rfl
private theorem s_28 : checkTerras10BitTree 25 10 131072 1073859071 1594323 13062120188 = true := rfl
private theorem s_29 : checkTerras10BitTree 25 10 131072 1073752575 4782969 39182474402 = true := rfl
private theorem s_30 : checkTerras10BitTree 25 10 131072 1073818111 1594323 13061621962 = true := rfl
private theorem s_31 : checkTerras10BitTree 25 10 131072 1073785343 4782969 39183670144 = true := rfl
private theorem s_32 : checkTerras10BitTree 25 9 262144 1073850879 14348907 58779092443 = true := rfl
private theorem s_33 : checkTerras10BitTree 25 9 262144 1073981951 43046721 176358800690 = true := rfl
private theorem s_34 : checkTerras10BitTree 25 9 262144 1073768959 43046721 176323825228 = true := rfl
private theorem s_35 : checkTerras10BitTree 25 9 262144 1073900031 129140163 529036045766 = true := rfl
private theorem s_36 : checkTerras10BitTree 25 9 262144 1073834495 14348907 58778195636 = true := rfl
private theorem s_37 : checkTerras10BitTree 25 9 262144 1073965567 43046721 176356110269 = true := rfl
private theorem s_38 : checkTerras10BitTree 25 10 131072 1073801727 4782969 39184268015 = true := rfl
private theorem s_39 : checkTerras10BitTree 25 9 262144 1073867263 43046721 176339967749 = true := rfl
private theorem s_40 : checkTerras10BitTree 25 9 262144 1073998335 14348907 58787163703 = true := rfl
private theorem s_41 : checkTerras10BitTree 25 11 65536 1073748479 531441 8707183319 = true := rfl
private theorem s_42 : checkTerras10BitTree 25 11 65536 1073781247 177147 2902483013 = true := rfl
private theorem s_43 : checkTerras10BitTree 25 11 65536 1073764863 531441 8707316179 = true := rfl
private theorem s_44 : checkTerras10BitTree 25 10 131072 1073797631 4782969 39184118549 = true := rfl
private theorem s_45 : checkTerras10BitTree 25 10 131072 1073863167 1594323 13062170011 = true := rfl
private theorem s_46 : checkTerras10BitTree 25 10 131072 1073756671 4782969 39182623870 = true := rfl
private theorem s_47 : checkTerras10BitTree 25 9 262144 1073822207 14348907 58777523032 = true := rfl
private theorem s_48 : checkTerras10BitTree 25 9 262144 1073953279 43046721 176354092457 = true := rfl
private theorem s_49 : checkTerras10BitTree 25 10 131072 1073789439 1594323 13061273204 = true := rfl
private theorem s_50 : checkTerras10BitTree 25 10 131072 1073854975 4782969 39186211097 = true := rfl
private theorem s_51 : checkTerras10BitTree 25 11 65536 1073773055 531441 8707382609 = true := rfl
private theorem s_52 : checkTerras10BitTree 25 10 131072 1073805823 4782969 39184417484 = true := rfl
private theorem s_53 : checkTerras10BitTree 25 10 131072 1073871359 1594323 13062269656 = true := rfl
private theorem s_54 : checkTerras10BitTree 25 12 32768 1073743359 59049 1934920400 = true := rfl
private theorem s_55 : checkTerras10BitTree 25 11 65536 1073759743 177147 2902424887 = true := rfl
private theorem s_56 : checkTerras10BitTree 25 11 65536 1073792511 531441 8707540382 = true := rfl
private theorem s_57 : checkTerras10BitTree 25 11 65536 1073751551 531441 8707208231 = true := rfl
private theorem s_58 : checkTerras10BitTree 25 11 65536 1073784319 177147 2902491317 = true := rfl
private theorem s_59 : checkTerras10BitTree 25 11 65536 1073767935 531441 8707341091 = true := rfl
private theorem s_60 : checkTerras10BitTree 25 10 131072 1073800703 4782969 39184230653 = true := rfl
private theorem s_61 : checkTerras10BitTree 25 10 131072 1073866239 1594323 13062207379 = true := rfl
private theorem s_62 : checkTerras10BitTree 25 13 16384 1073747455 19683 1289951854 = true := rfl
private theorem s_63 : checkTerras10BitTree 25 11 65536 1073755647 531441 8707241447 = true := rfl
private theorem s_64 : checkTerras10BitTree 25 11 65536 1073788415 177147 2902502389 = true := rfl
private theorem s_65 : checkTerras10BitTree 25 12 32768 1073772031 59049 1934972068 = true := rfl
private theorem s_66 : checkTerras10BitTree 25 11 65536 1073745407 177147 2902386136 = true := rfl
private theorem s_67 : checkTerras10BitTree 25 11 65536 1073778175 531441 8707424129 = true := rfl
private theorem s_68 : checkTerras10BitTree 25 12 32768 1073761791 59049 1934953615 = true := rfl
private theorem s_69 : checkTerras10BitTree 25 11 65536 1073753599 531441 8707224838 = true := rfl
private theorem s_70 : checkTerras10BitTree 25 10 131072 1073786367 1594323 13061235838 = true := rfl
private theorem s_71 : checkTerras10BitTree 25 10 131072 1073851903 4782969 39186098999 = true := rfl
private theorem s_72 : checkTerras10BitTree 25 11 65536 1073769983 177147 2902452566 = true := rfl
private theorem s_73 : checkTerras10BitTree 25 11 65536 1073802751 531441 8707623419 = true := rfl
private theorem s_74 : checkTerras10BitTree 25 11 65536 1073749503 531441 8707191623 = true := rfl
private theorem s_75 : checkTerras10BitTree 25 11 65536 1073782271 177147 2902485781 = true := rfl
private theorem s_76 : checkTerras10BitTree 25 11 65536 1073765887 531441 8707324483 = true := rfl
private theorem s_77 : checkTerras10BitTree 25 10 131072 1073798655 4782969 39184155917 = true := rfl
private theorem s_78 : checkTerras10BitTree 25 10 131072 1073864191 1594323 13062182467 = true := rfl
private theorem s_79 : checkTerras10BitTree 25 10 131072 1073757695 4782969 39182661238 = true := rfl
private theorem s_80 : checkTerras10BitTree 25 9 262144 1073823231 14348907 58777579084 = true := rfl
private theorem s_81 : checkTerras10BitTree 25 9 262144 1073954303 43046721 176354260613 = true := rfl
private theorem s_82 : checkTerras10BitTree 25 10 131072 1073790463 1594323 13061285660 = true := rfl
private theorem s_83 : checkTerras10BitTree 25 10 131072 1073855999 4782969 39186248465 = true := rfl
private theorem s_84 : checkTerras10BitTree 25 11 65536 1073774079 531441 8707390913 = true := rfl
private theorem s_85 : checkTerras10BitTree 25 10 131072 1073806847 4782969 39184454852 = true := rfl
private theorem s_86 : checkTerras10BitTree 25 10 131072 1073872383 1594323 13062282112 = true := rfl
private theorem s_87 : checkTerras10BitTree 25 12 32768 1073741979 59049 1934917915 = true := rfl
private theorem s_88 : checkTerras10BitTree 25 11 65536 1073758363 531441 8707263479 = true := rfl
private theorem s_89 : checkTerras10BitTree 25 11 65536 1073791131 177147 2902509733 = true := rfl
private theorem s_90 : checkTerras10BitTree 25 13 16384 1073750171 19683 1289955118 = true := rfl
private theorem s_91 : checkTerras10BitTree 25 12 32768 1073743003 59049 1934919760 = true := rfl
private theorem s_92 : checkTerras10BitTree 25 11 65536 1073759387 177147 2902423927 = true := rfl
private theorem s_93 : checkTerras10BitTree 25 11 65536 1073792155 531441 8707537502 = true := rfl
private theorem s_94 : checkTerras10BitTree 25 13 16384 1073751195 19683 1289956348 = true := rfl
private theorem s_95 : checkTerras10BitTree 25 11 65536 1073745051 531441 8707155527 = true := rfl
private theorem s_96 : checkTerras10BitTree 25 11 65536 1073777819 177147 2902473749 = true := rfl
private theorem s_97 : checkTerras10BitTree 25 11 65536 1073761435 531441 8707288387 = true := rfl
private theorem s_98 : checkTerras10BitTree 25 10 131072 1073794203 4782969 39183993485 = true := rfl
private theorem s_99 : checkTerras10BitTree 25 10 131072 1073859739 1594323 13062128323 = true := rfl
private theorem s_100 : checkTerras10BitTree 25 11 65536 1073753243 177147 2902407319 = true := rfl
private theorem s_101 : checkTerras10BitTree 25 11 65536 1073786011 531441 8707487678 = true := rfl
private theorem s_102 : checkTerras10BitTree 25 12 32768 1073769627 59049 1934967737 = true := rfl
private theorem s_103 : checkTerras10BitTree 25 11 65536 1073749147 531441 8707188743 = true := rfl
private theorem s_104 : checkTerras10BitTree 25 11 65536 1073781915 177147 2902484821 = true := rfl
private theorem s_105 : checkTerras10BitTree 25 12 32768 1073765531 59049 1934960356 = true := rfl
private theorem s_106 : checkTerras10BitTree 25 13 16384 1073757339 19683 1289963729 = true := rfl
private theorem s_107 : checkTerras10BitTree 25 11 65536 1073742491 531441 8707134766 = true := rfl
private theorem s_108 : checkTerras10BitTree 25 10 131072 1073775259 1594323 13061100730 = true := rfl
private theorem s_109 : checkTerras10BitTree 25 10 131072 1073840795 4782969 39185693675 = true := rfl
private theorem s_110 : checkTerras10BitTree 25 11 65536 1073758875 177147 2902422542 = true := rfl
private theorem s_111 : checkTerras10BitTree 25 11 65536 1073791643 531441 8707533347 = true := rfl
private theorem s_112 : checkTerras10BitTree 25 12 32768 1073750683 59049 1934933599 = true := rfl
private theorem s_113 : checkTerras10BitTree 25 11 65536 1073767067 531441 8707334057 = true := rfl
private theorem s_114 : checkTerras10BitTree 25 11 65536 1073799835 177147 2902533259 = true := rfl
private theorem s_115 : checkTerras10BitTree 25 10 131072 1073746587 4782969 39182255914 = true := rfl
private theorem s_116 : checkTerras10BitTree 25 9 262144 1073812123 14348907 58776971098 = true := rfl
private theorem s_117 : checkTerras10BitTree 25 9 262144 1073943195 43046721 176352436655 = true := rfl
private theorem s_118 : checkTerras10BitTree 25 10 131072 1073779355 1594323 13061150552 = true := rfl
private theorem s_119 : checkTerras10BitTree 25 10 131072 1073844891 4782969 39185843141 = true := rfl
private theorem s_120 : checkTerras10BitTree 25 11 65536 1073762971 531441 8707300841 = true := rfl
private theorem s_121 : checkTerras10BitTree 25 10 131072 1073795739 4782969 39184049528 = true := rfl
private theorem s_122 : checkTerras10BitTree 25 10 131072 1073861275 1594323 13062147004 = true := rfl
private theorem s_123 : checkTerras10BitTree 25 11 65536 1073754779 531441 8707234411 = true := rfl
private theorem s_124 : checkTerras10BitTree 25 10 131072 1073787547 4782969 39183750593 = true := rfl
private theorem s_125 : checkTerras10BitTree 25 10 131072 1073853083 1594323 13062047359 = true := rfl
private theorem s_126 : checkTerras10BitTree 25 11 65536 1073771163 177147 2902455757 = true := rfl
private theorem s_127 : checkTerras10BitTree 25 11 65536 1073803931 531441 8707632992 = true := rfl
private theorem s_128 : checkTerras10BitTree 25 11 65536 1073744539 531441 8707151375 = true := rfl
private theorem s_129 : checkTerras10BitTree 25 11 65536 1073777307 177147 2902472365 = true := rfl
private theorem s_130 : checkTerras10BitTree 25 12 32768 1073760923 59049 1934952052 = true := rfl
private theorem s_131 : checkTerras10BitTree 25 13 16384 1073752731 19683 1289958193 = true := rfl
private theorem s_132 : checkTerras10BitTree 25 11 65536 1073748635 177147 2902394863 = true := rfl
private theorem s_133 : checkTerras10BitTree 25 11 65536 1073781403 531441 8707450310 = true := rfl
private theorem s_134 : checkTerras10BitTree 25 12 32768 1073765019 59049 1934959433 = true := rfl
private theorem s_135 : checkTerras10BitTree 25 11 65536 1073756827 531441 8707251019 = true := rfl
private theorem s_136 : checkTerras10BitTree 25 10 131072 1073789595 4782969 39183825329 = true := rfl
private theorem s_137 : checkTerras10BitTree 25 10 131072 1073855131 1594323 13062072271 = true := rfl
private theorem s_138 : checkTerras10BitTree 25 11 65536 1073773211 177147 2902461293 = true := rfl
private theorem s_139 : checkTerras10BitTree 25 11 65536 1073805979 531441 8707649600 = true := rfl
private theorem s_140 : checkTerras10BitTree 25 11 65536 1073743515 177147 2902381024 = true := rfl
private theorem s_141 : checkTerras10BitTree 25 11 65536 1073776283 531441 8707408793 = true := rfl
private theorem s_142 : checkTerras10BitTree 25 12 32768 1073759899 59049 1934950207 = true := rfl
private theorem s_143 : checkTerras10BitTree 25 13 16384 1073751707 19683 1289956963 = true := rfl
private theorem s_144 : checkTerras10BitTree 25 11 65536 1073745563 531441 8707159678 = true := rfl
private theorem s_145 : checkTerras10BitTree 25 10 131072 1073778331 1594323 13061138098 = true := rfl
private theorem s_146 : checkTerras10BitTree 25 10 131072 1073843867 4782969 39185805779 = true := rfl
private theorem s_147 : checkTerras10BitTree 25 11 65536 1073761947 177147 2902430846 = true := rfl
private theorem s_148 : checkTerras10BitTree 25 11 65536 1073794715 531441 8707558259 = true := rfl
private theorem s_149 : checkTerras10BitTree 25 12 32768 1073753755 59049 1934939135 = true := rfl
private theorem s_150 : checkTerras10BitTree 25 11 65536 1073770139 531441 8707358969 = true := rfl
private theorem s_151 : checkTerras10BitTree 25 11 65536 1073802907 177147 2902541563 = true := rfl
private theorem s_152 : checkTerras10BitTree 25 12 32768 1073749659 59049 1934931754 = true := rfl
private theorem s_153 : checkTerras10BitTree 25 11 65536 1073766043 177147 2902441918 = true := rfl
private theorem s_154 : checkTerras10BitTree 25 11 65536 1073798811 531441 8707591475 = true := rfl
private theorem s_155 : checkTerras10BitTree 25 13 16384 1073757851 19683 1289964344 = true := rfl
private theorem s_156 : checkTerras10BitTree 25 13 16384 1073742235 19683 1289945584 = true := rfl
private theorem s_157 : checkTerras10BitTree 25 11 65536 1073750427 177147 2902399708 = true := rfl
private theorem s_158 : checkTerras10BitTree 25 11 65536 1073783195 531441 8707464845 = true := rfl
private theorem s_159 : checkTerras10BitTree 25 12 32768 1073766811 59049 1934962663 = true := rfl
private theorem s_160 : checkTerras10BitTree 25 11 65536 1073744283 177147 2902383100 = true := rfl
private theorem s_161 : checkTerras10BitTree 25 11 65536 1073777051 531441 8707415021 = true := rfl
private theorem s_162 : checkTerras10BitTree 25 12 32768 1073760667 59049 1934951591 = true := rfl
private theorem s_163 : checkTerras10BitTree 25 11 65536 1073752475 531441 8707215730 = true := rfl
private theorem s_164 : checkTerras10BitTree 25 10 131072 1073785243 1594323 13061222176 = true := rfl
private theorem s_165 : checkTerras10BitTree 25 10 131072 1073850779 4782969 39186058013 = true := rfl
private theorem s_166 : checkTerras10BitTree 25 11 65536 1073768859 177147 2902449530 = true := rfl
private theorem s_167 : checkTerras10BitTree 25 11 65536 1073801627 531441 8707614311 = true := rfl
private theorem s_168 : checkTerras10BitTree 25 13 16384 1073748379 19683 1289952965 = true := rfl
private theorem s_169 : checkTerras10BitTree 25 12 32768 1073756571 59049 1934944210 = true := rfl
private theorem s_170 : checkTerras10BitTree 25 11 65536 1073772955 177147 2902460602 = true := rfl
private theorem s_171 : checkTerras10BitTree 25 11 65536 1073805723 531441 8707647527 = true := rfl
private theorem s_172 : checkTerras10BitTree 25 11 65536 1073749403 531441 8707190822 = true := rfl
private theorem s_173 : checkTerras10BitTree 25 11 65536 1073782171 177147 2902485514 = true := rfl
private theorem s_174 : checkTerras10BitTree 25 12 32768 1073765787 59049 1934960818 = true := rfl
private theorem s_175 : checkTerras10BitTree 25 13 16384 1073757595 19683 1289964037 = true := rfl
private theorem s_176 : checkTerras10BitTree 25 11 65536 1073741851 531441 8707129577 = true := rfl
private theorem s_177 : checkTerras10BitTree 25 11 65536 1073774619 177147 2902465099 = true := rfl
private theorem s_178 : checkTerras10BitTree 25 12 32768 1073758235 59049 1934947208 = true := rfl
private theorem s_179 : checkTerras10BitTree 25 10 131072 1073750043 1594323 13060794010 = true := rfl
private theorem s_180 : checkTerras10BitTree 25 10 131072 1073815579 4782969 39184773515 = true := rfl
private theorem s_181 : checkTerras10BitTree 25 11 65536 1073782811 531441 8707461727 = true := rfl
private theorem s_182 : checkTerras10BitTree 25 11 65536 1073766427 531441 8707328867 = true := rfl
private theorem s_183 : checkTerras10BitTree 25 11 65536 1073799195 177147 2902531529 = true := rfl
private theorem s_184 : checkTerras10BitTree 25 13 16384 1073745947 19683 1289950043 = true := rfl
private theorem s_185 : checkTerras10BitTree 25 12 32768 1073754139 59049 1934939827 = true := rfl
private theorem s_186 : checkTerras10BitTree 25 11 65536 1073770523 531441 8707362083 = true := rfl
private theorem s_187 : checkTerras10BitTree 25 11 65536 1073803291 177147 2902542601 = true := rfl
private theorem s_188 : checkTerras10BitTree 25 11 65536 1073747995 531441 8707179401 = true := rfl
private theorem s_189 : checkTerras10BitTree 25 11 65536 1073780763 177147 2902481707 = true := rfl
private theorem s_190 : checkTerras10BitTree 25 12 32768 1073764379 59049 1934958280 = true := rfl
private theorem s_191 : checkTerras10BitTree 25 13 16384 1073756187 19683 1289962345 = true := rfl
private theorem s_192 : checkTerras10BitTree 25 11 65536 1073742875 177147 2902379293 = true := rfl
private theorem s_193 : checkTerras10BitTree 25 11 65536 1073775643 531441 8707403600 = true := rfl
private theorem s_194 : checkTerras10BitTree 25 10 131072 1073759259 4782969 39182718329 = true := rfl
private theorem s_195 : checkTerras10BitTree 25 10 131072 1073824795 1594323 13061703271 = true := rfl
private theorem s_196 : checkTerras10BitTree 25 11 65536 1073792027 531441 8707536460 = true := rfl
private theorem s_197 : checkTerras10BitTree 25 10 131072 1073751067 1594323 13060806464 = true := rfl
private theorem s_198 : checkTerras10BitTree 25 10 131072 1073816603 4782969 39184810877 = true := rfl
private theorem s_199 : checkTerras10BitTree 25 9 262144 1073783835 14348907 58775422702 = true := rfl
private theorem s_200 : checkTerras10BitTree 25 9 262144 1073914907 43046721 176347791467 = true := rfl
private theorem s_201 : checkTerras10BitTree 25 10 131072 1073849371 4782969 39186006619 = true := rfl
private theorem s_202 : checkTerras10BitTree 25 10 131072 1073767451 4782969 39183017264 = true := rfl
private theorem s_203 : checkTerras10BitTree 25 10 131072 1073832987 1594323 13061802916 = true := rfl
private theorem s_204 : checkTerras10BitTree 25 11 65536 1073800219 531441 8707602890 = true := rfl
private theorem s_205 : checkTerras10BitTree 25 10 131072 1073746971 1594323 13060756642 = true := rfl
private theorem s_206 : checkTerras10BitTree 25 10 131072 1073812507 4782969 39184661411 = true := rfl
private theorem s_207 : checkTerras10BitTree 25 11 65536 1073779739 531441 8707436815 = true := rfl
private theorem s_208 : checkTerras10BitTree 25 11 65536 1073763355 531441 8707303955 = true := rfl
private theorem s_209 : checkTerras10BitTree 25 11 65536 1073796123 177147 2902523225 = true := rfl
private theorem s_210 : checkTerras10BitTree 25 12 32768 1073755163 59049 1934941672 = true := rfl
private theorem s_211 : checkTerras10BitTree 25 11 65536 1073771547 177147 2902456795 = true := rfl
private theorem s_212 : checkTerras10BitTree 25 11 65536 1073804315 531441 8707636106 = true := rfl
private theorem s_213 : checkTerras10BitTree 25 11 65536 1073744923 177147 2902384829 = true := rfl
private theorem s_214 : checkTerras10BitTree 25 11 65536 1073777691 531441 8707420208 = true := rfl
private theorem s_215 : checkTerras10BitTree 25 10 131072 1073761307 4782969 39182793065 = true := rfl
private theorem s_216 : checkTerras10BitTree 25 10 131072 1073826843 1594323 13061728183 = true := rfl
private theorem s_217 : checkTerras10BitTree 25 11 65536 1073794075 531441 8707553068 = true := rfl
private theorem s_218 : checkTerras10BitTree 25 11 65536 1073753115 531441 8707220918 = true := rfl
private theorem s_219 : checkTerras10BitTree 25 11 65536 1073785883 177147 2902495546 = true := rfl
private theorem s_220 : checkTerras10BitTree 25 12 32768 1073769499 59049 1934967506 = true := rfl
private theorem s_221 : checkTerras10BitTree 25 11 65536 1073749019 177147 2902395901 = true := rfl
private theorem s_222 : checkTerras10BitTree 25 11 65536 1073781787 531441 8707453424 = true := rfl
private theorem s_223 : checkTerras10BitTree 25 12 32768 1073765403 59049 1934960125 = true := rfl
private theorem s_224 : checkTerras10BitTree 25 13 16384 1073757211 19683 1289963575 = true := rfl
private theorem s_225 : checkTerras10BitTree 25 12 32768 1073746459 59049 1934925988 = true := rfl
private theorem s_226 : checkTerras10BitTree 25 11 65536 1073762843 177147 2902433269 = true := rfl
private theorem s_227 : checkTerras10BitTree 25 11 65536 1073795611 531441 8707565528 = true := rfl
private theorem s_228 : checkTerras10BitTree 25 13 16384 1073754651 19683 1289960500 = true := rfl
private theorem s_229 : checkTerras10BitTree 25 12 32768 1073747483 59049 1934927833 = true := rfl
private theorem s_230 : checkTerras10BitTree 25 11 65536 1073763867 531441 8707308110 = true := rfl
private theorem s_231 : checkTerras10BitTree 25 11 65536 1073796635 177147 2902524610 = true := rfl
private theorem s_232 : checkTerras10BitTree 25 13 16384 1073755675 19683 1289961730 = true := rfl
private theorem s_233 : checkTerras10BitTree 25 13 16384 1073745435 19683 1289949428 = true := rfl
private theorem s_234 : checkTerras10BitTree 25 11 65536 1073753627 177147 2902408357 = true := rfl
private theorem s_235 : checkTerras10BitTree 25 11 65536 1073786395 531441 8707490792 = true := rfl
private theorem s_236 : checkTerras10BitTree 25 12 32768 1073770011 59049 1934968429 = true := rfl
private theorem s_237 : checkTerras10BitTree 25 11 65536 1073749531 177147 2902397285 = true := rfl
private theorem s_238 : checkTerras10BitTree 25 11 65536 1073782299 531441 8707457576 = true := rfl
private theorem s_239 : checkTerras10BitTree 25 10 131072 1073765915 4782969 39182961221 = true := rfl
private theorem s_240 : checkTerras10BitTree 25 10 131072 1073831451 1594323 13061784235 = true := rfl
private theorem s_241 : checkTerras10BitTree 25 11 65536 1073798683 531441 8707590436 = true := rfl
private theorem s_242 : checkTerras10BitTree 25 11 65536 1073757723 531441 8707258286 = true := rfl
private theorem s_243 : checkTerras10BitTree 25 11 65536 1073790491 177147 2902508002 = true := rfl
private theorem s_244 : checkTerras10BitTree 25 12 32768 1073774107 59049 1934975810 = true := rfl

/-- Pure-kernel Terras-10 branch certificate (`rem = 17`, `881107` `T10` steps). -/
theorem w30_br_5010 : checkTerras10BitTree 25 17 1024 1073742335 19683 20639131249 = true :=
  (checkTerras10BitTree_step_odd 25 16 1024 1073742335 19683 20639131249 rfl (checkTerras10BitTree_step_even 25 15 2048 1073742335 59049 30958696874 rfl (checkTerras10BitTree_step_odd 25 14 4096 1073742335 59049 15479348437 rfl (checkTerras10BitTree_step_even 25 13 8192 1073742335 177147 23219022656 rfl (checkTerras10BitTree_step_even 25 12 16384 1073742335 177147 11609511328 rfl (checkTerras10BitTree_step_even 25 11 32768 1073742335 177147 5804755664 rfl s_0 s_1) (checkTerras10BitTree_step_odd 25 11 32768 1073758719 531441 17414532713 rfl (checkTerras10BitTree_step_even 25 10 65536 1073758719 1594323 26121799070 rfl s_2 s_3) s_4)) (checkTerras10BitTree_step_odd 25 12 16384 1073750527 531441 34828799705 rfl (checkTerras10BitTree_step_even 25 11 32768 1073750527 1594323 52243199558 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073750527 1594323 26121599779 rfl s_5 s_6) (checkTerras10BitTree_step_even 25 10 65536 1073783295 4782969 78367190822 rfl s_7 (checkTerras10BitTree_step_odd 25 9 131072 1073848831 14348907 117557960687 rfl s_8 s_9))) (checkTerras10BitTree_step_odd 25 11 32768 1073766911 531441 17414665573 rfl (checkTerras10BitTree_step_even 25 10 65536 1073766911 1594323 26121998360 rfl s_10 s_11) s_12))) (checkTerras10BitTree_step_odd 25 13 8192 1073746431 59049 7739703743 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073746431 177147 11609555615 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073746431 531441 17414333423 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073746431 1594323 26121500135 rfl s_13 s_14) s_15) (checkTerras10BitTree_step_odd 25 11 32768 1073762815 177147 5804866381 rfl s_16 s_17)) (checkTerras10BitTree_step_even 25 12 16384 1073754623 59049 3869881396 rfl s_18 (checkTerras10BitTree_step_even 25 11 32768 1073771007 177147 5804910668 rfl s_19 s_20)))) (checkTerras10BitTree_step_odd 25 14 4096 1073744383 177147 46438133885 rfl (checkTerras10BitTree_step_even 25 13 8192 1073744383 531441 69657200828 rfl (checkTerras10BitTree_step_even 25 12 16384 1073744383 531441 34828600414 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073744383 531441 17414300207 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073744383 1594323 26121450311 rfl s_21 s_22) s_23) (checkTerras10BitTree_step_odd 25 11 32768 1073760767 1594323 52243697783 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073760767 4782969 78365546675 rfl (checkTerras10BitTree_step_odd 25 9 131072 1073760767 14348907 117548320013 rfl s_24 s_25) s_26) (checkTerras10BitTree_step_odd 25 10 65536 1073793535 1594323 26122646053 rfl s_27 s_28))) (checkTerras10BitTree_step_even 25 12 16384 1073752575 1594323 104486598404 rfl (checkTerras10BitTree_step_even 25 11 32768 1073752575 1594323 52243299202 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073752575 1594323 26121649601 rfl s_29 s_30) (checkTerras10BitTree_step_even 25 10 65536 1073785343 4782969 78367340288 rfl s_31 (checkTerras10BitTree_step_even 25 9 131072 1073850879 14348907 117558184886 rfl s_32 s_33))) (checkTerras10BitTree_step_odd 25 11 32768 1073768959 4782969 156732289091 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073768959 14348907 235098433637 rfl (checkTerras10BitTree_step_even 25 9 131072 1073768959 43046721 352647650456 rfl s_34 s_35) (checkTerras10BitTree_step_even 25 9 131072 1073834495 14348907 117556391272 rfl s_36 s_37)) (checkTerras10BitTree_step_even 25 10 65536 1073801727 4782969 78368536030 rfl s_38 (checkTerras10BitTree_step_odd 25 9 131072 1073867263 14348907 117559978499 rfl s_39 s_40))))) (checkTerras10BitTree_step_even 25 13 8192 1073748479 177147 23219155516 rfl (checkTerras10BitTree_step_even 25 12 16384 1073748479 177147 11609577758 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073748479 177147 5804788879 rfl s_41 s_42) (checkTerras10BitTree_step_even 25 11 32768 1073764863 531441 17414632358 rfl s_43 (checkTerras10BitTree_step_odd 25 10 65536 1073797631 1594323 26122745699 rfl s_44 s_45))) (checkTerras10BitTree_step_odd 25 12 16384 1073756671 531441 34828998995 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073756671 1594323 52243498493 rfl (checkTerras10BitTree_step_even 25 10 65536 1073756671 4782969 78365247740 rfl s_46 (checkTerras10BitTree_step_even 25 9 131072 1073822207 14348907 117555046064 rfl s_47 s_48)) (checkTerras10BitTree_step_even 25 10 65536 1073789439 1594323 26122546408 rfl s_49 s_50)) (checkTerras10BitTree_step_even 25 11 32768 1073773055 531441 17414765218 rfl s_51 (checkTerras10BitTree_step_odd 25 10 65536 1073805823 1594323 26122944989 rfl s_52 s_53)))))) (checkTerras10BitTree_step_even 25 15 2048 1073743359 19683 10319575466 rfl (checkTerras10BitTree_step_odd 25 14 4096 1073743359 19683 5159787733 rfl (checkTerras10BitTree_step_even 25 13 8192 1073743359 59049 7739681600 rfl (checkTerras10BitTree_step_even 25 12 16384 1073743359 59049 3869840800 rfl s_54 (checkTerras10BitTree_step_even 25 11 32768 1073759743 177147 5804849774 rfl s_55 s_56)) (checkTerras10BitTree_step_even 25 12 16384 1073751551 177147 11609610974 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073751551 177147 5804805487 rfl s_57 s_58) (checkTerras10BitTree_step_even 25 11 32768 1073767935 531441 17414682182 rfl s_59 (checkTerras10BitTree_step_odd 25 10 65536 1073800703 1594323 26122820435 rfl s_60 s_61)))) (checkTerras10BitTree_step_even 25 13 8192 1073747455 19683 2579903708 rfl s_62 (checkTerras10BitTree_step_odd 25 12 16384 1073755647 59049 3869885087 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073755647 177147 5804827631 rfl s_63 s_64) s_65))) (checkTerras10BitTree_step_even 25 14 4096 1073745407 59049 15479392724 rfl (checkTerras10BitTree_step_even 25 13 8192 1073745407 59049 7739696362 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073745407 59049 3869848181 rfl (checkTerras10BitTree_step_even 25 11 32768 1073745407 177147 5804772272 rfl s_66 s_67) s_68) (checkTerras10BitTree_step_odd 25 12 16384 1073753599 177147 11609633117 rfl (checkTerras10BitTree_step_even 25 11 32768 1073753599 531441 17414449676 rfl s_69 (checkTerras10BitTree_step_even 25 10 65536 1073786367 1594323 26122471676 rfl s_70 s_71)) (checkTerras10BitTree_step_even 25 11 32768 1073769983 177147 5804905132 rfl s_72 s_73))) (checkTerras10BitTree_step_even 25 13 8192 1073749503 177147 23219177660 rfl (checkTerras10BitTree_step_even 25 12 16384 1073749503 177147 11609588830 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073749503 177147 5804794415 rfl s_74 s_75) (checkTerras10BitTree_step_even 25 11 32768 1073765887 531441 17414648966 rfl s_76 (checkTerras10BitTree_step_odd 25 10 65536 1073798655 1594323 26122770611 rfl s_77 s_78))) (checkTerras10BitTree_step_odd 25 12 16384 1073757695 531441 34829032211 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073757695 1594323 52243548317 rfl (checkTerras10BitTree_step_even 25 10 65536 1073757695 4782969 78365322476 rfl s_79 (checkTerras10BitTree_step_even 25 9 131072 1073823231 14348907 117555158168 rfl s_80 s_81)) (checkTerras10BitTree_step_even 25 10 65536 1073790463 1594323 26122571320 rfl s_82 s_83)) (checkTerras10BitTree_step_even 25 11 32768 1073774079 531441 17414781826 rfl s_84 (checkTerras10BitTree_step_odd 25 10 65536 1073806847 1594323 26122969901 rfl s_85 s_86)))))))

/-- Pure-kernel Terras-10 branch certificate (`rem = 19`, `772601` `T10` steps). -/
theorem w30_br_421 : checkTerras10BitTree 25 19 256 1073741979 729 3057648061 = true :=
  (checkTerras10BitTree_step_odd 25 18 256 1073741979 729 3057648061 rfl (checkTerras10BitTree_step_even 25 17 512 1073741979 2187 4586472092 rfl (checkTerras10BitTree_step_even 25 16 1024 1073741979 2187 2293236046 rfl (checkTerras10BitTree_step_odd_prune 25 15 2048 1073741979 2187 1146618023 rfl rfl rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 1073741979 6561 1719927035 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 1073741979 19683 2579890553 rfl (checkTerras10BitTree_step_even 25 12 16384 1073741979 59049 3869835830 rfl s_87 (checkTerras10BitTree_step_odd 25 11 32768 1073758363 177147 5804842319 rfl s_88 s_89)) s_90))) (checkTerras10BitTree_step_even 25 15 2048 1073743003 6561 3439857350 rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 1073743003 6561 1719928675 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 1073743003 19683 2579893013 rfl (checkTerras10BitTree_step_even 25 12 16384 1073743003 59049 3869839520 rfl s_91 (checkTerras10BitTree_step_even 25 11 32768 1073759387 177147 5804847854 rfl s_92 s_93)) s_94)) (checkTerras10BitTree_step_odd 25 14 4096 1073745051 19683 5159795867 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073745051 59049 7739693801 rfl (checkTerras10BitTree_step_even 25 12 16384 1073745051 177147 11609540702 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073745051 177147 5804770351 rfl s_95 s_96) (checkTerras10BitTree_step_even 25 11 32768 1073761435 531441 17414576774 rfl s_97 (checkTerras10BitTree_step_odd 25 10 65536 1073794203 1594323 26122662323 rfl s_98 s_99))) (checkTerras10BitTree_step_odd 25 12 16384 1073753243 59049 3869876425 rfl (checkTerras10BitTree_step_even 25 11 32768 1073753243 177147 5804814638 rfl s_100 s_101) s_102)) (checkTerras10BitTree_step_odd 25 13 8192 1073749147 19683 2579907775 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073749147 59049 3869861663 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073749147 177147 5804792495 rfl s_103 s_104) s_105) s_106)))) (checkTerras10BitTree_step_odd 25 16 1024 1073742491 6561 6879711419 rfl (checkTerras10BitTree_step_odd 25 15 2048 1073742491 19683 10319567129 rfl (checkTerras10BitTree_step_even 25 14 4096 1073742491 59049 15479350694 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073742491 59049 7739675347 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073742491 177147 11609513021 rfl (checkTerras10BitTree_step_even 25 11 32768 1073742491 531441 17414269532 rfl s_107 (checkTerras10BitTree_step_even 25 10 65536 1073775259 1594323 26122201460 rfl s_108 s_109)) (checkTerras10BitTree_step_even 25 11 32768 1073758875 177147 5804845084 rfl s_110 s_111)) (checkTerras10BitTree_step_even 25 12 16384 1073750683 59049 3869867198 rfl s_112 (checkTerras10BitTree_step_odd 25 11 32768 1073767067 177147 5804889371 rfl s_113 s_114))) (checkTerras10BitTree_step_odd 25 13 8192 1073746587 177147 23219114615 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073746587 531441 34828671923 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073746587 1594323 52243007885 rfl (checkTerras10BitTree_step_even 25 10 65536 1073746587 4782969 78364511828 rfl s_115 (checkTerras10BitTree_step_even 25 9 131072 1073812123 14348907 117553942196 rfl s_116 s_117)) (checkTerras10BitTree_step_even 25 10 65536 1073779355 1594323 26122301104 rfl s_118 s_119)) (checkTerras10BitTree_step_even 25 11 32768 1073762971 531441 17414601682 rfl s_120 (checkTerras10BitTree_step_odd 25 10 65536 1073795739 1594323 26122699685 rfl s_121 s_122))) (checkTerras10BitTree_step_odd 25 12 16384 1073754779 177147 11609645881 rfl (checkTerras10BitTree_step_even 25 11 32768 1073754779 531441 17414468822 rfl s_123 (checkTerras10BitTree_step_odd 25 10 65536 1073787547 1594323 26122500395 rfl s_124 s_125)) (checkTerras10BitTree_step_even 25 11 32768 1073771163 177147 5804911514 rfl s_126 s_127)))) (checkTerras10BitTree_step_even 25 14 4096 1073744539 19683 5159793406 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073744539 19683 2579896703 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073744539 59049 3869845055 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073744539 177147 5804767583 rfl s_128 s_129) s_130) s_131) (checkTerras10BitTree_step_even 25 13 8192 1073748635 59049 7739719634 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073748635 59049 3869859817 rfl (checkTerras10BitTree_step_even 25 11 32768 1073748635 177147 5804789726 rfl s_132 s_133) s_134) (checkTerras10BitTree_step_odd 25 12 16384 1073756827 177147 11609668025 rfl (checkTerras10BitTree_step_even 25 11 32768 1073756827 531441 17414502038 rfl s_135 (checkTerras10BitTree_step_odd 25 10 65536 1073789595 1594323 26122550219 rfl s_136 s_137)) (checkTerras10BitTree_step_even 25 11 32768 1073773211 177147 5804922586 rfl s_138 s_139))))) (checkTerras10BitTree_step_even 25 15 2048 1073743515 6561 3439858990 rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 1073743515 6561 1719929495 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 1073743515 19683 2579894243 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073743515 59049 3869841365 rfl (checkTerras10BitTree_step_even 25 11 32768 1073743515 177147 5804762048 rfl s_140 s_141) s_142) s_143)) (checkTerras10BitTree_step_odd 25 14 4096 1073745563 19683 5159798327 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073745563 59049 7739697491 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073745563 177147 11609546237 rfl (checkTerras10BitTree_step_even 25 11 32768 1073745563 531441 17414319356 rfl s_144 (checkTerras10BitTree_step_even 25 10 65536 1073778331 1594323 26122276196 rfl s_145 s_146)) (checkTerras10BitTree_step_even 25 11 32768 1073761947 177147 5804861692 rfl s_147 s_148)) (checkTerras10BitTree_step_even 25 12 16384 1073753755 59049 3869878270 rfl s_149 (checkTerras10BitTree_step_odd 25 11 32768 1073770139 177147 5804905979 rfl s_150 s_151))) (checkTerras10BitTree_step_odd 25 13 8192 1073749659 19683 2579909005 rfl (checkTerras10BitTree_step_even 25 12 16384 1073749659 59049 3869863508 rfl s_152 (checkTerras10BitTree_step_even 25 11 32768 1073766043 177147 5804883836 rfl s_153 s_154)) s_155))))) (checkTerras10BitTree_step_odd_prune 25 17 512 1073742235 729 1528824395 rfl rfl rfl (checkTerras10BitTree_step_odd 25 16 1024 1073742235 2187 2293236593 rfl (checkTerras10BitTree_step_even 25 15 2048 1073742235 6561 3439854890 rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 1073742235 6561 1719927445 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 1073742235 19683 2579891168 rfl s_156 (checkTerras10BitTree_step_odd 25 12 16384 1073750427 59049 3869866277 rfl (checkTerras10BitTree_step_even 25 11 32768 1073750427 177147 5804799416 rfl s_157 s_158) s_159))) (checkTerras10BitTree_step_odd 25 14 4096 1073744283 19683 5159792177 rfl (checkTerras10BitTree_step_even 25 13 8192 1073744283 59049 7739688266 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073744283 59049 3869844133 rfl (checkTerras10BitTree_step_even 25 11 32768 1073744283 177147 5804766200 rfl s_160 s_161) s_162) (checkTerras10BitTree_step_odd 25 12 16384 1073752475 177147 11609620973 rfl (checkTerras10BitTree_step_even 25 11 32768 1073752475 531441 17414431460 rfl s_163 (checkTerras10BitTree_step_even 25 10 65536 1073785243 1594323 26122444352 rfl s_164 s_165)) (checkTerras10BitTree_step_even 25 11 32768 1073768859 177147 5804899060 rfl s_166 s_167))) (checkTerras10BitTree_step_even 25 13 8192 1073748379 19683 2579905930 rfl s_168 (checkTerras10BitTree_step_even 25 12 16384 1073756571 59049 3869888420 rfl s_169 (checkTerras10BitTree_step_even 25 11 32768 1073772955 177147 5804921204 rfl s_170 s_171))))) (checkTerras10BitTree_step_even_prune 25 15 2048 1073743259 2187 1146619390 rfl rfl rfl (checkTerras10BitTree_step_even_prune 25 14 4096 1073745307 6561 1719932366 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 1073749403 19683 2579908391 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073749403 59049 3869862587 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073749403 177147 5804793881 rfl s_172 s_173) s_174) s_175))))))

/-- Pure-kernel Terras-10 branch certificate (`rem = 18`, `612186` `T10` steps). -/
theorem w30_br_8 : checkTerras10BitTree 25 18 512 1073741851 2187 4586471545 = true :=
  (checkTerras10BitTree_step_odd 25 17 512 1073741851 2187 4586471545 rfl (checkTerras10BitTree_step_even 25 16 1024 1073741851 6561 6879707318 rfl (checkTerras10BitTree_step_odd 25 15 2048 1073741851 6561 3439853659 rfl (checkTerras10BitTree_step_odd 25 14 4096 1073741851 19683 5159780489 rfl (checkTerras10BitTree_step_even 25 13 8192 1073741851 59049 7739670734 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073741851 59049 3869835367 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073741851 177147 5804753051 rfl s_176 s_177) s_178) (checkTerras10BitTree_step_odd 25 12 16384 1073750043 177147 11609594675 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073750043 531441 17414392013 rfl (checkTerras10BitTree_step_even 25 10 65536 1073750043 1594323 26121588020 rfl s_179 s_180) s_181) (checkTerras10BitTree_step_odd 25 11 32768 1073766427 177147 5804885911 rfl s_182 s_183))) (checkTerras10BitTree_step_even 25 13 8192 1073745947 19683 2579900086 rfl s_184 (checkTerras10BitTree_step_even 25 12 16384 1073754139 59049 3869879654 rfl s_185 (checkTerras10BitTree_step_odd 25 11 32768 1073770523 177147 5804908055 rfl s_186 s_187)))) (checkTerras10BitTree_step_even_prune 25 14 4096 1073743899 6561 1719930110 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 1073747995 19683 2579905007 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073747995 59049 3869857511 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073747995 177147 5804786267 rfl s_188 s_189) s_190) s_191))) (checkTerras10BitTree_step_odd 25 15 2048 1073742875 19683 10319570819 rfl (checkTerras10BitTree_step_odd 25 14 4096 1073742875 59049 15479356229 rfl (checkTerras10BitTree_step_even 25 13 8192 1073742875 177147 23219034344 rfl (checkTerras10BitTree_step_even 25 12 16384 1073742875 177147 11609517172 rfl (checkTerras10BitTree_step_even 25 11 32768 1073742875 177147 5804758586 rfl s_192 s_193) (checkTerras10BitTree_step_odd 25 11 32768 1073759259 531441 17414541479 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073759259 1594323 26121812219 rfl s_194 s_195) s_196)) (checkTerras10BitTree_step_odd 25 12 16384 1073751067 531441 34828817237 rfl (checkTerras10BitTree_step_even 25 11 32768 1073751067 1594323 52243225856 rfl (checkTerras10BitTree_step_even 25 10 65536 1073751067 1594323 26121612928 rfl s_197 s_198) (checkTerras10BitTree_step_odd 25 10 65536 1073783835 4782969 78367230269 rfl (checkTerras10BitTree_step_even 25 9 131072 1073783835 14348907 117550845404 rfl s_199 s_200) s_201)) (checkTerras10BitTree_step_odd 25 11 32768 1073767451 531441 17414674339 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073767451 1594323 26122011509 rfl s_202 s_203) s_204))) (checkTerras10BitTree_step_odd 25 13 8192 1073746971 59049 7739707639 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073746971 177147 11609561459 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073746971 531441 17414342189 rfl (checkTerras10BitTree_step_even 25 10 65536 1073746971 1594323 26121513284 rfl s_205 s_206) s_207) (checkTerras10BitTree_step_odd 25 11 32768 1073763355 177147 5804869303 rfl s_208 s_209)) (checkTerras10BitTree_step_even 25 12 16384 1073755163 59049 3869883344 rfl s_210 (checkTerras10BitTree_step_even 25 11 32768 1073771547 177147 5804913590 rfl s_211 s_212)))) (checkTerras10BitTree_step_odd 25 14 4096 1073744923 19683 5159795251 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073744923 59049 7739692877 rfl (checkTerras10BitTree_step_even 25 12 16384 1073744923 177147 11609539316 rfl (checkTerras10BitTree_step_even 25 11 32768 1073744923 177147 5804769658 rfl s_213 s_214) (checkTerras10BitTree_step_odd 25 11 32768 1073761307 531441 17414574695 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073761307 1594323 26121862043 rfl s_215 s_216) s_217)) (checkTerras10BitTree_step_odd 25 12 16384 1073753115 59049 3869875963 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073753115 177147 5804813945 rfl s_218 s_219) s_220)) (checkTerras10BitTree_step_odd 25 13 8192 1073749019 19683 2579907467 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073749019 59049 3869861201 rfl (checkTerras10BitTree_step_even 25 11 32768 1073749019 177147 5804791802 rfl s_221 s_222) s_223) s_224)))) (checkTerras10BitTree_step_even 25 16 1024 1073742363 2187 2293236866 rfl (checkTerras10BitTree_step_odd_prune 25 15 2048 1073742363 2187 1146618433 rfl rfl rfl (checkTerras10BitTree_step_even_prune 25 14 4096 1073742363 6561 1719927650 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 1073746459 19683 2579901317 rfl (checkTerras10BitTree_step_even 25 12 16384 1073746459 59049 3869851976 rfl s_225 (checkTerras10BitTree_step_even 25 11 32768 1073762843 177147 5804866538 rfl s_226 s_227)) s_228))) (checkTerras10BitTree_step_even 25 15 2048 1073743387 6561 3439858580 rfl (checkTerras10BitTree_step_even_prune 25 14 4096 1073743387 6561 1719929290 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 1073747483 19683 2579903777 rfl (checkTerras10BitTree_step_even 25 12 16384 1073747483 59049 3869855666 rfl s_229 (checkTerras10BitTree_step_odd 25 11 32768 1073763867 177147 5804872073 rfl s_230 s_231)) s_232)) (checkTerras10BitTree_step_even 25 14 4096 1073745435 19683 5159797712 rfl (checkTerras10BitTree_step_even 25 13 8192 1073745435 19683 2579898856 rfl s_233 (checkTerras10BitTree_step_odd 25 12 16384 1073753627 59049 3869877809 rfl (checkTerras10BitTree_step_even 25 11 32768 1073753627 177147 5804816714 rfl s_234 s_235) s_236)) (checkTerras10BitTree_step_odd 25 13 8192 1073749531 59049 7739726093 rfl (checkTerras10BitTree_step_even 25 12 16384 1073749531 177147 11609589140 rfl (checkTerras10BitTree_step_even 25 11 32768 1073749531 177147 5804794570 rfl s_237 s_238) (checkTerras10BitTree_step_odd 25 11 32768 1073765915 531441 17414649431 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073765915 1594323 26121974147 rfl s_239 s_240) s_241)) (checkTerras10BitTree_step_odd 25 12 16384 1073757723 59049 3869892571 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073757723 177147 5804838857 rfl s_242 s_243) s_244))))))

end ValleyTwoPowThirtyOnePartNineZeroPNT

end
