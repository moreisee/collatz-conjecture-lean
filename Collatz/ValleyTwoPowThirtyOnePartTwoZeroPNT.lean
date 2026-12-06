module

public import Collatz.BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

/-!
# Valley Floor Terras-10 Slice 2/10 (`base = 1073741824`, `W = 30`)

100% pure-kernel reduction slice (`2` branch theorem(s), `2104195` `T10` steps, `fuel = 25`).
-/

@[expose] public section

open BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

namespace ValleyTwoPowThirtyOnePartTwoZeroPNT

private theorem s_0 : checkTerras10BitTree 25 12 32768 1073746175 59049 1934925475 = true := rfl
private theorem s_1 : checkTerras10BitTree 25 11 65536 1073762559 531441 8707297499 = true := rfl
private theorem s_2 : checkTerras10BitTree 25 11 65536 1073795327 177147 2902521073 = true := rfl
private theorem s_3 : checkTerras10BitTree 25 13 16384 1073754367 19683 1289960158 = true := rfl
private theorem s_4 : checkTerras10BitTree 25 13 16384 1073744127 19683 1289947856 = true := rfl
private theorem s_5 : checkTerras10BitTree 25 11 65536 1073752319 177147 2902404820 = true := rfl
private theorem s_6 : checkTerras10BitTree 25 11 65536 1073785087 531441 8707480181 = true := rfl
private theorem s_7 : checkTerras10BitTree 25 12 32768 1073768703 59049 1934966071 = true := rfl
private theorem s_8 : checkTerras10BitTree 25 11 65536 1073748223 177147 2902393748 = true := rfl
private theorem s_9 : checkTerras10BitTree 25 11 65536 1073780991 531441 8707446965 = true := rfl
private theorem s_10 : checkTerras10BitTree 25 10 131072 1073764607 1594323 13060971157 = true := rfl
private theorem s_11 : checkTerras10BitTree 25 10 131072 1073830143 4782969 39185304956 = true := rfl
private theorem s_12 : checkTerras10BitTree 25 11 65536 1073797375 531441 8707579825 = true := rfl
private theorem s_13 : checkTerras10BitTree 25 11 65536 1073756415 531441 8707247675 = true := rfl
private theorem s_14 : checkTerras10BitTree 25 11 65536 1073789183 177147 2902504465 = true := rfl
private theorem s_15 : checkTerras10BitTree 25 12 32768 1073772799 59049 1934973452 = true := rfl
private theorem s_16 : checkTerras10BitTree 25 11 65536 1073743103 531441 8707139725 = true := rfl
private theorem s_17 : checkTerras10BitTree 25 10 131072 1073775871 4782969 39183324506 = true := rfl
private theorem s_18 : checkTerras10BitTree 25 10 131072 1073841407 1594323 13061905330 = true := rfl
private theorem s_19 : checkTerras10BitTree 25 11 65536 1073759487 177147 2902424195 = true := rfl
private theorem s_20 : checkTerras10BitTree 25 11 65536 1073792255 531441 8707538306 = true := rfl
private theorem s_21 : checkTerras10BitTree 25 12 32768 1073751295 59049 1934934701 = true := rfl
private theorem s_22 : checkTerras10BitTree 25 11 65536 1073767679 531441 8707339016 = true := rfl
private theorem s_23 : checkTerras10BitTree 25 11 65536 1073800447 177147 2902534912 = true := rfl
private theorem s_24 : checkTerras10BitTree 25 12 32768 1073747199 59049 1934927320 = true := rfl
private theorem s_25 : checkTerras10BitTree 25 11 65536 1073763583 177147 2902435267 = true := rfl
private theorem s_26 : checkTerras10BitTree 25 11 65536 1073796351 531441 8707571522 = true := rfl
private theorem s_27 : checkTerras10BitTree 25 13 16384 1073755391 19683 1289961388 = true := rfl
private theorem s_28 : checkTerras10BitTree 25 11 65536 1073745151 177147 2902385444 = true := rfl
private theorem s_29 : checkTerras10BitTree 25 11 65536 1073777919 531441 8707422053 = true := rfl
private theorem s_30 : checkTerras10BitTree 25 10 131072 1073761535 1594323 13060933789 = true := rfl
private theorem s_31 : checkTerras10BitTree 25 10 131072 1073827071 4782969 39185192852 = true := rfl
private theorem s_32 : checkTerras10BitTree 25 11 65536 1073794303 531441 8707554913 = true := rfl
private theorem s_33 : checkTerras10BitTree 25 11 65536 1073753343 531441 8707222763 = true := rfl
private theorem s_34 : checkTerras10BitTree 25 11 65536 1073786111 177147 2902496161 = true := rfl
private theorem s_35 : checkTerras10BitTree 25 12 32768 1073769727 59049 1934967916 = true := rfl
private theorem s_36 : checkTerras10BitTree 25 11 65536 1073749247 531441 8707189547 = true := rfl
private theorem s_37 : checkTerras10BitTree 25 10 131072 1073782015 4782969 39183548705 = true := rfl
private theorem s_38 : checkTerras10BitTree 25 10 131072 1073847551 1594323 13061980063 = true := rfl
private theorem s_39 : checkTerras10BitTree 25 10 131072 1073765631 1594323 13060983611 = true := rfl
private theorem s_40 : checkTerras10BitTree 25 10 131072 1073831167 4782969 39185342318 = true := rfl
private theorem s_41 : checkTerras10BitTree 25 9 262144 1073798399 43046721 176328659591 = true := rfl
private theorem s_42 : checkTerras10BitTree 25 9 262144 1073929471 14348907 58783394317 = true := rfl
private theorem s_43 : checkTerras10BitTree 25 10 131072 1073863935 4782969 39186538060 = true := rfl
private theorem s_44 : checkTerras10BitTree 25 11 65536 1073757439 177147 2902418659 = true := rfl
private theorem s_45 : checkTerras10BitTree 25 11 65536 1073790207 531441 8707521698 = true := rfl
private theorem s_46 : checkTerras10BitTree 25 10 131072 1073773823 4782969 39183249770 = true := rfl
private theorem s_47 : checkTerras10BitTree 25 10 131072 1073839359 1594323 13061880418 = true := rfl
private theorem s_48 : checkTerras10BitTree 25 11 65536 1073806591 531441 8707654558 = true := rfl
private theorem s_49 : checkTerras10BitTree 25 12 32768 1073742591 59049 1934919016 = true := rfl
private theorem s_50 : checkTerras10BitTree 25 11 65536 1073758975 177147 2902422811 = true := rfl
private theorem s_51 : checkTerras10BitTree 25 11 65536 1073791743 531441 8707534154 = true := rfl
private theorem s_52 : checkTerras10BitTree 25 11 65536 1073750783 531441 8707202003 = true := rfl
private theorem s_53 : checkTerras10BitTree 25 11 65536 1073783551 177147 2902489241 = true := rfl
private theorem s_54 : checkTerras10BitTree 25 11 65536 1073767167 531441 8707334863 = true := rfl
private theorem s_55 : checkTerras10BitTree 25 10 131072 1073799935 4782969 39184202627 = true := rfl
private theorem s_56 : checkTerras10BitTree 25 10 131072 1073865471 1594323 13062198037 = true := rfl
private theorem s_57 : checkTerras10BitTree 25 10 131072 1073746687 4782969 39182259545 = true := rfl
private theorem s_58 : checkTerras10BitTree 25 10 131072 1073812223 1594323 13061550343 = true := rfl
private theorem s_59 : checkTerras10BitTree 25 11 65536 1073779455 531441 8707434508 = true := rfl
private theorem s_60 : checkTerras10BitTree 25 11 65536 1073763071 531441 8707301648 = true := rfl
private theorem s_61 : checkTerras10BitTree 25 11 65536 1073795839 177147 2902522456 = true := rfl
private theorem s_62 : checkTerras10BitTree 25 10 131072 1073754879 4782969 39182558480 = true := rfl
private theorem s_63 : checkTerras10BitTree 25 10 131072 1073820415 1594323 13061649988 = true := rfl
private theorem s_64 : checkTerras10BitTree 25 11 65536 1073787647 531441 8707500938 = true := rfl
private theorem s_65 : checkTerras10BitTree 25 9 262144 1073771263 14348907 58774734526 = true := rfl
private theorem s_66 : checkTerras10BitTree 25 9 262144 1073902335 43046721 176345726939 = true := rfl
private theorem s_67 : checkTerras10BitTree 25 10 131072 1073836799 4782969 39185547835 = true := rfl
private theorem s_68 : checkTerras10BitTree 25 10 131072 1073804031 4782969 39184352093 = true := rfl
private theorem s_69 : checkTerras10BitTree 25 10 131072 1073869567 1594323 13062247859 = true := rfl
private theorem s_70 : checkTerras10BitTree 25 13 16384 1073744639 19683 1289948471 = true := rfl
private theorem s_71 : checkTerras10BitTree 25 12 32768 1073752831 59049 1934937469 = true := rfl
private theorem s_72 : checkTerras10BitTree 25 11 65536 1073769215 531441 8707351472 = true := rfl
private theorem s_73 : checkTerras10BitTree 25 11 65536 1073801983 177147 2902539064 = true := rfl
private theorem s_74 : checkTerras10BitTree 25 10 131072 1073748735 4782969 39182334281 = true := rfl
private theorem s_75 : checkTerras10BitTree 25 10 131072 1073814271 1594323 13061575255 = true := rfl
private theorem s_76 : checkTerras10BitTree 25 11 65536 1073781503 531441 8707451116 = true := rfl
private theorem s_77 : checkTerras10BitTree 25 11 65536 1073765119 531441 8707318256 = true := rfl
private theorem s_78 : checkTerras10BitTree 25 11 65536 1073797887 177147 2902527992 = true := rfl
private theorem s_79 : checkTerras10BitTree 25 12 32768 1073756927 59049 1934944850 = true := rfl
private theorem s_80 : checkTerras10BitTree 25 11 65536 1073773311 177147 2902461562 = true := rfl
private theorem s_81 : checkTerras10BitTree 25 11 65536 1073806079 531441 8707650407 = true := rfl
private theorem s_82 : checkTerras10BitTree 25 11 65536 1073743615 177147 2902381292 = true := rfl
private theorem s_83 : checkTerras10BitTree 25 11 65536 1073776383 531441 8707409597 = true := rfl
private theorem s_84 : checkTerras10BitTree 25 10 131072 1073759999 1594323 13060915105 = true := rfl
private theorem s_85 : checkTerras10BitTree 25 10 131072 1073825535 4782969 39185136800 = true := rfl
private theorem s_86 : checkTerras10BitTree 25 11 65536 1073792767 531441 8707542457 = true := rfl
private theorem s_87 : checkTerras10BitTree 25 11 65536 1073751807 531441 8707210307 = true := rfl
private theorem s_88 : checkTerras10BitTree 25 11 65536 1073784575 177147 2902492009 = true := rfl
private theorem s_89 : checkTerras10BitTree 25 12 32768 1073768191 59049 1934965148 = true := rfl
private theorem s_90 : checkTerras10BitTree 25 11 65536 1073747711 531441 8707177091 = true := rfl
private theorem s_91 : checkTerras10BitTree 25 10 131072 1073780479 4782969 39183492653 = true := rfl
private theorem s_92 : checkTerras10BitTree 25 10 131072 1073846015 1594323 13061961379 = true := rfl
private theorem s_93 : checkTerras10BitTree 25 10 131072 1073764095 1594323 13060964927 = true := rfl
private theorem s_94 : checkTerras10BitTree 25 10 131072 1073829631 4782969 39185286266 = true := rfl
private theorem s_95 : checkTerras10BitTree 25 9 262144 1073796863 43046721 176328407357 = true := rfl
private theorem s_96 : checkTerras10BitTree 25 9 262144 1073927935 14348907 58783310239 = true := rfl
private theorem s_97 : checkTerras10BitTree 25 10 131072 1073862399 4782969 39186482008 = true := rfl
private theorem s_98 : checkTerras10BitTree 25 11 65536 1073755903 177147 2902414507 = true := rfl
private theorem s_99 : checkTerras10BitTree 25 11 65536 1073788671 531441 8707509242 = true := rfl
private theorem s_100 : checkTerras10BitTree 25 10 131072 1073772287 4782969 39183193718 = true := rfl
private theorem s_101 : checkTerras10BitTree 25 10 131072 1073837823 1594323 13061861734 = true := rfl
private theorem s_102 : checkTerras10BitTree 25 11 65536 1073805055 531441 8707642102 = true := rfl
private theorem s_103 : checkTerras10BitTree 25 10 131072 1073745663 4782969 39182222177 = true := rfl
private theorem s_104 : checkTerras10BitTree 25 10 131072 1073811199 1594323 13061537887 = true := rfl
private theorem s_105 : checkTerras10BitTree 25 11 65536 1073778431 531441 8707426204 = true := rfl
private theorem s_106 : checkTerras10BitTree 25 11 65536 1073762047 531441 8707293344 = true := rfl
private theorem s_107 : checkTerras10BitTree 25 11 65536 1073794815 177147 2902519688 = true := rfl
private theorem s_108 : checkTerras10BitTree 25 10 131072 1073753855 4782969 39182521112 = true := rfl
private theorem s_109 : checkTerras10BitTree 25 10 131072 1073819391 1594323 13061637532 = true := rfl
private theorem s_110 : checkTerras10BitTree 25 11 65536 1073786623 531441 8707492634 = true := rfl
private theorem s_111 : checkTerras10BitTree 25 9 262144 1073770239 14348907 58774678474 = true := rfl
private theorem s_112 : checkTerras10BitTree 25 9 262144 1073901311 43046721 176345558783 = true := rfl
private theorem s_113 : checkTerras10BitTree 25 10 131072 1073835775 4782969 39185510467 = true := rfl
private theorem s_114 : checkTerras10BitTree 25 10 131072 1073803007 4782969 39184314725 = true := rfl
private theorem s_115 : checkTerras10BitTree 25 10 131072 1073868543 1594323 13062235403 = true := rfl
private theorem s_116 : checkTerras10BitTree 25 10 131072 1073749759 4782969 39182371643 = true := rfl
private theorem s_117 : checkTerras10BitTree 25 9 262144 1073815295 43046721 176331434075 = true := rfl
private theorem s_118 : checkTerras10BitTree 25 9 262144 1073946367 14348907 58784319145 = true := rfl
private theorem s_119 : checkTerras10BitTree 25 9 262144 1073782527 14348907 58775351078 = true := rfl
private theorem s_120 : checkTerras10BitTree 25 9 262144 1073913599 43046721 176347576595 = true := rfl
private theorem s_121 : checkTerras10BitTree 25 9 262144 1073848063 129140163 529010444744 = true := rfl
private theorem s_122 : checkTerras10BitTree 25 9 262144 1073979135 43046721 176358338275 = true := rfl
private theorem s_123 : checkTerras10BitTree 25 10 131072 1073766143 1594323 13060989838 = true := rfl
private theorem s_124 : checkTerras10BitTree 25 10 131072 1073831679 4782969 39185360999 = true := rfl
private theorem s_125 : checkTerras10BitTree 25 9 262144 1073798911 14348907 58776247885 = true := rfl
private theorem s_126 : checkTerras10BitTree 25 9 262144 1073929983 43046721 176350267016 = true := rfl
private theorem s_127 : checkTerras10BitTree 25 10 131072 1073864447 4782969 39186556741 = true := rfl
private theorem s_128 : checkTerras10BitTree 25 10 131072 1073757951 1594323 13060890193 = true := rfl
private theorem s_129 : checkTerras10BitTree 25 10 131072 1073823487 4782969 39185062064 = true := rfl
private theorem s_130 : checkTerras10BitTree 25 11 65536 1073790719 531441 8707525849 = true := rfl
private theorem s_131 : checkTerras10BitTree 25 10 131072 1073774335 4782969 39183268450 = true := rfl
private theorem s_132 : checkTerras10BitTree 25 9 262144 1073839871 14348907 58778489902 = true := rfl
private theorem s_133 : checkTerras10BitTree 25 9 262144 1073970943 43046721 176356993067 = true := rfl
private theorem s_134 : checkTerras10BitTree 25 10 131072 1073807103 1594323 13061488064 = true := rfl
private theorem s_135 : checkTerras10BitTree 25 10 131072 1073872639 4782969 39186855677 = true := rfl
private theorem s_136 : checkTerras10BitTree 25 11 65536 1073742075 531441 8707131395 = true := rfl
private theorem s_137 : checkTerras10BitTree 25 11 65536 1073774843 177147 2902465705 = true := rfl
private theorem s_138 : checkTerras10BitTree 25 12 32768 1073758459 59049 1934947612 = true := rfl
private theorem s_139 : checkTerras10BitTree 25 10 131072 1073750267 1594323 13060796737 = true := rfl
private theorem s_140 : checkTerras10BitTree 25 10 131072 1073815803 4782969 39184781696 = true := rfl
private theorem s_141 : checkTerras10BitTree 25 11 65536 1073783035 531441 8707463545 = true := rfl
private theorem s_142 : checkTerras10BitTree 25 11 65536 1073766651 531441 8707330685 = true := rfl
private theorem s_143 : checkTerras10BitTree 25 11 65536 1073799419 177147 2902532135 = true := rfl
private theorem s_144 : checkTerras10BitTree 25 11 65536 1073746171 177147 2902388203 = true := rfl
private theorem s_145 : checkTerras10BitTree 25 11 65536 1073778939 531441 8707430330 = true := rfl
private theorem s_146 : checkTerras10BitTree 25 10 131072 1073762555 4782969 39182838614 = true := rfl
private theorem s_147 : checkTerras10BitTree 25 10 131072 1073828091 1594323 13061743366 = true := rfl
private theorem s_148 : checkTerras10BitTree 25 11 65536 1073795323 531441 8707563190 = true := rfl
private theorem s_149 : checkTerras10BitTree 25 10 131072 1073754363 1594323 13060846559 = true := rfl
private theorem s_150 : checkTerras10BitTree 25 10 131072 1073819899 4782969 39184931162 = true := rfl
private theorem s_151 : checkTerras10BitTree 25 9 262144 1073787131 43046721 176326809389 = true := rfl
private theorem s_152 : checkTerras10BitTree 25 9 262144 1073918203 14348907 58782777583 = true := rfl
private theorem s_153 : checkTerras10BitTree 25 10 131072 1073852667 4782969 39186126904 = true := rfl
private theorem s_154 : checkTerras10BitTree 25 10 131072 1073770747 4782969 39183137549 = true := rfl
private theorem s_155 : checkTerras10BitTree 25 10 131072 1073836283 1594323 13061843011 = true := rfl
private theorem s_156 : checkTerras10BitTree 25 11 65536 1073803515 531441 8707629620 = true := rfl
private theorem s_157 : checkTerras10BitTree 25 13 16384 1073744123 19683 1289947852 = true := rfl
private theorem s_158 : checkTerras10BitTree 25 11 65536 1073752315 177147 2902404811 = true := rfl
private theorem s_159 : checkTerras10BitTree 25 11 65536 1073785083 531441 8707480154 = true := rfl
private theorem s_160 : checkTerras10BitTree 25 12 32768 1073768699 59049 1934966065 = true := rfl
private theorem s_161 : checkTerras10BitTree 25 11 65536 1073748219 177147 2902393739 = true := rfl
private theorem s_162 : checkTerras10BitTree 25 11 65536 1073780987 531441 8707446938 = true := rfl
private theorem s_163 : checkTerras10BitTree 25 10 131072 1073764603 4782969 39182913350 = true := rfl
private theorem s_164 : checkTerras10BitTree 25 10 131072 1073830139 1594323 13061768278 = true := rfl
private theorem s_165 : checkTerras10BitTree 25 11 65536 1073797371 531441 8707579798 = true := rfl
private theorem s_166 : checkTerras10BitTree 25 11 65536 1073756411 531441 8707247648 = true := rfl
private theorem s_167 : checkTerras10BitTree 25 11 65536 1073789179 177147 2902504456 = true := rfl
private theorem s_168 : checkTerras10BitTree 25 12 32768 1073772795 59049 1934973446 = true := rfl
private theorem s_169 : checkTerras10BitTree 25 13 16384 1073743099 19683 1289946622 = true := rfl
private theorem s_170 : checkTerras10BitTree 25 11 65536 1073751291 531441 8707206131 = true := rfl
private theorem s_171 : checkTerras10BitTree 25 11 65536 1073784059 177147 2902490617 = true := rfl
private theorem s_172 : checkTerras10BitTree 25 12 32768 1073767675 59049 1934964220 = true := rfl
private theorem s_173 : checkTerras10BitTree 25 11 65536 1073745147 531441 8707156307 = true := rfl
private theorem s_174 : checkTerras10BitTree 25 11 65536 1073777915 177147 2902474009 = true := rfl
private theorem s_175 : checkTerras10BitTree 25 12 32768 1073761531 59049 1934953148 = true := rfl
private theorem s_176 : checkTerras10BitTree 25 10 131072 1073753339 1594323 13060834105 = true := rfl
private theorem s_177 : checkTerras10BitTree 25 10 131072 1073818875 4782969 39184893800 = true := rfl
private theorem s_178 : checkTerras10BitTree 25 11 65536 1073786107 531441 8707488457 = true := rfl
private theorem s_179 : checkTerras10BitTree 25 11 65536 1073769723 531441 8707355597 = true := rfl
private theorem s_180 : checkTerras10BitTree 25 11 65536 1073802491 177147 2902540439 = true := rfl
private theorem s_181 : checkTerras10BitTree 25 13 16384 1073749243 19683 1289954003 = true := rfl
private theorem s_182 : checkTerras10BitTree 25 12 32768 1073757435 59049 1934945767 = true := rfl
private theorem s_183 : checkTerras10BitTree 25 11 65536 1073773819 531441 8707388813 = true := rfl
private theorem s_184 : checkTerras10BitTree 25 11 65536 1073806587 177147 2902551511 = true := rfl
private theorem s_185 : checkTerras10BitTree 25 13 16384 1073742587 19683 1289946007 = true := rfl
private theorem s_186 : checkTerras10BitTree 25 12 32768 1073750779 59049 1934933773 = true := rfl
private theorem s_187 : checkTerras10BitTree 25 11 65536 1073767163 531441 8707334840 = true := rfl
private theorem s_188 : checkTerras10BitTree 25 11 65536 1073799931 177147 2902533520 = true := rfl
private theorem s_189 : checkTerras10BitTree 25 12 32768 1073744635 59049 1934922701 = true := rfl
private theorem s_190 : checkTerras10BitTree 25 11 65536 1073761019 531441 8707285016 = true := rfl
private theorem s_191 : checkTerras10BitTree 25 11 65536 1073793787 177147 2902516912 = true := rfl
private theorem s_192 : checkTerras10BitTree 25 11 65536 1073752827 177147 2902406195 = true := rfl
private theorem s_193 : checkTerras10BitTree 25 11 65536 1073785595 531441 8707484306 = true := rfl
private theorem s_194 : checkTerras10BitTree 25 10 131072 1073769211 4782969 39183081506 = true := rfl
private theorem s_195 : checkTerras10BitTree 25 10 131072 1073834747 1594323 13061824330 = true := rfl
private theorem s_196 : checkTerras10BitTree 25 11 65536 1073801979 531441 8707617166 = true := rfl
private theorem s_197 : checkTerras10BitTree 25 13 16384 1073748731 19683 1289953388 = true := rfl
private theorem s_198 : checkTerras10BitTree 25 11 65536 1073756923 177147 2902417267 = true := rfl
private theorem s_199 : checkTerras10BitTree 25 11 65536 1073789691 531441 8707517522 = true := rfl
private theorem s_200 : checkTerras10BitTree 25 12 32768 1073773307 59049 1934974369 = true := rfl
private theorem s_201 : checkTerras10BitTree 25 12 32768 1073749755 59049 1934931928 = true := rfl
private theorem s_202 : checkTerras10BitTree 25 11 65536 1073766139 177147 2902442179 = true := rfl
private theorem s_203 : checkTerras10BitTree 25 11 65536 1073798907 531441 8707592258 = true := rfl
private theorem s_204 : checkTerras10BitTree 25 13 16384 1073757947 19683 1289964460 = true := rfl
private theorem s_205 : checkTerras10BitTree 25 13 16384 1073748987 19683 1289953696 = true := rfl
private theorem s_206 : checkTerras10BitTree 25 11 65536 1073757179 177147 2902417960 = true := rfl
private theorem s_207 : checkTerras10BitTree 25 11 65536 1073789947 531441 8707519601 = true := rfl
private theorem s_208 : checkTerras10BitTree 25 12 32768 1073773563 59049 1934974831 = true := rfl
private theorem s_209 : checkTerras10BitTree 25 11 65536 1073743867 177147 2902381976 = true := rfl
private theorem s_210 : checkTerras10BitTree 25 11 65536 1073776635 531441 8707411649 = true := rfl
private theorem s_211 : checkTerras10BitTree 25 10 131072 1073760251 1594323 13060918183 = true := rfl
private theorem s_212 : checkTerras10BitTree 25 10 131072 1073825787 4782969 39185146034 = true := rfl
private theorem s_213 : checkTerras10BitTree 25 11 65536 1073793019 531441 8707544509 = true := rfl
private theorem s_214 : checkTerras10BitTree 25 11 65536 1073752059 531441 8707212359 = true := rfl
private theorem s_215 : checkTerras10BitTree 25 11 65536 1073784827 177147 2902492693 = true := rfl
private theorem s_216 : checkTerras10BitTree 25 12 32768 1073768443 59049 1934965604 = true := rfl
private theorem s_217 : checkTerras10BitTree 25 11 65536 1073747963 177147 2902393048 = true := rfl
private theorem s_218 : checkTerras10BitTree 25 11 65536 1073780731 531441 8707444865 = true := rfl
private theorem s_219 : checkTerras10BitTree 25 12 32768 1073764347 59049 1934958223 = true := rfl
private theorem s_220 : checkTerras10BitTree 25 13 16384 1073756155 19683 1289962307 = true := rfl
private theorem s_221 : checkTerras10BitTree 25 13 16384 1073750011 19683 1289954926 = true := rfl
private theorem s_222 : checkTerras10BitTree 25 11 65536 1073758203 531441 8707262183 = true := rfl
private theorem s_223 : checkTerras10BitTree 25 11 65536 1073790971 177147 2902509301 = true := rfl
private theorem s_224 : checkTerras10BitTree 25 12 32768 1073774587 59049 1934976676 = true := rfl

/-- Pure-kernel Terras-10 branch certificate (`rem = 18`, `1332758` `T10` steps). -/
theorem w30_br_4737 : checkTerras10BitTree 25 18 512 1073742079 6561 13759417552 = true :=
  (checkTerras10BitTree_step_even 25 17 512 1073742079 6561 13759417552 rfl (checkTerras10BitTree_step_even 25 16 1024 1073742079 6561 6879708776 rfl (checkTerras10BitTree_step_even 25 15 2048 1073742079 6561 3439854388 rfl (checkTerras10BitTree_step_even_prune 25 14 4096 1073742079 6561 1719927194 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 1073746175 19683 2579900633 rfl (checkTerras10BitTree_step_even 25 12 16384 1073746175 59049 3869850950 rfl s_0 (checkTerras10BitTree_step_odd 25 11 32768 1073762559 177147 5804864999 rfl s_1 s_2)) s_3)) (checkTerras10BitTree_step_even 25 14 4096 1073744127 19683 5159791424 rfl (checkTerras10BitTree_step_even 25 13 8192 1073744127 19683 2579895712 rfl s_4 (checkTerras10BitTree_step_odd 25 12 16384 1073752319 59049 3869873093 rfl (checkTerras10BitTree_step_even 25 11 32768 1073752319 177147 5804809640 rfl s_5 s_6) s_7)) (checkTerras10BitTree_step_odd 25 13 8192 1073748223 59049 7739716661 rfl (checkTerras10BitTree_step_even 25 12 16384 1073748223 177147 11609574992 rfl (checkTerras10BitTree_step_even 25 11 32768 1073748223 177147 5804787496 rfl s_8 s_9) (checkTerras10BitTree_step_odd 25 11 32768 1073764607 531441 17414628209 rfl (checkTerras10BitTree_step_even 25 10 65536 1073764607 1594323 26121942314 rfl s_10 s_11) s_12)) (checkTerras10BitTree_step_odd 25 12 16384 1073756415 59049 3869887855 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073756415 177147 5804831783 rfl s_13 s_14) s_15)))) (checkTerras10BitTree_step_even 25 15 2048 1073743103 19683 10319573006 rfl (checkTerras10BitTree_step_odd 25 14 4096 1073743103 19683 5159786503 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073743103 59049 7739679755 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073743103 177147 11609519633 rfl (checkTerras10BitTree_step_even 25 11 32768 1073743103 531441 17414279450 rfl s_16 (checkTerras10BitTree_step_odd 25 10 65536 1073775871 1594323 26122216337 rfl s_17 s_18)) (checkTerras10BitTree_step_even 25 11 32768 1073759487 177147 5804848390 rfl s_19 s_20)) (checkTerras10BitTree_step_even 25 12 16384 1073751295 59049 3869869402 rfl s_21 (checkTerras10BitTree_step_odd 25 11 32768 1073767679 177147 5804892677 rfl s_22 s_23))) (checkTerras10BitTree_step_odd 25 13 8192 1073747199 19683 2579903093 rfl (checkTerras10BitTree_step_even 25 12 16384 1073747199 59049 3869854640 rfl s_24 (checkTerras10BitTree_step_even 25 11 32768 1073763583 177147 5804870534 rfl s_25 s_26)) s_27)) (checkTerras10BitTree_step_even 25 14 4096 1073745151 59049 15479389034 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073745151 59049 7739694517 rfl (checkTerras10BitTree_step_even 25 12 16384 1073745151 177147 11609541776 rfl (checkTerras10BitTree_step_even 25 11 32768 1073745151 177147 5804770888 rfl s_28 s_29) (checkTerras10BitTree_step_odd 25 11 32768 1073761535 531441 17414578385 rfl (checkTerras10BitTree_step_even 25 10 65536 1073761535 1594323 26121867578 rfl s_30 s_31) s_32)) (checkTerras10BitTree_step_odd 25 12 16384 1073753343 59049 3869876783 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073753343 177147 5804815175 rfl s_33 s_34) s_35)) (checkTerras10BitTree_step_odd 25 13 8192 1073749247 177147 23219172125 rfl (checkTerras10BitTree_step_even 25 12 16384 1073749247 531441 34828758188 rfl (checkTerras10BitTree_step_even 25 11 32768 1073749247 531441 17414379094 rfl s_36 (checkTerras10BitTree_step_odd 25 10 65536 1073782015 1594323 26122365803 rfl s_37 s_38)) (checkTerras10BitTree_step_even 25 11 32768 1073765631 1594323 52243934444 rfl (checkTerras10BitTree_step_even 25 10 65536 1073765631 1594323 26121967222 rfl s_39 s_40) (checkTerras10BitTree_step_odd 25 10 65536 1073798399 4782969 78368293151 rfl (checkTerras10BitTree_step_odd 25 9 131072 1073798399 14348907 117552439727 rfl s_41 s_42) s_43))) (checkTerras10BitTree_step_even 25 12 16384 1073757439 177147 11609674636 rfl (checkTerras10BitTree_step_even 25 11 32768 1073757439 177147 5804837318 rfl s_44 s_45) (checkTerras10BitTree_step_odd 25 11 32768 1073773823 531441 17414777675 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073773823 1594323 26122166513 rfl s_46 s_47) s_48)))))) (checkTerras10BitTree_step_even 25 16 1024 1073742591 19683 20639136170 rfl (checkTerras10BitTree_step_odd 25 15 2048 1073742591 19683 10319568085 rfl (checkTerras10BitTree_step_even 25 14 4096 1073742591 59049 15479352128 rfl (checkTerras10BitTree_step_even 25 13 8192 1073742591 59049 7739676064 rfl (checkTerras10BitTree_step_even 25 12 16384 1073742591 59049 3869838032 rfl s_49 (checkTerras10BitTree_step_even 25 11 32768 1073758975 177147 5804845622 rfl s_50 s_51)) (checkTerras10BitTree_step_even 25 12 16384 1073750783 177147 11609602670 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073750783 177147 5804801335 rfl s_52 s_53) (checkTerras10BitTree_step_even 25 11 32768 1073767167 531441 17414669726 rfl s_54 (checkTerras10BitTree_step_odd 25 10 65536 1073799935 1594323 26122801751 rfl s_55 s_56)))) (checkTerras10BitTree_step_even 25 13 8192 1073746687 177147 23219116766 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073746687 177147 11609558383 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073746687 531441 17414337575 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073746687 1594323 26121506363 rfl s_57 s_58) s_59) (checkTerras10BitTree_step_odd 25 11 32768 1073763071 177147 5804867765 rfl s_60 s_61)) (checkTerras10BitTree_step_even 25 12 16384 1073754879 531441 34828940870 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073754879 531441 17414470435 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073754879 1594323 26121705653 rfl s_62 s_63) s_64) (checkTerras10BitTree_step_odd 25 11 32768 1073771263 1594323 52244208467 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073771263 4782969 78366312701 rfl (checkTerras10BitTree_step_even 25 9 131072 1073771263 14348907 117549469052 rfl s_65 s_66) s_67) (checkTerras10BitTree_step_odd 25 10 65536 1073804031 1594323 26122901395 rfl s_68 s_69))))) (checkTerras10BitTree_step_even 25 14 4096 1073744639 19683 5159793884 rfl (checkTerras10BitTree_step_even 25 13 8192 1073744639 19683 2579896942 rfl s_70 (checkTerras10BitTree_step_even 25 12 16384 1073752831 59049 3869874938 rfl s_71 (checkTerras10BitTree_step_odd 25 11 32768 1073769215 177147 5804900981 rfl s_72 s_73))) (checkTerras10BitTree_step_odd 25 13 8192 1073748735 59049 7739720351 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073748735 177147 11609580527 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073748735 531441 17414370791 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073748735 1594323 26121556187 rfl s_74 s_75) s_76) (checkTerras10BitTree_step_odd 25 11 32768 1073765119 177147 5804878837 rfl s_77 s_78)) (checkTerras10BitTree_step_even 25 12 16384 1073756927 59049 3869889700 rfl s_79 (checkTerras10BitTree_step_even 25 11 32768 1073773311 177147 5804923124 rfl s_80 s_81))))) (checkTerras10BitTree_step_even 25 15 2048 1073743615 59049 30958733780 rfl (checkTerras10BitTree_step_even 25 14 4096 1073743615 59049 15479366890 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073743615 59049 7739683445 rfl (checkTerras10BitTree_step_even 25 12 16384 1073743615 177147 11609525168 rfl (checkTerras10BitTree_step_even 25 11 32768 1073743615 177147 5804762584 rfl s_82 s_83) (checkTerras10BitTree_step_odd 25 11 32768 1073759999 531441 17414553473 rfl (checkTerras10BitTree_step_even 25 10 65536 1073759999 1594323 26121830210 rfl s_84 s_85) s_86)) (checkTerras10BitTree_step_odd 25 12 16384 1073751807 59049 3869871247 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073751807 177147 5804806871 rfl s_87 s_88) s_89)) (checkTerras10BitTree_step_odd 25 13 8192 1073747711 177147 23219138909 rfl (checkTerras10BitTree_step_even 25 12 16384 1073747711 531441 34828708364 rfl (checkTerras10BitTree_step_even 25 11 32768 1073747711 531441 17414354182 rfl s_90 (checkTerras10BitTree_step_odd 25 10 65536 1073780479 1594323 26122328435 rfl s_91 s_92)) (checkTerras10BitTree_step_even 25 11 32768 1073764095 1594323 52243859708 rfl (checkTerras10BitTree_step_even 25 10 65536 1073764095 1594323 26121929854 rfl s_93 s_94) (checkTerras10BitTree_step_odd 25 10 65536 1073796863 4782969 78368181047 rfl (checkTerras10BitTree_step_odd 25 9 131072 1073796863 14348907 117552271571 rfl s_95 s_96) s_97))) (checkTerras10BitTree_step_even 25 12 16384 1073755903 177147 11609658028 rfl (checkTerras10BitTree_step_even 25 11 32768 1073755903 177147 5804829014 rfl s_98 s_99) (checkTerras10BitTree_step_odd 25 11 32768 1073772287 531441 17414752763 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073772287 1594323 26122129145 rfl s_100 s_101) s_102)))) (checkTerras10BitTree_step_even 25 14 4096 1073745663 177147 46438189244 rfl (checkTerras10BitTree_step_even 25 13 8192 1073745663 177147 23219094622 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073745663 177147 11609547311 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073745663 531441 17414320967 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073745663 1594323 26121481451 rfl s_103 s_104) s_105) (checkTerras10BitTree_step_odd 25 11 32768 1073762047 177147 5804862229 rfl s_106 s_107)) (checkTerras10BitTree_step_even 25 12 16384 1073753855 531441 34828907654 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073753855 531441 17414453827 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073753855 1594323 26121680741 rfl s_108 s_109) s_110) (checkTerras10BitTree_step_odd 25 11 32768 1073770239 1594323 52244158643 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073770239 4782969 78366237965 rfl (checkTerras10BitTree_step_even 25 9 131072 1073770239 14348907 117549356948 rfl s_111 s_112) s_113) (checkTerras10BitTree_step_odd 25 10 65536 1073803007 1594323 26122876483 rfl s_114 s_115)))) (checkTerras10BitTree_step_odd 25 13 8192 1073749759 531441 69657549587 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073749759 1594323 104486324381 rfl (checkTerras10BitTree_step_even 25 11 32768 1073749759 4782969 156729486572 rfl (checkTerras10BitTree_step_even 25 10 65536 1073749759 4782969 78364743286 rfl s_116 (checkTerras10BitTree_step_odd 25 9 131072 1073815295 14348907 117554289383 rfl s_117 s_118)) (checkTerras10BitTree_step_even 25 10 65536 1073782527 14348907 235101404312 rfl (checkTerras10BitTree_step_even 25 9 131072 1073782527 14348907 117550702156 rfl s_119 s_120) (checkTerras10BitTree_step_odd 25 9 131072 1073848063 43046721 352673629829 rfl s_121 s_122))) (checkTerras10BitTree_step_even 25 11 32768 1073766143 1594323 52243959352 rfl (checkTerras10BitTree_step_even 25 10 65536 1073766143 1594323 26121979676 rfl s_123 s_124) (checkTerras10BitTree_step_odd 25 10 65536 1073798911 4782969 78368330513 rfl (checkTerras10BitTree_step_even 25 9 131072 1073798911 14348907 117552495770 rfl s_125 s_126) s_127))) (checkTerras10BitTree_step_even 25 12 16384 1073757951 531441 34829040514 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073757951 531441 17414520257 rfl (checkTerras10BitTree_step_even 25 10 65536 1073757951 1594323 26121780386 rfl s_128 s_129) s_130) (checkTerras10BitTree_step_odd 25 11 32768 1073774335 1594323 52244357933 rfl (checkTerras10BitTree_step_even 25 10 65536 1073774335 4782969 78366536900 rfl s_131 (checkTerras10BitTree_step_even 25 9 131072 1073839871 14348907 117556979804 rfl s_132 s_133)) (checkTerras10BitTree_step_even 25 10 65536 1073807103 1594323 26122976128 rfl s_134 s_135))))))))

/-- Pure-kernel Terras-10 branch certificate (`rem = 21`, `771437` `T10` steps). -/
theorem w30_br_792 : checkTerras10BitTree 25 21 64 1073741883 81 1358954572 = true :=
  (checkTerras10BitTree_step_even_prune 25 20 64 1073741883 81 1358954572 rfl rfl rfl (checkTerras10BitTree_step_even_prune 25 19 128 1073741947 243 2038431980 rfl rfl rfl (checkTerras10BitTree_step_odd 25 18 256 1073742075 729 3057648335 rfl (checkTerras10BitTree_step_odd 25 17 512 1073742075 2187 4586472503 rfl (checkTerras10BitTree_step_odd 25 16 1024 1073742075 6561 6879708755 rfl (checkTerras10BitTree_step_odd 25 15 2048 1073742075 19683 10319563133 rfl (checkTerras10BitTree_step_even 25 14 4096 1073742075 59049 15479344700 rfl (checkTerras10BitTree_step_even 25 13 8192 1073742075 59049 7739672350 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073742075 59049 3869836175 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073742075 177147 5804754263 rfl s_136 s_137) s_138) (checkTerras10BitTree_step_odd 25 12 16384 1073750267 177147 11609597099 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073750267 531441 17414395649 rfl (checkTerras10BitTree_step_even 25 10 65536 1073750267 1594323 26121593474 rfl s_139 s_140) s_141) (checkTerras10BitTree_step_odd 25 11 32768 1073766651 177147 5804887123 rfl s_142 s_143))) (checkTerras10BitTree_step_even 25 13 8192 1073746171 177147 23219105624 rfl (checkTerras10BitTree_step_even 25 12 16384 1073746171 177147 11609552812 rfl (checkTerras10BitTree_step_even 25 11 32768 1073746171 177147 5804776406 rfl s_144 s_145) (checkTerras10BitTree_step_odd 25 11 32768 1073762555 531441 17414594939 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073762555 1594323 26121892409 rfl s_146 s_147) s_148)) (checkTerras10BitTree_step_odd 25 12 16384 1073754363 531441 34828924157 rfl (checkTerras10BitTree_step_even 25 11 32768 1073754363 1594323 52243386236 rfl (checkTerras10BitTree_step_even 25 10 65536 1073754363 1594323 26121693118 rfl s_149 s_150) (checkTerras10BitTree_step_odd 25 10 65536 1073787131 4782969 78367470839 rfl (checkTerras10BitTree_step_odd 25 9 131072 1073787131 14348907 117551206259 rfl s_151 s_152) s_153)) (checkTerras10BitTree_step_odd 25 11 32768 1073770747 531441 17414727799 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073770747 1594323 26122091699 rfl s_154 s_155) s_156)))) (checkTerras10BitTree_step_even 25 14 4096 1073744123 19683 5159791408 rfl (checkTerras10BitTree_step_even 25 13 8192 1073744123 19683 2579895704 rfl s_157 (checkTerras10BitTree_step_odd 25 12 16384 1073752315 59049 3869873081 rfl (checkTerras10BitTree_step_even 25 11 32768 1073752315 177147 5804809622 rfl s_158 s_159) s_160)) (checkTerras10BitTree_step_odd 25 13 8192 1073748219 59049 7739716637 rfl (checkTerras10BitTree_step_even 25 12 16384 1073748219 177147 11609574956 rfl (checkTerras10BitTree_step_even 25 11 32768 1073748219 177147 5804787478 rfl s_161 s_162) (checkTerras10BitTree_step_odd 25 11 32768 1073764603 531441 17414628155 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073764603 1594323 26121942233 rfl s_163 s_164) s_165)) (checkTerras10BitTree_step_odd 25 12 16384 1073756411 59049 3869887843 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073756411 177147 5804831765 rfl s_166 s_167) s_168)))) (checkTerras10BitTree_step_even 25 15 2048 1073743099 6561 3439857658 rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 1073743099 6561 1719928829 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 1073743099 19683 2579893244 rfl s_169 (checkTerras10BitTree_step_odd 25 12 16384 1073751291 59049 3869869391 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073751291 177147 5804804087 rfl s_170 s_171) s_172))) (checkTerras10BitTree_step_odd 25 14 4096 1073745147 19683 5159796329 rfl (checkTerras10BitTree_step_even 25 13 8192 1073745147 59049 7739694494 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073745147 59049 3869847247 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073745147 177147 5804770871 rfl s_173 s_174) s_175) (checkTerras10BitTree_step_odd 25 12 16384 1073753339 177147 11609630315 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073753339 531441 17414445473 rfl (checkTerras10BitTree_step_even 25 10 65536 1073753339 1594323 26121668210 rfl s_176 s_177) s_178) (checkTerras10BitTree_step_odd 25 11 32768 1073769723 177147 5804903731 rfl s_179 s_180))) (checkTerras10BitTree_step_even 25 13 8192 1073749243 19683 2579908006 rfl s_181 (checkTerras10BitTree_step_even 25 12 16384 1073757435 59049 3869891534 rfl s_182 (checkTerras10BitTree_step_odd 25 11 32768 1073773819 177147 5804925875 rfl s_183 s_184)))))) (checkTerras10BitTree_step_odd 25 16 1024 1073742587 2187 2293237345 rfl (checkTerras10BitTree_step_even 25 15 2048 1073742587 6561 3439856018 rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 1073742587 6561 1719928009 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 1073742587 19683 2579892014 rfl s_185 (checkTerras10BitTree_step_even 25 12 16384 1073750779 59049 3869867546 rfl s_186 (checkTerras10BitTree_step_odd 25 11 32768 1073767163 177147 5804889893 rfl s_187 s_188)))) (checkTerras10BitTree_step_odd 25 14 4096 1073744635 19683 5159793869 rfl (checkTerras10BitTree_step_even 25 13 8192 1073744635 59049 7739690804 rfl (checkTerras10BitTree_step_even 25 12 16384 1073744635 59049 3869845402 rfl s_189 (checkTerras10BitTree_step_odd 25 11 32768 1073761019 177147 5804856677 rfl s_190 s_191)) (checkTerras10BitTree_step_even 25 12 16384 1073752827 177147 11609624780 rfl (checkTerras10BitTree_step_even 25 11 32768 1073752827 177147 5804812390 rfl s_192 s_193) (checkTerras10BitTree_step_odd 25 11 32768 1073769211 531441 17414702891 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073769211 1594323 26122054337 rfl s_194 s_195) s_196))) (checkTerras10BitTree_step_even 25 13 8192 1073748731 19683 2579906776 rfl s_197 (checkTerras10BitTree_step_odd 25 12 16384 1073756923 59049 3869889689 rfl (checkTerras10BitTree_step_even 25 11 32768 1073756923 177147 5804834534 rfl s_198 s_199) s_200)))) (checkTerras10BitTree_step_even_prune 25 15 2048 1073743611 2187 1146619766 rfl rfl rfl (checkTerras10BitTree_step_even_prune 25 14 4096 1073745659 6561 1719932930 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 1073749755 19683 2579909237 rfl (checkTerras10BitTree_step_even 25 12 16384 1073749755 59049 3869863856 rfl s_201 (checkTerras10BitTree_step_even 25 11 32768 1073766139 177147 5804884358 rfl s_202 s_203)) s_204))))) (checkTerras10BitTree_step_even_prune 25 17 512 1073742331 729 1528824532 rfl rfl rfl (checkTerras10BitTree_step_even 25 16 1024 1073742843 2187 2293237892 rfl (checkTerras10BitTree_step_even_prune 25 15 2048 1073742843 2187 1146618946 rfl rfl rfl (checkTerras10BitTree_step_even_prune 25 14 4096 1073744891 6561 1719931700 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 1073748987 19683 2579907392 rfl s_205 (checkTerras10BitTree_step_odd 25 12 16384 1073757179 59049 3869890613 rfl (checkTerras10BitTree_step_even 25 11 32768 1073757179 177147 5804835920 rfl s_206 s_207) s_208)))) (checkTerras10BitTree_step_odd 25 15 2048 1073743867 6561 3439860119 rfl (checkTerras10BitTree_step_odd 25 14 4096 1073743867 19683 5159790179 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073743867 59049 7739685269 rfl (checkTerras10BitTree_step_even 25 12 16384 1073743867 177147 11609527904 rfl (checkTerras10BitTree_step_even 25 11 32768 1073743867 177147 5804763952 rfl s_209 s_210) (checkTerras10BitTree_step_odd 25 11 32768 1073760251 531441 17414557577 rfl (checkTerras10BitTree_step_even 25 10 65536 1073760251 1594323 26121836366 rfl s_211 s_212) s_213)) (checkTerras10BitTree_step_odd 25 12 16384 1073752059 59049 3869872159 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073752059 177147 5804808239 rfl s_214 s_215) s_216)) (checkTerras10BitTree_step_odd 25 13 8192 1073747963 19683 2579904931 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073747963 59049 3869857397 rfl (checkTerras10BitTree_step_even 25 11 32768 1073747963 177147 5804786096 rfl s_217 s_218) s_219) s_220)) (checkTerras10BitTree_step_even_prune 25 14 4096 1073745915 6561 1719933340 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 1073750011 19683 2579909852 rfl s_221 (checkTerras10BitTree_step_odd 25 12 16384 1073758203 59049 3869894303 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073758203 177147 5804841455 rfl s_222 s_223) s_224)))))))))

end ValleyTwoPowThirtyOnePartTwoZeroPNT

end
