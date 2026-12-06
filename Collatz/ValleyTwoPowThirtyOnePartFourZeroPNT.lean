module

public import Collatz.BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

/-!
# Valley Floor Terras-10 Slice 4/12 (`base = 1073741824`, `W = 30`)

100% pure-kernel reduction slice (`2` branch theorem(s), `2103520` `T10` steps, `fuel = 25`).
-/

@[expose] public section

open BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

namespace ValleyTwoPowThirtyOnePartFourZeroPNT

private theorem s_0 : checkTerras10BitTree 25 11 65536 1073742107 531441 8707131652 = true := rfl
private theorem s_1 : checkTerras10BitTree 25 10 131072 1073774875 1594323 13061096059 = true := rfl
private theorem s_2 : checkTerras10BitTree 25 10 131072 1073840411 4782969 39185679662 = true := rfl
private theorem s_3 : checkTerras10BitTree 25 11 65536 1073758491 177147 2902421504 = true := rfl
private theorem s_4 : checkTerras10BitTree 25 11 65536 1073791259 531441 8707530233 = true := rfl
private theorem s_5 : checkTerras10BitTree 25 12 32768 1073750299 59049 1934932907 = true := rfl
private theorem s_6 : checkTerras10BitTree 25 11 65536 1073766683 531441 8707330943 = true := rfl
private theorem s_7 : checkTerras10BitTree 25 11 65536 1073799451 177147 2902532221 = true := rfl
private theorem s_8 : checkTerras10BitTree 25 12 32768 1073746203 59049 1934925526 = true := rfl
private theorem s_9 : checkTerras10BitTree 25 11 65536 1073762587 177147 2902432576 = true := rfl
private theorem s_10 : checkTerras10BitTree 25 11 65536 1073795355 531441 8707563449 = true := rfl
private theorem s_11 : checkTerras10BitTree 25 13 16384 1073754395 19683 1289960192 = true := rfl
private theorem s_12 : checkTerras10BitTree 25 13 16384 1073748251 19683 1289952811 = true := rfl
private theorem s_13 : checkTerras10BitTree 25 12 32768 1073756443 59049 1934943979 = true := rfl
private theorem s_14 : checkTerras10BitTree 25 11 65536 1073772827 531441 8707380767 = true := rfl
private theorem s_15 : checkTerras10BitTree 25 11 65536 1073805595 177147 2902548829 = true := rfl
private theorem s_16 : checkTerras10BitTree 25 10 131072 1073743131 4782969 39182129797 = true := rfl
private theorem s_17 : checkTerras10BitTree 25 9 262144 1073808667 43046721 176330345768 = true := rfl
private theorem s_18 : checkTerras10BitTree 25 9 262144 1073939739 14348907 58783956376 = true := rfl
private theorem s_19 : checkTerras10BitTree 25 10 131072 1073775899 1594323 13061108513 = true := rfl
private theorem s_20 : checkTerras10BitTree 25 10 131072 1073841435 4782969 39185717024 = true := rfl
private theorem s_21 : checkTerras10BitTree 25 11 65536 1073759515 531441 8707272815 = true := rfl
private theorem s_22 : checkTerras10BitTree 25 10 131072 1073792283 4782969 39183923411 = true := rfl
private theorem s_23 : checkTerras10BitTree 25 10 131072 1073857819 1594323 13062104965 = true := rfl
private theorem s_24 : checkTerras10BitTree 25 11 65536 1073751323 531441 8707206385 = true := rfl
private theorem s_25 : checkTerras10BitTree 25 10 131072 1073784091 4782969 39183624476 = true := rfl
private theorem s_26 : checkTerras10BitTree 25 10 131072 1073849627 1594323 13062005320 = true := rfl
private theorem s_27 : checkTerras10BitTree 25 11 65536 1073767707 177147 2902446415 = true := rfl
private theorem s_28 : checkTerras10BitTree 25 11 65536 1073800475 531441 8707604966 = true := rfl
private theorem s_29 : checkTerras10BitTree 25 12 32768 1073747227 59049 1934927371 = true := rfl
private theorem s_30 : checkTerras10BitTree 25 11 65536 1073763611 531441 8707306031 = true := rfl
private theorem s_31 : checkTerras10BitTree 25 11 65536 1073796379 177147 2902523917 = true := rfl
private theorem s_32 : checkTerras10BitTree 25 11 65536 1073755419 177147 2902413200 = true := rfl
private theorem s_33 : checkTerras10BitTree 25 11 65536 1073788187 531441 8707505321 = true := rfl
private theorem s_34 : checkTerras10BitTree 25 10 131072 1073771803 1594323 13061058691 = true := rfl
private theorem s_35 : checkTerras10BitTree 25 10 131072 1073837339 4782969 39185567558 = true := rfl
private theorem s_36 : checkTerras10BitTree 25 11 65536 1073804571 531441 8707638181 = true := rfl
private theorem s_37 : checkTerras10BitTree 25 11 65536 1073745179 177147 2902385521 = true := rfl
private theorem s_38 : checkTerras10BitTree 25 11 65536 1073777947 531441 8707422284 = true := rfl
private theorem s_39 : checkTerras10BitTree 25 12 32768 1073761563 59049 1934953205 = true := rfl
private theorem s_40 : checkTerras10BitTree 25 11 65536 1073753371 531441 8707222993 = true := rfl
private theorem s_41 : checkTerras10BitTree 25 10 131072 1073786139 4782969 39183699212 = true := rfl
private theorem s_42 : checkTerras10BitTree 25 10 131072 1073851675 1594323 13062030232 = true := rfl
private theorem s_43 : checkTerras10BitTree 25 11 65536 1073769755 177147 2902451951 = true := rfl
private theorem s_44 : checkTerras10BitTree 25 11 65536 1073802523 531441 8707621574 = true := rfl
private theorem s_45 : checkTerras10BitTree 25 13 16384 1073749275 19683 1289954041 = true := rfl
private theorem s_46 : checkTerras10BitTree 25 12 32768 1073757467 59049 1934945824 = true := rfl
private theorem s_47 : checkTerras10BitTree 25 11 65536 1073773851 177147 2902463023 = true := rfl
private theorem s_48 : checkTerras10BitTree 25 11 65536 1073806619 531441 8707654790 = true := rfl
private theorem s_49 : checkTerras10BitTree 25 11 65536 1073742619 177147 2902378601 = true := rfl
private theorem s_50 : checkTerras10BitTree 25 11 65536 1073775387 531441 8707401524 = true := rfl
private theorem s_51 : checkTerras10BitTree 25 10 131072 1073759003 4782969 39182708987 = true := rfl
private theorem s_52 : checkTerras10BitTree 25 10 131072 1073824539 1594323 13061700157 = true := rfl
private theorem s_53 : checkTerras10BitTree 25 11 65536 1073791771 531441 8707534384 = true := rfl
private theorem s_54 : checkTerras10BitTree 25 11 65536 1073750811 531441 8707202234 = true := rfl
private theorem s_55 : checkTerras10BitTree 25 11 65536 1073783579 177147 2902489318 = true := rfl
private theorem s_56 : checkTerras10BitTree 25 12 32768 1073767195 59049 1934963354 = true := rfl
private theorem s_57 : checkTerras10BitTree 25 11 65536 1073746715 177147 2902389673 = true := rfl
private theorem s_58 : checkTerras10BitTree 25 11 65536 1073779483 531441 8707434740 = true := rfl
private theorem s_59 : checkTerras10BitTree 25 12 32768 1073763099 59049 1934955973 = true := rfl
private theorem s_60 : checkTerras10BitTree 25 13 16384 1073754907 19683 1289960807 = true := rfl
private theorem s_61 : checkTerras10BitTree 25 10 131072 1073744667 1594323 13060728616 = true := rfl
private theorem s_62 : checkTerras10BitTree 25 10 131072 1073810203 4782969 39184577333 = true := rfl
private theorem s_63 : checkTerras10BitTree 25 11 65536 1073777435 531441 8707418131 = true := rfl
private theorem s_64 : checkTerras10BitTree 25 11 65536 1073761051 531441 8707285271 = true := rfl
private theorem s_65 : checkTerras10BitTree 25 11 65536 1073793819 177147 2902516997 = true := rfl
private theorem s_66 : checkTerras10BitTree 25 12 32768 1073752859 59049 1934937520 = true := rfl
private theorem s_67 : checkTerras10BitTree 25 11 65536 1073769243 177147 2902450567 = true := rfl
private theorem s_68 : checkTerras10BitTree 25 11 65536 1073802011 531441 8707617422 = true := rfl
private theorem s_69 : checkTerras10BitTree 25 10 131072 1073748763 1594323 13060778438 = true := rfl
private theorem s_70 : checkTerras10BitTree 25 10 131072 1073814299 4782969 39184726799 = true := rfl
private theorem s_71 : checkTerras10BitTree 25 9 262144 1073781531 14348907 58775296585 = true := rfl
private theorem s_72 : checkTerras10BitTree 25 9 262144 1073912603 43046721 176347413116 = true := rfl
private theorem s_73 : checkTerras10BitTree 25 10 131072 1073847067 4782969 39185922541 = true := rfl
private theorem s_74 : checkTerras10BitTree 25 10 131072 1073765147 4782969 39182933186 = true := rfl
private theorem s_75 : checkTerras10BitTree 25 10 131072 1073830683 1594323 13061774890 = true := rfl
private theorem s_76 : checkTerras10BitTree 25 11 65536 1073797915 531441 8707584206 = true := rfl
private theorem s_77 : checkTerras10BitTree 25 10 131072 1073756955 4782969 39182634251 = true := rfl
private theorem s_78 : checkTerras10BitTree 25 10 131072 1073822491 1594323 13061675245 = true := rfl
private theorem s_79 : checkTerras10BitTree 25 11 65536 1073789723 531441 8707517776 = true := rfl
private theorem s_80 : checkTerras10BitTree 25 11 65536 1073773339 531441 8707384916 = true := rfl
private theorem s_81 : checkTerras10BitTree 25 11 65536 1073806107 177147 2902550212 = true := rfl
private theorem s_82 : checkTerras10BitTree 25 10 131072 1073743643 4782969 39182148478 = true := rfl
private theorem s_83 : checkTerras10BitTree 25 9 262144 1073809179 14348907 58776809944 = true := rfl
private theorem s_84 : checkTerras10BitTree 25 9 262144 1073940251 43046721 176351953193 = true := rfl
private theorem s_85 : checkTerras10BitTree 25 10 131072 1073776411 1594323 13061114740 = true := rfl
private theorem s_86 : checkTerras10BitTree 25 10 131072 1073841947 4782969 39185735705 = true := rfl
private theorem s_87 : checkTerras10BitTree 25 10 131072 1073760027 4782969 39182746349 = true := rfl
private theorem s_88 : checkTerras10BitTree 25 9 262144 1073825563 43046721 176333120252 = true := rfl
private theorem s_89 : checkTerras10BitTree 25 9 262144 1073956635 14348907 58784881204 = true := rfl
private theorem s_90 : checkTerras10BitTree 25 9 262144 1073792795 14348907 58775913137 = true := rfl
private theorem s_91 : checkTerras10BitTree 25 9 262144 1073923867 43046721 176349262772 = true := rfl
private theorem s_92 : checkTerras10BitTree 25 9 262144 1073858331 129140163 529015503275 = true := rfl
private theorem s_93 : checkTerras10BitTree 25 9 262144 1073989403 43046721 176360024452 = true := rfl
private theorem s_94 : checkTerras10BitTree 25 10 131072 1073751835 4782969 39182447414 = true := rfl
private theorem s_95 : checkTerras10BitTree 25 10 131072 1073817371 1594323 13061612966 = true := rfl
private theorem s_96 : checkTerras10BitTree 25 10 131072 1073784603 4782969 39183643156 = true := rfl
private theorem s_97 : checkTerras10BitTree 25 9 262144 1073850139 14348907 58779051961 = true := rfl
private theorem s_98 : checkTerras10BitTree 25 9 262144 1073981211 43046721 176358679244 = true := rfl
private theorem s_99 : checkTerras10BitTree 25 10 131072 1073768219 1594323 13061015095 = true := rfl
private theorem s_100 : checkTerras10BitTree 25 10 131072 1073833755 4782969 39185436770 = true := rfl
private theorem s_101 : checkTerras10BitTree 25 11 65536 1073800987 531441 8707609117 = true := rfl
private theorem s_102 : checkTerras10BitTree 25 10 131072 1073747739 1594323 13060765982 = true := rfl
private theorem s_103 : checkTerras10BitTree 25 10 131072 1073813275 4782969 39184689431 = true := rfl
private theorem s_104 : checkTerras10BitTree 25 9 262144 1073780507 14348907 58775240533 = true := rfl
private theorem s_105 : checkTerras10BitTree 25 9 262144 1073911579 43046721 176347244960 = true := rfl
private theorem s_106 : checkTerras10BitTree 25 10 131072 1073846043 4782969 39185885173 = true := rfl
private theorem s_107 : checkTerras10BitTree 25 10 131072 1073764123 4782969 39182895818 = true := rfl
private theorem s_108 : checkTerras10BitTree 25 10 131072 1073829659 1594323 13061762434 = true := rfl
private theorem s_109 : checkTerras10BitTree 25 11 65536 1073796891 531441 8707575902 = true := rfl
private theorem s_110 : checkTerras10BitTree 25 10 131072 1073755931 4782969 39182596883 = true := rfl
private theorem s_111 : checkTerras10BitTree 25 10 131072 1073821467 1594323 13061662789 = true := rfl
private theorem s_112 : checkTerras10BitTree 25 11 65536 1073788699 531441 8707509472 = true := rfl
private theorem s_113 : checkTerras10BitTree 25 11 65536 1073772315 531441 8707376612 = true := rfl
private theorem s_114 : checkTerras10BitTree 25 11 65536 1073805083 177147 2902547444 = true := rfl
private theorem s_115 : checkTerras10BitTree 25 12 32768 1073745691 59049 1934924603 = true := rfl
private theorem s_116 : checkTerras10BitTree 25 11 65536 1073762075 531441 8707293575 = true := rfl
private theorem s_117 : checkTerras10BitTree 25 11 65536 1073794843 177147 2902519765 = true := rfl
private theorem s_118 : checkTerras10BitTree 25 11 65536 1073753883 177147 2902409048 = true := rfl
private theorem s_119 : checkTerras10BitTree 25 11 65536 1073786651 531441 8707492865 = true := rfl
private theorem s_120 : checkTerras10BitTree 25 10 131072 1073770267 1594323 13061040007 = true := rfl
private theorem s_121 : checkTerras10BitTree 25 10 131072 1073835803 4782969 39185511506 = true := rfl
private theorem s_122 : checkTerras10BitTree 25 11 65536 1073803035 531441 8707625725 = true := rfl
private theorem s_123 : checkTerras10BitTree 25 11 65536 1073749787 531441 8707193929 = true := rfl
private theorem s_124 : checkTerras10BitTree 25 10 131072 1073782555 4782969 39183568424 = true := rfl
private theorem s_125 : checkTerras10BitTree 25 10 131072 1073848091 1594323 13061986636 = true := rfl
private theorem s_126 : checkTerras10BitTree 25 11 65536 1073766171 177147 2902442263 = true := rfl
private theorem s_127 : checkTerras10BitTree 25 11 65536 1073798939 531441 8707592510 = true := rfl
private theorem s_128 : checkTerras10BitTree 25 11 65536 1073757979 531441 8707260359 = true := rfl
private theorem s_129 : checkTerras10BitTree 25 10 131072 1073790747 4782969 39183867359 = true := rfl
private theorem s_130 : checkTerras10BitTree 25 10 131072 1073856283 1594323 13062086281 = true := rfl
private theorem s_131 : checkTerras10BitTree 25 10 131072 1073774363 1594323 13061089829 = true := rfl
private theorem s_132 : checkTerras10BitTree 25 10 131072 1073839899 4782969 39185660972 = true := rfl
private theorem s_133 : checkTerras10BitTree 25 9 262144 1073807131 43046721 176330093534 = true := rfl
private theorem s_134 : checkTerras10BitTree 25 9 262144 1073938203 14348907 58783872298 = true := rfl
private theorem s_135 : checkTerras10BitTree 25 10 131072 1073872667 4782969 39186856714 = true := rfl
private theorem s_136 : checkTerras10BitTree 25 11 65536 1073741855 531441 8707129607 = true := rfl
private theorem s_137 : checkTerras10BitTree 25 11 65536 1073774623 177147 2902465109 = true := rfl
private theorem s_138 : checkTerras10BitTree 25 11 65536 1073758239 531441 8707262467 = true := rfl
private theorem s_139 : checkTerras10BitTree 25 10 131072 1073791007 4782969 39183876845 = true := rfl
private theorem s_140 : checkTerras10BitTree 25 10 131072 1073856543 1594323 13062089443 = true := rfl
private theorem s_141 : checkTerras10BitTree 25 11 65536 1073750047 177147 2902398679 = true := rfl
private theorem s_142 : checkTerras10BitTree 25 11 65536 1073782815 531441 8707461758 = true := rfl
private theorem s_143 : checkTerras10BitTree 25 12 32768 1073766431 59049 1934961977 = true := rfl
private theorem s_144 : checkTerras10BitTree 25 11 65536 1073745951 531441 8707162823 = true := rfl
private theorem s_145 : checkTerras10BitTree 25 11 65536 1073778719 177147 2902476181 = true := rfl
private theorem s_146 : checkTerras10BitTree 25 12 32768 1073762335 59049 1934954596 = true := rfl
private theorem s_147 : checkTerras10BitTree 25 13 16384 1073754143 19683 1289959889 = true := rfl
private theorem s_148 : checkTerras10BitTree 25 13 16384 1073747999 19683 1289952508 = true := rfl
private theorem s_149 : checkTerras10BitTree 25 11 65536 1073756191 177147 2902415287 = true := rfl
private theorem s_150 : checkTerras10BitTree 25 11 65536 1073788959 531441 8707511582 = true := rfl
private theorem s_151 : checkTerras10BitTree 25 12 32768 1073772575 59049 1934973049 = true := rfl
private theorem s_152 : checkTerras10BitTree 25 10 131072 1073742879 4782969 39182120594 = true := rfl
private theorem s_153 : checkTerras10BitTree 25 10 131072 1073808415 1594323 13061504026 = true := rfl
private theorem s_154 : checkTerras10BitTree 25 11 65536 1073775647 531441 8707403630 = true := rfl
private theorem s_155 : checkTerras10BitTree 25 9 262144 1073759263 14348907 58774077697 = true := rfl
private theorem s_156 : checkTerras10BitTree 25 9 262144 1073890335 43046721 176343756452 = true := rfl
private theorem s_157 : checkTerras10BitTree 25 10 131072 1073824799 4782969 39185109949 = true := rfl
private theorem s_158 : checkTerras10BitTree 25 10 131072 1073792031 4782969 39183914207 = true := rfl
private theorem s_159 : checkTerras10BitTree 25 10 131072 1073857567 1594323 13062101897 = true := rfl
private theorem s_160 : checkTerras10BitTree 25 11 65536 1073751071 531441 8707204340 = true := rfl
private theorem s_161 : checkTerras10BitTree 25 11 65536 1073783839 177147 2902490020 = true := rfl
private theorem s_162 : checkTerras10BitTree 25 11 65536 1073767455 531441 8707337200 = true := rfl
private theorem s_163 : checkTerras10BitTree 25 10 131072 1073800223 1594323 13061404381 = true := rfl
private theorem s_164 : checkTerras10BitTree 25 10 131072 1073865759 4782969 39186604628 = true := rfl
private theorem s_165 : checkTerras10BitTree 25 11 65536 1073746975 177147 2902390375 = true := rfl
private theorem s_166 : checkTerras10BitTree 25 11 65536 1073779743 531441 8707436846 = true := rfl
private theorem s_167 : checkTerras10BitTree 25 12 32768 1073763359 59049 1934956441 = true := rfl
private theorem s_168 : checkTerras10BitTree 25 11 65536 1073755167 531441 8707237555 = true := rfl
private theorem s_169 : checkTerras10BitTree 25 10 131072 1073787935 4782969 39183764741 = true := rfl
private theorem s_170 : checkTerras10BitTree 25 10 131072 1073853471 1594323 13062052075 = true := rfl
private theorem s_171 : checkTerras10BitTree 25 11 65536 1073771551 177147 2902456805 = true := rfl
private theorem s_172 : checkTerras10BitTree 25 11 65536 1073804319 531441 8707636136 = true := rfl
private theorem s_173 : checkTerras10BitTree 25 12 32768 1073744927 59049 1934923226 = true := rfl
private theorem s_174 : checkTerras10BitTree 25 11 65536 1073761311 177147 2902429126 = true := rfl
private theorem s_175 : checkTerras10BitTree 25 11 65536 1073794079 531441 8707553099 = true := rfl
private theorem s_176 : checkTerras10BitTree 25 11 65536 1073753119 531441 8707220948 = true := rfl
private theorem s_177 : checkTerras10BitTree 25 11 65536 1073785887 177147 2902495556 = true := rfl
private theorem s_178 : checkTerras10BitTree 25 11 65536 1073769503 531441 8707353808 = true := rfl
private theorem s_179 : checkTerras10BitTree 25 10 131072 1073802271 1594323 13061429293 = true := rfl
private theorem s_180 : checkTerras10BitTree 25 10 131072 1073867807 4782969 39186679364 = true := rfl
private theorem s_181 : checkTerras10BitTree 25 13 16384 1073749023 19683 1289953738 = true := rfl
private theorem s_182 : checkTerras10BitTree 25 11 65536 1073757215 531441 8707254164 = true := rfl
private theorem s_183 : checkTerras10BitTree 25 11 65536 1073789983 177147 2902506628 = true := rfl
private theorem s_184 : checkTerras10BitTree 25 12 32768 1073773599 59049 1934974894 = true := rfl
private theorem s_185 : checkTerras10BitTree 25 13 16384 1073746463 19683 1289950663 = true := rfl
private theorem s_186 : checkTerras10BitTree 25 12 32768 1073754655 59049 1934940757 = true := rfl
private theorem s_187 : checkTerras10BitTree 25 11 65536 1073771039 531441 8707366268 = true := rfl
private theorem s_188 : checkTerras10BitTree 25 11 65536 1073803807 177147 2902543996 = true := rfl
private theorem s_189 : checkTerras10BitTree 25 13 16384 1073747487 19683 1289951893 = true := rfl
private theorem s_190 : checkTerras10BitTree 25 12 32768 1073755679 59049 1934942602 = true := rfl
private theorem s_191 : checkTerras10BitTree 25 11 65536 1073772063 177147 2902458190 = true := rfl
private theorem s_192 : checkTerras10BitTree 25 11 65536 1073804831 531441 8707640291 = true := rfl
private theorem s_193 : checkTerras10BitTree 25 12 32768 1073745439 59049 1934924149 = true := rfl
private theorem s_194 : checkTerras10BitTree 25 11 65536 1073761823 531441 8707291532 = true := rfl
private theorem s_195 : checkTerras10BitTree 25 11 65536 1073794591 177147 2902519084 = true := rfl
private theorem s_196 : checkTerras10BitTree 25 13 16384 1073753631 19683 1289959274 = true := rfl
private theorem s_197 : checkTerras10BitTree 25 12 32768 1073749535 59049 1934931530 = true := rfl
private theorem s_198 : checkTerras10BitTree 25 11 65536 1073765919 177147 2902441582 = true := rfl
private theorem s_199 : checkTerras10BitTree 25 11 65536 1073798687 531441 8707590467 = true := rfl
private theorem s_200 : checkTerras10BitTree 25 11 65536 1073757727 531441 8707258316 = true := rfl
private theorem s_201 : checkTerras10BitTree 25 11 65536 1073790495 177147 2902508012 = true := rfl
private theorem s_202 : checkTerras10BitTree 25 11 65536 1073774111 531441 8707391176 = true := rfl
private theorem s_203 : checkTerras10BitTree 25 10 131072 1073806879 1594323 13061485345 = true := rfl
private theorem s_204 : checkTerras10BitTree 25 10 131072 1073872415 4782969 39186847520 = true := rfl
private theorem s_205 : checkTerras10BitTree 25 12 32768 1073746719 59049 1934926456 = true := rfl
private theorem s_206 : checkTerras10BitTree 25 11 65536 1073763103 177147 2902433971 = true := rfl
private theorem s_207 : checkTerras10BitTree 25 11 65536 1073795871 531441 8707567634 = true := rfl
private theorem s_208 : checkTerras10BitTree 25 13 16384 1073754911 19683 1289960812 = true := rfl
private theorem s_209 : checkTerras10BitTree 25 13 16384 1073744671 19683 1289948510 = true := rfl
private theorem s_210 : checkTerras10BitTree 25 11 65536 1073752863 531441 8707218875 = true := rfl
private theorem s_211 : checkTerras10BitTree 25 11 65536 1073785631 177147 2902494865 = true := rfl
private theorem s_212 : checkTerras10BitTree 25 12 32768 1073769247 59049 1934967052 = true := rfl
private theorem s_213 : checkTerras10BitTree 25 11 65536 1073748767 531441 8707185659 = true := rfl
private theorem s_214 : checkTerras10BitTree 25 11 65536 1073781535 177147 2902483793 = true := rfl
private theorem s_215 : checkTerras10BitTree 25 11 65536 1073765151 531441 8707318519 = true := rfl
private theorem s_216 : checkTerras10BitTree 25 10 131072 1073797919 4782969 39184129079 = true := rfl
private theorem s_217 : checkTerras10BitTree 25 10 131072 1073863455 1594323 13062173521 = true := rfl
private theorem s_218 : checkTerras10BitTree 25 11 65536 1073756959 177147 2902417363 = true := rfl
private theorem s_219 : checkTerras10BitTree 25 11 65536 1073789727 531441 8707517810 = true := rfl
private theorem s_220 : checkTerras10BitTree 25 12 32768 1073773343 59049 1934974433 = true := rfl
private theorem s_221 : checkTerras10BitTree 25 12 32768 1073745695 59049 1934924611 = true := rfl
private theorem s_222 : checkTerras10BitTree 25 11 65536 1073762079 531441 8707293611 = true := rfl
private theorem s_223 : checkTerras10BitTree 25 11 65536 1073794847 177147 2902519777 = true := rfl
private theorem s_224 : checkTerras10BitTree 25 13 16384 1073753887 19683 1289959582 = true := rfl

/-- Pure-kernel Terras-10 branch certificate (`rem = 18`, `1331481` `T10` steps). -/
theorem w30_br_149 : checkTerras10BitTree 25 18 512 1073742107 6561 13759417916 = true :=
  (checkTerras10BitTree_step_even 25 17 512 1073742107 6561 13759417916 rfl (checkTerras10BitTree_step_even 25 16 1024 1073742107 6561 6879708958 rfl (checkTerras10BitTree_step_odd 25 15 2048 1073742107 6561 3439854479 rfl (checkTerras10BitTree_step_odd 25 14 4096 1073742107 19683 5159781719 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073742107 59049 7739672579 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073742107 177147 11609508869 rfl (checkTerras10BitTree_step_even 25 11 32768 1073742107 531441 17414263304 rfl s_0 (checkTerras10BitTree_step_even 25 10 65536 1073774875 1594323 26122192118 rfl s_1 s_2)) (checkTerras10BitTree_step_even 25 11 32768 1073758491 177147 5804843008 rfl s_3 s_4)) (checkTerras10BitTree_step_even 25 12 16384 1073750299 59049 3869865814 rfl s_5 (checkTerras10BitTree_step_odd 25 11 32768 1073766683 177147 5804887295 rfl s_6 s_7))) (checkTerras10BitTree_step_odd 25 13 8192 1073746203 19683 2579900701 rfl (checkTerras10BitTree_step_even 25 12 16384 1073746203 59049 3869851052 rfl s_8 (checkTerras10BitTree_step_even 25 11 32768 1073762587 177147 5804865152 rfl s_9 s_10)) s_11)) (checkTerras10BitTree_step_even_prune 25 14 4096 1073744155 6561 1719930520 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 1073748251 19683 2579905622 rfl s_12 (checkTerras10BitTree_step_even 25 12 16384 1073756443 59049 3869887958 rfl s_13 (checkTerras10BitTree_step_odd 25 11 32768 1073772827 177147 5804920511 rfl s_14 s_15))))) (checkTerras10BitTree_step_odd 25 15 2048 1073743131 19683 10319573279 rfl (checkTerras10BitTree_step_odd 25 14 4096 1073743131 59049 15479359919 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073743131 177147 23219039879 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073743131 531441 34828559819 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073743131 1594323 52242839729 rfl (checkTerras10BitTree_step_even 25 10 65536 1073743131 4782969 78364259594 rfl s_16 (checkTerras10BitTree_step_odd 25 9 131072 1073808667 14348907 117553563845 rfl s_17 s_18)) (checkTerras10BitTree_step_even 25 10 65536 1073775899 1594323 26122217026 rfl s_19 s_20)) (checkTerras10BitTree_step_even 25 11 32768 1073759515 531441 17414545630 rfl s_21 (checkTerras10BitTree_step_odd 25 10 65536 1073792283 1594323 26122615607 rfl s_22 s_23))) (checkTerras10BitTree_step_odd 25 12 16384 1073751323 177147 11609608513 rfl (checkTerras10BitTree_step_even 25 11 32768 1073751323 531441 17414412770 rfl s_24 (checkTerras10BitTree_step_odd 25 10 65536 1073784091 1594323 26122416317 rfl s_25 s_26)) (checkTerras10BitTree_step_even 25 11 32768 1073767707 177147 5804892830 rfl s_27 s_28))) (checkTerras10BitTree_step_even 25 13 8192 1073747227 59049 7739709484 rfl (checkTerras10BitTree_step_even 25 12 16384 1073747227 59049 3869854742 rfl s_29 (checkTerras10BitTree_step_odd 25 11 32768 1073763611 177147 5804870687 rfl s_30 s_31)) (checkTerras10BitTree_step_even 25 12 16384 1073755419 177147 11609652800 rfl (checkTerras10BitTree_step_even 25 11 32768 1073755419 177147 5804826400 rfl s_32 s_33) (checkTerras10BitTree_step_odd 25 11 32768 1073771803 531441 17414744921 rfl (checkTerras10BitTree_step_even 25 10 65536 1073771803 1594323 26122117382 rfl s_34 s_35) s_36)))) (checkTerras10BitTree_step_odd 25 14 4096 1073745179 19683 5159796481 rfl (checkTerras10BitTree_step_even 25 13 8192 1073745179 59049 7739694722 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073745179 59049 3869847361 rfl (checkTerras10BitTree_step_even 25 11 32768 1073745179 177147 5804771042 rfl s_37 s_38) s_39) (checkTerras10BitTree_step_odd 25 12 16384 1073753371 177147 11609630657 rfl (checkTerras10BitTree_step_even 25 11 32768 1073753371 531441 17414445986 rfl s_40 (checkTerras10BitTree_step_odd 25 10 65536 1073786139 1594323 26122466141 rfl s_41 s_42)) (checkTerras10BitTree_step_even 25 11 32768 1073769755 177147 5804903902 rfl s_43 s_44))) (checkTerras10BitTree_step_even 25 13 8192 1073749275 19683 2579908082 rfl s_45 (checkTerras10BitTree_step_even 25 12 16384 1073757467 59049 3869891648 rfl s_46 (checkTerras10BitTree_step_even 25 11 32768 1073773851 177147 5804926046 rfl s_47 s_48)))))) (checkTerras10BitTree_step_even 25 16 1024 1073742619 19683 20639136716 rfl (checkTerras10BitTree_step_even 25 15 2048 1073742619 19683 10319568358 rfl (checkTerras10BitTree_step_odd 25 14 4096 1073742619 19683 5159784179 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073742619 59049 7739676269 rfl (checkTerras10BitTree_step_even 25 12 16384 1073742619 177147 11609514404 rfl (checkTerras10BitTree_step_even 25 11 32768 1073742619 177147 5804757202 rfl s_49 s_50) (checkTerras10BitTree_step_odd 25 11 32768 1073759003 531441 17414537327 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073759003 1594323 26121805991 rfl s_51 s_52) s_53)) (checkTerras10BitTree_step_odd 25 12 16384 1073750811 59049 3869867659 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073750811 177147 5804801489 rfl s_54 s_55) s_56)) (checkTerras10BitTree_step_odd 25 13 8192 1073746715 19683 2579901931 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073746715 59049 3869852897 rfl (checkTerras10BitTree_step_even 25 11 32768 1073746715 177147 5804779346 rfl s_57 s_58) s_59) s_60)) (checkTerras10BitTree_step_even 25 14 4096 1073744667 59049 15479382062 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073744667 59049 7739691031 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073744667 177147 11609536547 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073744667 531441 17414304821 rfl (checkTerras10BitTree_step_even 25 10 65536 1073744667 1594323 26121457232 rfl s_61 s_62) s_63) (checkTerras10BitTree_step_odd 25 11 32768 1073761051 177147 5804856847 rfl s_64 s_65)) (checkTerras10BitTree_step_even 25 12 16384 1073752859 59049 3869875040 rfl s_66 (checkTerras10BitTree_step_even 25 11 32768 1073769243 177147 5804901134 rfl s_67 s_68))) (checkTerras10BitTree_step_odd 25 13 8192 1073748763 177147 23219161667 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073748763 531441 34828742501 rfl (checkTerras10BitTree_step_even 25 11 32768 1073748763 1594323 52243113752 rfl (checkTerras10BitTree_step_even 25 10 65536 1073748763 1594323 26121556876 rfl s_69 s_70) (checkTerras10BitTree_step_odd 25 10 65536 1073781531 4782969 78367062113 rfl (checkTerras10BitTree_step_even 25 9 131072 1073781531 14348907 117550593170 rfl s_71 s_72) s_73)) (checkTerras10BitTree_step_odd 25 11 32768 1073765147 531441 17414636971 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073765147 1594323 26121955457 rfl s_74 s_75) s_76)) (checkTerras10BitTree_step_odd 25 12 16384 1073756955 177147 11609669407 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073756955 531441 17414504111 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073756955 1594323 26121756167 rfl s_77 s_78) s_79) (checkTerras10BitTree_step_odd 25 11 32768 1073773339 177147 5804923277 rfl s_80 s_81))))) (checkTerras10BitTree_step_odd 25 15 2048 1073743643 59049 30958734599 rfl (checkTerras10BitTree_step_odd 25 14 4096 1073743643 177147 46438101899 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073743643 531441 69657152849 rfl (checkTerras10BitTree_step_even 25 12 16384 1073743643 1594323 104485729274 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073743643 1594323 52242864637 rfl (checkTerras10BitTree_step_even 25 10 65536 1073743643 4782969 78364296956 rfl s_82 (checkTerras10BitTree_step_even 25 9 131072 1073809179 14348907 117553619888 rfl s_83 s_84)) (checkTerras10BitTree_step_even 25 10 65536 1073776411 1594323 26122229480 rfl s_85 s_86)) (checkTerras10BitTree_step_even 25 11 32768 1073760027 4782969 156730985396 rfl (checkTerras10BitTree_step_even 25 10 65536 1073760027 4782969 78365492698 rfl s_87 (checkTerras10BitTree_step_odd 25 9 131072 1073825563 14348907 117555413501 rfl s_88 s_89)) (checkTerras10BitTree_step_even 25 10 65536 1073792795 14348907 235103652548 rfl (checkTerras10BitTree_step_even 25 9 131072 1073792795 14348907 117551826274 rfl s_90 s_91) (checkTerras10BitTree_step_odd 25 9 131072 1073858331 43046721 352677002183 rfl s_92 s_93)))) (checkTerras10BitTree_step_odd 25 12 16384 1073751835 531441 34828842145 rfl (checkTerras10BitTree_step_even 25 11 32768 1073751835 1594323 52243263218 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073751835 1594323 26121631609 rfl s_94 s_95) (checkTerras10BitTree_step_even 25 10 65536 1073784603 4782969 78367286312 rfl s_96 (checkTerras10BitTree_step_even 25 9 131072 1073850139 14348907 117558103922 rfl s_97 s_98))) (checkTerras10BitTree_step_odd 25 11 32768 1073768219 531441 17414686793 rfl (checkTerras10BitTree_step_even 25 10 65536 1073768219 1594323 26122030190 rfl s_99 s_100) s_101))) (checkTerras10BitTree_step_odd 25 13 8192 1073747739 177147 23219139523 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073747739 531441 34828709285 rfl (checkTerras10BitTree_step_even 25 11 32768 1073747739 1594323 52243063928 rfl (checkTerras10BitTree_step_even 25 10 65536 1073747739 1594323 26121531964 rfl s_102 s_103) (checkTerras10BitTree_step_odd 25 10 65536 1073780507 4782969 78366987377 rfl (checkTerras10BitTree_step_even 25 9 131072 1073780507 14348907 117550481066 rfl s_104 s_105) s_106)) (checkTerras10BitTree_step_odd 25 11 32768 1073764123 531441 17414620363 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073764123 1594323 26121930545 rfl s_107 s_108) s_109)) (checkTerras10BitTree_step_odd 25 12 16384 1073755931 177147 11609658335 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073755931 531441 17414487503 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073755931 1594323 26121731255 rfl s_110 s_111) s_112) (checkTerras10BitTree_step_odd 25 11 32768 1073772315 177147 5804917741 rfl s_113 s_114)))) (checkTerras10BitTree_step_even 25 14 4096 1073745691 59049 15479396824 rfl (checkTerras10BitTree_step_even 25 13 8192 1073745691 59049 7739698412 rfl (checkTerras10BitTree_step_even 25 12 16384 1073745691 59049 3869849206 rfl s_115 (checkTerras10BitTree_step_odd 25 11 32768 1073762075 177147 5804862383 rfl s_116 s_117)) (checkTerras10BitTree_step_even 25 12 16384 1073753883 177147 11609636192 rfl (checkTerras10BitTree_step_even 25 11 32768 1073753883 177147 5804818096 rfl s_118 s_119) (checkTerras10BitTree_step_odd 25 11 32768 1073770267 531441 17414720009 rfl (checkTerras10BitTree_step_even 25 10 65536 1073770267 1594323 26122080014 rfl s_120 s_121) s_122))) (checkTerras10BitTree_step_even 25 13 8192 1073749787 177147 23219183810 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073749787 177147 11609591905 rfl (checkTerras10BitTree_step_even 25 11 32768 1073749787 531441 17414387858 rfl s_123 (checkTerras10BitTree_step_odd 25 10 65536 1073782555 1594323 26122378949 rfl s_124 s_125)) (checkTerras10BitTree_step_even 25 11 32768 1073766171 177147 5804884526 rfl s_126 s_127)) (checkTerras10BitTree_step_even 25 12 16384 1073757979 531441 34829041436 rfl (checkTerras10BitTree_step_even 25 11 32768 1073757979 531441 17414520718 rfl s_128 (checkTerras10BitTree_step_odd 25 10 65536 1073790747 1594323 26122578239 rfl s_129 s_130)) (checkTerras10BitTree_step_even 25 11 32768 1073774363 1594323 52244359316 rfl (checkTerras10BitTree_step_even 25 10 65536 1073774363 1594323 26122179658 rfl s_131 s_132) (checkTerras10BitTree_step_odd 25 10 65536 1073807131 4782969 78368930459 rfl (checkTerras10BitTree_step_odd 25 9 131072 1073807131 14348907 117553395689 rfl s_133 s_134) s_135))))))))

/-- Pure-kernel Terras-10 branch certificate (`rem = 19`, `772039` `T10` steps). -/
theorem w30_br_2935 : checkTerras10BitTree 25 19 256 1073741855 729 3057647707 = true :=
  (checkTerras10BitTree_step_odd 25 18 256 1073741855 729 3057647707 rfl (checkTerras10BitTree_step_odd 25 17 512 1073741855 2187 4586471561 rfl (checkTerras10BitTree_step_even 25 16 1024 1073741855 6561 6879707342 rfl (checkTerras10BitTree_step_odd 25 15 2048 1073741855 6561 3439853671 rfl (checkTerras10BitTree_step_odd 25 14 4096 1073741855 19683 5159780507 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073741855 59049 7739670761 rfl (checkTerras10BitTree_step_even 25 12 16384 1073741855 177147 11609506142 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073741855 177147 5804753071 rfl s_136 s_137) (checkTerras10BitTree_step_even 25 11 32768 1073758239 531441 17414524934 rfl s_138 (checkTerras10BitTree_step_odd 25 10 65536 1073791007 1594323 26122584563 rfl s_139 s_140))) (checkTerras10BitTree_step_odd 25 12 16384 1073750047 59049 3869864905 rfl (checkTerras10BitTree_step_even 25 11 32768 1073750047 177147 5804797358 rfl s_141 s_142) s_143)) (checkTerras10BitTree_step_odd 25 13 8192 1073745951 19683 2579900095 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073745951 59049 3869850143 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073745951 177147 5804775215 rfl s_144 s_145) s_146) s_147)) (checkTerras10BitTree_step_even_prune 25 14 4096 1073743903 6561 1719930116 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 1073747999 19683 2579905016 rfl s_148 (checkTerras10BitTree_step_odd 25 12 16384 1073756191 59049 3869887049 rfl (checkTerras10BitTree_step_even 25 11 32768 1073756191 177147 5804830574 rfl s_149 s_150) s_151)))) (checkTerras10BitTree_step_odd 25 15 2048 1073742879 19683 10319570855 rfl (checkTerras10BitTree_step_odd 25 14 4096 1073742879 59049 15479356283 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073742879 177147 23219034425 rfl (checkTerras10BitTree_step_even 25 12 16384 1073742879 531441 34828551638 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073742879 531441 17414275819 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073742879 1594323 26121413729 rfl s_152 s_153) s_154) (checkTerras10BitTree_step_odd 25 11 32768 1073759263 1594323 52243624619 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073759263 4782969 78365436929 rfl (checkTerras10BitTree_step_even 25 9 131072 1073759263 14348907 117548155394 rfl s_155 s_156) s_157) (checkTerras10BitTree_step_odd 25 10 65536 1073792031 1594323 26122609471 rfl s_158 s_159))) (checkTerras10BitTree_step_even 25 12 16384 1073751071 177147 11609605786 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073751071 177147 5804802893 rfl s_160 s_161) (checkTerras10BitTree_step_even 25 11 32768 1073767455 531441 17414674400 rfl s_162 (checkTerras10BitTree_step_even 25 10 65536 1073800223 1594323 26122808762 rfl s_163 s_164)))) (checkTerras10BitTree_step_even 25 13 8192 1073746975 59049 7739707666 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073746975 59049 3869853833 rfl (checkTerras10BitTree_step_even 25 11 32768 1073746975 177147 5804780750 rfl s_165 s_166) s_167) (checkTerras10BitTree_step_odd 25 12 16384 1073755167 177147 11609650073 rfl (checkTerras10BitTree_step_even 25 11 32768 1073755167 531441 17414475110 rfl s_168 (checkTerras10BitTree_step_odd 25 10 65536 1073787935 1594323 26122509827 rfl s_169 s_170)) (checkTerras10BitTree_step_even 25 11 32768 1073771551 177147 5804913610 rfl s_171 s_172)))) (checkTerras10BitTree_step_odd 25 14 4096 1073744927 19683 5159795269 rfl (checkTerras10BitTree_step_even 25 13 8192 1073744927 59049 7739692904 rfl (checkTerras10BitTree_step_even 25 12 16384 1073744927 59049 3869846452 rfl s_173 (checkTerras10BitTree_step_even 25 11 32768 1073761311 177147 5804858252 rfl s_174 s_175)) (checkTerras10BitTree_step_even 25 12 16384 1073753119 177147 11609627930 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073753119 177147 5804813965 rfl s_176 s_177) (checkTerras10BitTree_step_even 25 11 32768 1073769503 531441 17414707616 rfl s_178 (checkTerras10BitTree_step_even 25 10 65536 1073802271 1594323 26122858586 rfl s_179 s_180)))) (checkTerras10BitTree_step_even 25 13 8192 1073749023 19683 2579907476 rfl s_181 (checkTerras10BitTree_step_odd 25 12 16384 1073757215 59049 3869890739 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073757215 177147 5804836109 rfl s_182 s_183) s_184))))) (checkTerras10BitTree_step_even 25 16 1024 1073742367 2187 2293236874 rfl (checkTerras10BitTree_step_odd_prune 25 15 2048 1073742367 2187 1146618437 rfl rfl rfl (checkTerras10BitTree_step_even_prune 25 14 4096 1073742367 6561 1719927656 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 1073746463 19683 2579901326 rfl s_185 (checkTerras10BitTree_step_even 25 12 16384 1073754655 59049 3869881514 rfl s_186 (checkTerras10BitTree_step_odd 25 11 32768 1073771039 177147 5804910845 rfl s_187 s_188))))) (checkTerras10BitTree_step_even 25 15 2048 1073743391 6561 3439858592 rfl (checkTerras10BitTree_step_even_prune 25 14 4096 1073743391 6561 1719929296 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 1073747487 19683 2579903786 rfl s_189 (checkTerras10BitTree_step_even 25 12 16384 1073755679 59049 3869885204 rfl s_190 (checkTerras10BitTree_step_even 25 11 32768 1073772063 177147 5804916380 rfl s_191 s_192)))) (checkTerras10BitTree_step_even 25 14 4096 1073745439 19683 5159797730 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073745439 19683 2579898865 rfl (checkTerras10BitTree_step_even 25 12 16384 1073745439 59049 3869848298 rfl s_193 (checkTerras10BitTree_step_odd 25 11 32768 1073761823 177147 5804861021 rfl s_194 s_195)) s_196) (checkTerras10BitTree_step_even 25 13 8192 1073749535 59049 7739726120 rfl (checkTerras10BitTree_step_even 25 12 16384 1073749535 59049 3869863060 rfl s_197 (checkTerras10BitTree_step_even 25 11 32768 1073765919 177147 5804883164 rfl s_198 s_199)) (checkTerras10BitTree_step_even 25 12 16384 1073757727 177147 11609677754 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073757727 177147 5804838877 rfl s_200 s_201) (checkTerras10BitTree_step_even 25 11 32768 1073774111 531441 17414782352 rfl s_202 (checkTerras10BitTree_step_even 25 10 65536 1073806879 1594323 26122970690 rfl s_203 s_204)))))))) (checkTerras10BitTree_step_even_prune 25 17 512 1073742111 729 1528824218 rfl rfl rfl (checkTerras10BitTree_step_odd 25 16 1024 1073742623 2187 2293237421 rfl (checkTerras10BitTree_step_even 25 15 2048 1073742623 6561 3439856132 rfl (checkTerras10BitTree_step_even_prune 25 14 4096 1073742623 6561 1719928066 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 1073746719 19683 2579901941 rfl (checkTerras10BitTree_step_even 25 12 16384 1073746719 59049 3869852912 rfl s_205 (checkTerras10BitTree_step_even 25 11 32768 1073763103 177147 5804867942 rfl s_206 s_207)) s_208)) (checkTerras10BitTree_step_even 25 14 4096 1073744671 19683 5159794040 rfl (checkTerras10BitTree_step_even 25 13 8192 1073744671 19683 2579897020 rfl s_209 (checkTerras10BitTree_step_odd 25 12 16384 1073752863 59049 3869875055 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073752863 177147 5804812583 rfl s_210 s_211) s_212)) (checkTerras10BitTree_step_odd 25 13 8192 1073748767 59049 7739720585 rfl (checkTerras10BitTree_step_even 25 12 16384 1073748767 177147 11609580878 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073748767 177147 5804790439 rfl s_213 s_214) (checkTerras10BitTree_step_even 25 11 32768 1073765151 531441 17414637038 rfl s_215 (checkTerras10BitTree_step_odd 25 10 65536 1073797919 1594323 26122752719 rfl s_216 s_217))) (checkTerras10BitTree_step_odd 25 12 16384 1073756959 59049 3869889817 rfl (checkTerras10BitTree_step_even 25 11 32768 1073756959 177147 5804834726 rfl s_218 s_219) s_220)))) (checkTerras10BitTree_step_even_prune 25 15 2048 1073743647 2187 1146619804 rfl rfl rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 1073745695 6561 1719932987 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 1073745695 19683 2579899481 rfl (checkTerras10BitTree_step_even 25 12 16384 1073745695 59049 3869849222 rfl s_221 (checkTerras10BitTree_step_odd 25 11 32768 1073762079 177147 5804862407 rfl s_222 s_223)) s_224))))))

end ValleyTwoPowThirtyOnePartFourZeroPNT

end
