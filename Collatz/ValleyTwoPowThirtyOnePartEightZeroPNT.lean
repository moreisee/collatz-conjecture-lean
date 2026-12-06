module

public import Collatz.BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

/-!
# Valley Floor Terras-10 Slice 8/12 (`base = 1073741824`, `W = 30`)

100% pure-kernel reduction slice (`2` branch theorem(s), `2102417` `T10` steps, `fuel = 25`).
-/

@[expose] public section

open BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

namespace ValleyTwoPowThirtyOnePartEightZeroPNT

private theorem s_0 : checkTerras10BitTree 25 12 32768 1073742063 59049 1934918065 = true := rfl
private theorem s_1 : checkTerras10BitTree 25 11 65536 1073758447 531441 8707264154 = true := rfl
private theorem s_2 : checkTerras10BitTree 25 11 65536 1073791215 177147 2902509958 = true := rfl
private theorem s_3 : checkTerras10BitTree 25 13 16384 1073750255 19683 1289955218 = true := rfl
private theorem s_4 : checkTerras10BitTree 25 12 32768 1073746159 59049 1934925446 = true := rfl
private theorem s_5 : checkTerras10BitTree 25 11 65536 1073762543 177147 2902432456 = true := rfl
private theorem s_6 : checkTerras10BitTree 25 11 65536 1073795311 531441 8707563089 = true := rfl
private theorem s_7 : checkTerras10BitTree 25 11 65536 1073754351 531441 8707230938 = true := rfl
private theorem s_8 : checkTerras10BitTree 25 11 65536 1073787119 177147 2902498886 = true := rfl
private theorem s_9 : checkTerras10BitTree 25 11 65536 1073770735 531441 8707363798 = true := rfl
private theorem s_10 : checkTerras10BitTree 25 10 131072 1073803503 1594323 13061444278 = true := rfl
private theorem s_11 : checkTerras10BitTree 25 10 131072 1073869039 4782969 39186724319 = true := rfl
private theorem s_12 : checkTerras10BitTree 25 10 131072 1073744111 4782969 39182165549 = true := rfl
private theorem s_13 : checkTerras10BitTree 25 10 131072 1073809647 1594323 13061519011 = true := rfl
private theorem s_14 : checkTerras10BitTree 25 11 65536 1073776879 531441 8707413620 = true := rfl
private theorem s_15 : checkTerras10BitTree 25 9 262144 1073760495 43046721 176322435389 = true := rfl
private theorem s_16 : checkTerras10BitTree 25 9 262144 1073891567 14348907 58781319583 = true := rfl
private theorem s_17 : checkTerras10BitTree 25 10 131072 1073826031 4782969 39185154904 = true := rfl
private theorem s_18 : checkTerras10BitTree 25 10 131072 1073793263 4782969 39183959162 = true := rfl
private theorem s_19 : checkTerras10BitTree 25 10 131072 1073858799 1594323 13062116882 = true := rfl
private theorem s_20 : checkTerras10BitTree 25 11 65536 1073752303 531441 8707214330 = true := rfl
private theorem s_21 : checkTerras10BitTree 25 11 65536 1073785071 177147 2902493350 = true := rfl
private theorem s_22 : checkTerras10BitTree 25 11 65536 1073768687 531441 8707347190 = true := rfl
private theorem s_23 : checkTerras10BitTree 25 10 131072 1073801455 1594323 13061419366 = true := rfl
private theorem s_24 : checkTerras10BitTree 25 10 131072 1073866991 4782969 39186649583 = true := rfl
private theorem s_25 : checkTerras10BitTree 25 11 65536 1073748207 177147 2902393705 = true := rfl
private theorem s_26 : checkTerras10BitTree 25 11 65536 1073780975 531441 8707446836 = true := rfl
private theorem s_27 : checkTerras10BitTree 25 12 32768 1073764591 59049 1934958661 = true := rfl
private theorem s_28 : checkTerras10BitTree 25 11 65536 1073756399 531441 8707247545 = true := rfl
private theorem s_29 : checkTerras10BitTree 25 10 131072 1073789167 4782969 39183809696 = true := rfl
private theorem s_30 : checkTerras10BitTree 25 10 131072 1073854703 1594323 13062067060 = true := rfl
private theorem s_31 : checkTerras10BitTree 25 11 65536 1073772783 177147 2902460135 = true := rfl
private theorem s_32 : checkTerras10BitTree 25 11 65536 1073805551 531441 8707646126 = true := rfl
private theorem s_33 : checkTerras10BitTree 25 10 131072 1073743087 4782969 39182128181 = true := rfl
private theorem s_34 : checkTerras10BitTree 25 10 131072 1073808623 1594323 13061506555 = true := rfl
private theorem s_35 : checkTerras10BitTree 25 11 65536 1073775855 531441 8707405316 = true := rfl
private theorem s_36 : checkTerras10BitTree 25 9 262144 1073759471 43046721 176322267233 = true := rfl
private theorem s_37 : checkTerras10BitTree 25 9 262144 1073890543 14348907 58781263531 = true := rfl
private theorem s_38 : checkTerras10BitTree 25 10 131072 1073825007 4782969 39185117536 = true := rfl
private theorem s_39 : checkTerras10BitTree 25 10 131072 1073792239 4782969 39183921794 = true := rfl
private theorem s_40 : checkTerras10BitTree 25 10 131072 1073857775 1594323 13062104426 = true := rfl
private theorem s_41 : checkTerras10BitTree 25 11 65536 1073751279 531441 8707206026 = true := rfl
private theorem s_42 : checkTerras10BitTree 25 11 65536 1073784047 177147 2902490582 = true := rfl
private theorem s_43 : checkTerras10BitTree 25 11 65536 1073767663 531441 8707338886 = true := rfl
private theorem s_44 : checkTerras10BitTree 25 10 131072 1073800431 1594323 13061406910 = true := rfl
private theorem s_45 : checkTerras10BitTree 25 10 131072 1073865967 4782969 39186612215 = true := rfl
private theorem s_46 : checkTerras10BitTree 25 10 131072 1073747183 1594323 13060759216 = true := rfl
private theorem s_47 : checkTerras10BitTree 25 10 131072 1073812719 4782969 39184669133 = true := rfl
private theorem s_48 : checkTerras10BitTree 25 11 65536 1073779951 531441 8707438531 = true := rfl
private theorem s_49 : checkTerras10BitTree 25 10 131072 1073763567 4782969 39182875519 = true := rfl
private theorem s_50 : checkTerras10BitTree 25 9 262144 1073829103 43046721 176333701517 = true := rfl
private theorem s_51 : checkTerras10BitTree 25 9 262144 1073960175 14348907 58785074959 = true := rfl
private theorem s_52 : checkTerras10BitTree 25 10 131072 1073796335 1594323 13061357087 = true := rfl
private theorem s_53 : checkTerras10BitTree 25 10 131072 1073861871 4782969 39186462746 = true := rfl
private theorem s_54 : checkTerras10BitTree 25 10 131072 1073755375 1594323 13060858861 = true := rfl
private theorem s_55 : checkTerras10BitTree 25 10 131072 1073820911 4782969 39184968068 = true := rfl
private theorem s_56 : checkTerras10BitTree 25 9 262144 1073788143 43046721 176326975466 = true := rfl
private theorem s_57 : checkTerras10BitTree 25 9 262144 1073919215 14348907 58782832942 = true := rfl
private theorem s_58 : checkTerras10BitTree 25 10 131072 1073853679 4782969 39186163810 = true := rfl
private theorem s_59 : checkTerras10BitTree 25 9 262144 1073771759 43046721 176324285045 = true := rfl
private theorem s_60 : checkTerras10BitTree 25 9 262144 1073902831 14348907 58781936135 = true := rfl
private theorem s_61 : checkTerras10BitTree 25 9 262144 1073837295 43046721 176335046725 = true := rfl
private theorem s_62 : checkTerras10BitTree 25 9 262144 1073968367 129140163 529069710257 = true := rfl
private theorem s_63 : checkTerras10BitTree 25 9 262144 1073804527 14348907 58776555295 = true := rfl
private theorem s_64 : checkTerras10BitTree 25 9 262144 1073935599 43046721 176351189246 = true := rfl
private theorem s_65 : checkTerras10BitTree 25 10 131072 1073870063 4782969 39186761681 = true := rfl
private theorem s_66 : checkTerras10BitTree 25 11 65536 1073745135 177147 2902385401 = true := rfl
private theorem s_67 : checkTerras10BitTree 25 11 65536 1073777903 531441 8707421924 = true := rfl
private theorem s_68 : checkTerras10BitTree 25 10 131072 1073761519 4782969 39182800787 = true := rfl
private theorem s_69 : checkTerras10BitTree 25 10 131072 1073827055 1594323 13061730757 = true := rfl
private theorem s_70 : checkTerras10BitTree 25 11 65536 1073794287 531441 8707554784 = true := rfl
private theorem s_71 : checkTerras10BitTree 25 10 131072 1073753327 1594323 13060833950 = true := rfl
private theorem s_72 : checkTerras10BitTree 25 10 131072 1073818863 4782969 39184893335 = true := rfl
private theorem s_73 : checkTerras10BitTree 25 9 262144 1073786095 14348907 58775546389 = true := rfl
private theorem s_74 : checkTerras10BitTree 25 9 262144 1073917167 43046721 176348162528 = true := rfl
private theorem s_75 : checkTerras10BitTree 25 10 131072 1073851631 4782969 39186089077 = true := rfl
private theorem s_76 : checkTerras10BitTree 25 10 131072 1073769711 4782969 39183099722 = true := rfl
private theorem s_77 : checkTerras10BitTree 25 10 131072 1073835247 1594323 13061830402 = true := rfl
private theorem s_78 : checkTerras10BitTree 25 11 65536 1073802479 531441 8707621214 = true := rfl
private theorem s_79 : checkTerras10BitTree 25 10 131072 1073749231 1594323 13060784128 = true := rfl
private theorem s_80 : checkTerras10BitTree 25 10 131072 1073814767 4782969 39184743869 = true := rfl
private theorem s_81 : checkTerras10BitTree 25 11 65536 1073781999 531441 8707455139 = true := rfl
private theorem s_82 : checkTerras10BitTree 25 11 65536 1073765615 531441 8707322279 = true := rfl
private theorem s_83 : checkTerras10BitTree 25 11 65536 1073798383 177147 2902529333 = true := rfl
private theorem s_84 : checkTerras10BitTree 25 12 32768 1073757423 59049 1934945744 = true := rfl
private theorem s_85 : checkTerras10BitTree 25 11 65536 1073773807 177147 2902462903 = true := rfl
private theorem s_86 : checkTerras10BitTree 25 11 65536 1073806575 531441 8707654430 = true := rfl
private theorem s_87 : checkTerras10BitTree 25 11 65536 1073742575 531441 8707135445 = true := rfl
private theorem s_88 : checkTerras10BitTree 25 11 65536 1073775343 177147 2902467055 = true := rfl
private theorem s_89 : checkTerras10BitTree 25 12 32768 1073758959 59049 1934948512 = true := rfl
private theorem s_90 : checkTerras10BitTree 25 10 131072 1073750767 1594323 13060802812 = true := rfl
private theorem s_91 : checkTerras10BitTree 25 10 131072 1073816303 4782969 39184799921 = true := rfl
private theorem s_92 : checkTerras10BitTree 25 11 65536 1073783535 531441 8707467595 = true := rfl
private theorem s_93 : checkTerras10BitTree 25 11 65536 1073767151 531441 8707334735 = true := rfl
private theorem s_94 : checkTerras10BitTree 25 11 65536 1073799919 177147 2902533485 = true := rfl
private theorem s_95 : checkTerras10BitTree 25 11 65536 1073746671 177147 2902389553 = true := rfl
private theorem s_96 : checkTerras10BitTree 25 11 65536 1073779439 531441 8707434380 = true := rfl
private theorem s_97 : checkTerras10BitTree 25 10 131072 1073763055 4782969 39182856839 = true := rfl
private theorem s_98 : checkTerras10BitTree 25 10 131072 1073828591 1594323 13061749441 = true := rfl
private theorem s_99 : checkTerras10BitTree 25 11 65536 1073795823 531441 8707567240 = true := rfl
private theorem s_100 : checkTerras10BitTree 25 10 131072 1073754863 1594323 13060852634 = true := rfl
private theorem s_101 : checkTerras10BitTree 25 10 131072 1073820399 4782969 39184949387 = true := rfl
private theorem s_102 : checkTerras10BitTree 25 9 262144 1073787631 14348907 58775630467 = true := rfl
private theorem s_103 : checkTerras10BitTree 25 9 262144 1073918703 43046721 176348414762 = true := rfl
private theorem s_104 : checkTerras10BitTree 25 10 131072 1073853167 4782969 39186145129 = true := rfl
private theorem s_105 : checkTerras10BitTree 25 10 131072 1073771247 4782969 39183155774 = true := rfl
private theorem s_106 : checkTerras10BitTree 25 10 131072 1073836783 1594323 13061849086 = true := rfl
private theorem s_107 : checkTerras10BitTree 25 11 65536 1073804015 531441 8707633670 = true := rfl
private theorem s_108 : checkTerras10BitTree 25 13 16384 1073744623 19683 1289948452 = true := rfl
private theorem s_109 : checkTerras10BitTree 25 11 65536 1073752815 177147 2902406161 = true := rfl
private theorem s_110 : checkTerras10BitTree 25 11 65536 1073785583 531441 8707484204 = true := rfl
private theorem s_111 : checkTerras10BitTree 25 12 32768 1073769199 59049 1934966965 = true := rfl
private theorem s_112 : checkTerras10BitTree 25 11 65536 1073748719 177147 2902395089 = true := rfl
private theorem s_113 : checkTerras10BitTree 25 11 65536 1073781487 531441 8707450988 = true := rfl
private theorem s_114 : checkTerras10BitTree 25 10 131072 1073765103 4782969 39182931575 = true := rfl
private theorem s_115 : checkTerras10BitTree 25 10 131072 1073830639 1594323 13061774353 = true := rfl
private theorem s_116 : checkTerras10BitTree 25 11 65536 1073797871 531441 8707583848 = true := rfl
private theorem s_117 : checkTerras10BitTree 25 11 65536 1073756911 531441 8707251698 = true := rfl
private theorem s_118 : checkTerras10BitTree 25 11 65536 1073789679 177147 2902505806 = true := rfl
private theorem s_119 : checkTerras10BitTree 25 12 32768 1073773295 59049 1934974346 = true := rfl
private theorem s_120 : checkTerras10BitTree 25 13 16384 1073743599 19683 1289947222 = true := rfl
private theorem s_121 : checkTerras10BitTree 25 11 65536 1073751791 531441 8707210181 = true := rfl
private theorem s_122 : checkTerras10BitTree 25 11 65536 1073784559 177147 2902491967 = true := rfl
private theorem s_123 : checkTerras10BitTree 25 12 32768 1073768175 59049 1934965120 = true := rfl
private theorem s_124 : checkTerras10BitTree 25 11 65536 1073745647 531441 8707160357 = true := rfl
private theorem s_125 : checkTerras10BitTree 25 11 65536 1073778415 177147 2902475359 = true := rfl
private theorem s_126 : checkTerras10BitTree 25 12 32768 1073762031 59049 1934954048 = true := rfl
private theorem s_127 : checkTerras10BitTree 25 10 131072 1073753839 1594323 13060840180 = true := rfl
private theorem s_128 : checkTerras10BitTree 25 10 131072 1073819375 4782969 39184912025 = true := rfl
private theorem s_129 : checkTerras10BitTree 25 11 65536 1073786607 531441 8707492507 = true := rfl
private theorem s_130 : checkTerras10BitTree 25 11 65536 1073770223 531441 8707359647 = true := rfl
private theorem s_131 : checkTerras10BitTree 25 11 65536 1073802991 177147 2902541789 = true := rfl
private theorem s_132 : checkTerras10BitTree 25 13 16384 1073749743 19683 1289954603 = true := rfl
private theorem s_133 : checkTerras10BitTree 25 12 32768 1073757935 59049 1934946667 = true := rfl
private theorem s_134 : checkTerras10BitTree 25 11 65536 1073774319 531441 8707392863 = true := rfl
private theorem s_135 : checkTerras10BitTree 25 11 65536 1073807087 177147 2902552861 = true := rfl
private theorem s_136 : checkTerras10BitTree 25 12 32768 1073741915 59049 1934917799 = true := rfl
private theorem s_137 : checkTerras10BitTree 25 11 65536 1073758299 531441 8707262957 = true := rfl
private theorem s_138 : checkTerras10BitTree 25 11 65536 1073791067 177147 2902509559 = true := rfl
private theorem s_139 : checkTerras10BitTree 25 11 65536 1073750107 177147 2902398842 = true := rfl
private theorem s_140 : checkTerras10BitTree 25 11 65536 1073782875 531441 8707462247 = true := rfl
private theorem s_141 : checkTerras10BitTree 25 10 131072 1073766491 1594323 13060994080 = true := rfl
private theorem s_142 : checkTerras10BitTree 25 10 131072 1073832027 4782969 39185373725 = true := rfl
private theorem s_143 : checkTerras10BitTree 25 11 65536 1073799259 531441 8707595107 = true := rfl
private theorem s_144 : checkTerras10BitTree 25 13 16384 1073746011 19683 1289950120 = true := rfl
private theorem s_145 : checkTerras10BitTree 25 11 65536 1073754203 177147 2902409914 = true := rfl
private theorem s_146 : checkTerras10BitTree 25 11 65536 1073786971 531441 8707495463 = true := rfl
private theorem s_147 : checkTerras10BitTree 25 12 32768 1073770587 59049 1934969467 = true := rfl
private theorem s_148 : checkTerras10BitTree 25 11 65536 1073743963 531441 8707146704 = true := rfl
private theorem s_149 : checkTerras10BitTree 25 11 65536 1073776731 177147 2902470808 = true := rfl
private theorem s_150 : checkTerras10BitTree 25 12 32768 1073760347 59049 1934951014 = true := rfl
private theorem s_151 : checkTerras10BitTree 25 10 131072 1073752155 4782969 39182459102 = true := rfl
private theorem s_152 : checkTerras10BitTree 25 10 131072 1073817691 1594323 13061616862 = true := rfl
private theorem s_153 : checkTerras10BitTree 25 11 65536 1073784923 531441 8707478854 = true := rfl
private theorem s_154 : checkTerras10BitTree 25 11 65536 1073768539 531441 8707345994 = true := rfl
private theorem s_155 : checkTerras10BitTree 25 11 65536 1073801307 177147 2902537238 = true := rfl
private theorem s_156 : checkTerras10BitTree 25 11 65536 1073748059 177147 2902393306 = true := rfl
private theorem s_157 : checkTerras10BitTree 25 11 65536 1073780827 531441 8707445639 = true := rfl
private theorem s_158 : checkTerras10BitTree 25 10 131072 1073764443 1594323 13060969168 = true := rfl
private theorem s_159 : checkTerras10BitTree 25 10 131072 1073829979 4782969 39185298989 = true := rfl
private theorem s_160 : checkTerras10BitTree 25 11 65536 1073797211 531441 8707578499 = true := rfl
private theorem s_161 : checkTerras10BitTree 25 10 131072 1073756251 4782969 39182608568 = true := rfl
private theorem s_162 : checkTerras10BitTree 25 10 131072 1073821787 1594323 13061666684 = true := rfl
private theorem s_163 : checkTerras10BitTree 25 10 131072 1073789019 4782969 39183804310 = true := rfl
private theorem s_164 : checkTerras10BitTree 25 9 262144 1073854555 14348907 58779293692 = true := rfl
private theorem s_165 : checkTerras10BitTree 25 9 262144 1073985627 43046721 176359404437 = true := rfl
private theorem s_166 : checkTerras10BitTree 25 10 131072 1073772635 1594323 13061068813 = true := rfl
private theorem s_167 : checkTerras10BitTree 25 10 131072 1073838171 4782969 39185597924 = true := rfl
private theorem s_168 : checkTerras10BitTree 25 11 65536 1073805403 531441 8707644929 = true := rfl
private theorem s_169 : checkTerras10BitTree 25 11 65536 1073742939 177147 2902379467 = true := rfl
private theorem s_170 : checkTerras10BitTree 25 11 65536 1073775707 531441 8707404122 = true := rfl
private theorem s_171 : checkTerras10BitTree 25 12 32768 1073759323 59049 1934949169 = true := rfl
private theorem s_172 : checkTerras10BitTree 25 13 16384 1073751131 19683 1289956271 = true := rfl
private theorem s_173 : checkTerras10BitTree 25 11 65536 1073747035 531441 8707171616 = true := rfl
private theorem s_174 : checkTerras10BitTree 25 11 65536 1073779803 177147 2902479112 = true := rfl
private theorem s_175 : checkTerras10BitTree 25 12 32768 1073763419 59049 1934956550 = true := rfl
private theorem s_176 : checkTerras10BitTree 25 10 131072 1073755227 4782969 39182571206 = true := rfl
private theorem s_177 : checkTerras10BitTree 25 10 131072 1073820763 1594323 13061654230 = true := rfl
private theorem s_178 : checkTerras10BitTree 25 11 65536 1073787995 531441 8707503766 = true := rfl
private theorem s_179 : checkTerras10BitTree 25 11 65536 1073771611 531441 8707370906 = true := rfl
private theorem s_180 : checkTerras10BitTree 25 11 65536 1073804379 177147 2902545542 = true := rfl
private theorem s_181 : checkTerras10BitTree 25 13 16384 1073744987 19683 1289948890 = true := rfl
private theorem s_182 : checkTerras10BitTree 25 11 65536 1073753179 531441 8707221440 = true := rfl
private theorem s_183 : checkTerras10BitTree 25 11 65536 1073785947 177147 2902495720 = true := rfl
private theorem s_184 : checkTerras10BitTree 25 12 32768 1073769563 59049 1934967622 = true := rfl
private theorem s_185 : checkTerras10BitTree 25 12 32768 1073742427 59049 1934918722 = true := rfl
private theorem s_186 : checkTerras10BitTree 25 11 65536 1073758811 177147 2902422370 = true := rfl
private theorem s_187 : checkTerras10BitTree 25 11 65536 1073791579 531441 8707532831 = true := rfl
private theorem s_188 : checkTerras10BitTree 25 13 16384 1073750619 19683 1289955656 = true := rfl
private theorem s_189 : checkTerras10BitTree 25 12 32768 1073746523 59049 1934926103 = true := rfl
private theorem s_190 : checkTerras10BitTree 25 11 65536 1073762907 531441 8707300325 = true := rfl
private theorem s_191 : checkTerras10BitTree 25 11 65536 1073795675 177147 2902522015 = true := rfl
private theorem s_192 : checkTerras10BitTree 25 11 65536 1073754715 177147 2902411298 = true := rfl
private theorem s_193 : checkTerras10BitTree 25 11 65536 1073787483 531441 8707499615 = true := rfl
private theorem s_194 : checkTerras10BitTree 25 10 131072 1073771099 1594323 13061050132 = true := rfl
private theorem s_195 : checkTerras10BitTree 25 10 131072 1073836635 4782969 39185541881 = true := rfl
private theorem s_196 : checkTerras10BitTree 25 11 65536 1073803867 531441 8707632475 = true := rfl
private theorem s_197 : checkTerras10BitTree 25 13 16384 1073744475 19683 1289948275 = true := rfl
private theorem s_198 : checkTerras10BitTree 25 12 32768 1073752667 59049 1934937175 = true := rfl
private theorem s_199 : checkTerras10BitTree 25 11 65536 1073769051 531441 8707350149 = true := rfl
private theorem s_200 : checkTerras10BitTree 25 11 65536 1073801819 177147 2902538623 = true := rfl
private theorem s_201 : checkTerras10BitTree 25 13 16384 1073743451 19683 1289947045 = true := rfl
private theorem s_202 : checkTerras10BitTree 25 12 32768 1073751643 59049 1934935330 = true := rfl
private theorem s_203 : checkTerras10BitTree 25 11 65536 1073768027 177147 2902447282 = true := rfl
private theorem s_204 : checkTerras10BitTree 25 11 65536 1073800795 531441 8707607567 = true := rfl
private theorem s_205 : checkTerras10BitTree 25 12 32768 1073742683 59049 1934919184 = true := rfl
private theorem s_206 : checkTerras10BitTree 25 11 65536 1073759067 177147 2902423063 = true := rfl
private theorem s_207 : checkTerras10BitTree 25 11 65536 1073791835 531441 8707534910 = true := rfl
private theorem s_208 : checkTerras10BitTree 25 13 16384 1073750875 19683 1289955964 = true := rfl
private theorem s_209 : checkTerras10BitTree 25 12 32768 1073743707 59049 1934921029 = true := rfl
private theorem s_210 : checkTerras10BitTree 25 11 65536 1073760091 531441 8707277492 = true := rfl
private theorem s_211 : checkTerras10BitTree 25 11 65536 1073792859 177147 2902514404 = true := rfl
private theorem s_212 : checkTerras10BitTree 25 13 16384 1073751899 19683 1289957194 = true := rfl
private theorem s_213 : checkTerras10BitTree 25 11 65536 1073745755 177147 2902387079 = true := rfl
private theorem s_214 : checkTerras10BitTree 25 11 65536 1073778523 531441 8707426958 = true := rfl
private theorem s_215 : checkTerras10BitTree 25 10 131072 1073762139 4782969 39182823440 = true := rfl
private theorem s_216 : checkTerras10BitTree 25 10 131072 1073827675 1594323 13061738308 = true := rfl
private theorem s_217 : checkTerras10BitTree 25 11 65536 1073794907 531441 8707559818 = true := rfl
private theorem s_218 : checkTerras10BitTree 25 11 65536 1073753947 531441 8707227668 = true := rfl
private theorem s_219 : checkTerras10BitTree 25 11 65536 1073786715 177147 2902497796 = true := rfl
private theorem s_220 : checkTerras10BitTree 25 12 32768 1073770331 59049 1934969006 = true := rfl
private theorem s_221 : checkTerras10BitTree 25 11 65536 1073749851 177147 2902398151 = true := rfl
private theorem s_222 : checkTerras10BitTree 25 11 65536 1073782619 531441 8707460174 = true := rfl
private theorem s_223 : checkTerras10BitTree 25 12 32768 1073766235 59049 1934961625 = true := rfl
private theorem s_224 : checkTerras10BitTree 25 13 16384 1073758043 19683 1289964575 = true := rfl

/-- Pure-kernel Terras-10 branch certificate (`rem = 18`, `1329853` `T10` steps). -/
theorem w30_br_2519 : checkTerras10BitTree 25 18 512 1073742063 6561 13759417349 = true :=
  (checkTerras10BitTree_step_odd 25 17 512 1073742063 6561 13759417349 rfl (checkTerras10BitTree_step_even 25 16 1024 1073742063 19683 20639126024 rfl (checkTerras10BitTree_step_even 25 15 2048 1073742063 19683 10319563012 rfl (checkTerras10BitTree_step_even 25 14 4096 1073742063 19683 5159781506 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073742063 19683 2579890753 rfl (checkTerras10BitTree_step_even 25 12 16384 1073742063 59049 3869836130 rfl s_0 (checkTerras10BitTree_step_odd 25 11 32768 1073758447 177147 5804842769 rfl s_1 s_2)) s_3) (checkTerras10BitTree_step_even 25 13 8192 1073746159 59049 7739701784 rfl (checkTerras10BitTree_step_even 25 12 16384 1073746159 59049 3869850892 rfl s_4 (checkTerras10BitTree_step_even 25 11 32768 1073762543 177147 5804864912 rfl s_5 s_6)) (checkTerras10BitTree_step_even 25 12 16384 1073754351 177147 11609641250 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073754351 177147 5804820625 rfl s_7 s_8) (checkTerras10BitTree_step_even 25 11 32768 1073770735 531441 17414727596 rfl s_9 (checkTerras10BitTree_step_even 25 10 65536 1073803503 1594323 26122888556 rfl s_10 s_11))))) (checkTerras10BitTree_step_odd 25 14 4096 1073744111 59049 15479374043 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073744111 177147 23219061065 rfl (checkTerras10BitTree_step_even 25 12 16384 1073744111 531441 34828591598 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073744111 531441 17414295799 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073744111 1594323 26121443699 rfl s_12 s_13) s_14) (checkTerras10BitTree_step_odd 25 11 32768 1073760495 1594323 52243684559 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073760495 4782969 78365526839 rfl (checkTerras10BitTree_step_odd 25 9 131072 1073760495 14348907 117548290259 rfl s_15 s_16) s_17) (checkTerras10BitTree_step_odd 25 10 65536 1073793263 1594323 26122639441 rfl s_18 s_19))) (checkTerras10BitTree_step_even 25 12 16384 1073752303 177147 11609619106 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073752303 177147 5804809553 rfl s_20 s_21) (checkTerras10BitTree_step_even 25 11 32768 1073768687 531441 17414694380 rfl s_22 (checkTerras10BitTree_step_even 25 10 65536 1073801455 1594323 26122838732 rfl s_23 s_24)))) (checkTerras10BitTree_step_even 25 13 8192 1073748207 59049 7739716546 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073748207 59049 3869858273 rfl (checkTerras10BitTree_step_even 25 11 32768 1073748207 177147 5804787410 rfl s_25 s_26) s_27) (checkTerras10BitTree_step_odd 25 12 16384 1073756399 177147 11609663393 rfl (checkTerras10BitTree_step_even 25 11 32768 1073756399 531441 17414495090 rfl s_28 (checkTerras10BitTree_step_odd 25 10 65536 1073789167 1594323 26122539797 rfl s_29 s_30)) (checkTerras10BitTree_step_even 25 11 32768 1073772783 177147 5804920270 rfl s_31 s_32))))) (checkTerras10BitTree_step_odd 25 15 2048 1073743087 59049 30958718561 rfl (checkTerras10BitTree_step_even 25 14 4096 1073743087 177147 46438077842 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073743087 177147 23219038921 rfl (checkTerras10BitTree_step_even 25 12 16384 1073743087 531441 34828558382 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073743087 531441 17414279191 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073743087 1594323 26121418787 rfl s_33 s_34) s_35) (checkTerras10BitTree_step_odd 25 11 32768 1073759471 1594323 52243634735 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073759471 4782969 78365452103 rfl (checkTerras10BitTree_step_odd 25 9 131072 1073759471 14348907 117548178155 rfl s_36 s_37) s_38) (checkTerras10BitTree_step_odd 25 10 65536 1073792239 1594323 26122614529 rfl s_39 s_40))) (checkTerras10BitTree_step_even 25 12 16384 1073751279 177147 11609608034 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073751279 177147 5804804017 rfl s_41 s_42) (checkTerras10BitTree_step_even 25 11 32768 1073767663 531441 17414677772 rfl s_43 (checkTerras10BitTree_step_even 25 10 65536 1073800431 1594323 26122813820 rfl s_44 s_45)))) (checkTerras10BitTree_step_even 25 13 8192 1073747183 531441 69657382484 rfl (checkTerras10BitTree_step_even 25 12 16384 1073747183 531441 34828691242 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073747183 531441 17414345621 rfl (checkTerras10BitTree_step_even 25 10 65536 1073747183 1594323 26121518432 rfl s_46 s_47) s_48) (checkTerras10BitTree_step_odd 25 11 32768 1073763567 1594323 52243834025 rfl (checkTerras10BitTree_step_even 25 10 65536 1073763567 4782969 78365751038 rfl s_49 (checkTerras10BitTree_step_odd 25 9 131072 1073829103 14348907 117555801011 rfl s_50 s_51)) (checkTerras10BitTree_step_even 25 10 65536 1073796335 1594323 26122714174 rfl s_52 s_53))) (checkTerras10BitTree_step_even 25 12 16384 1073755375 1594323 104486870888 rfl (checkTerras10BitTree_step_even 25 11 32768 1073755375 1594323 52243435444 rfl (checkTerras10BitTree_step_even 25 10 65536 1073755375 1594323 26121717722 rfl s_54 s_55) (checkTerras10BitTree_step_odd 25 10 65536 1073788143 4782969 78367544651 rfl (checkTerras10BitTree_step_odd 25 9 131072 1073788143 14348907 117551316977 rfl s_56 s_57) s_58)) (checkTerras10BitTree_step_odd 25 11 32768 1073771759 4782969 156732697817 rfl (checkTerras10BitTree_step_even 25 10 65536 1073771759 14348907 235099046726 rfl (checkTerras10BitTree_step_odd 25 9 131072 1073771759 14348907 117549523363 rfl s_59 s_60) (checkTerras10BitTree_step_even 25 9 131072 1073837295 43046721 352670093450 rfl s_61 s_62)) (checkTerras10BitTree_step_odd 25 10 65536 1073804527 4782969 78368740393 rfl (checkTerras10BitTree_step_even 25 9 131072 1073804527 14348907 117553110590 rfl s_63 s_64) s_65))))) (checkTerras10BitTree_step_odd 25 14 4096 1073745135 59049 15479388805 rfl (checkTerras10BitTree_step_even 25 13 8192 1073745135 177147 23219083208 rfl (checkTerras10BitTree_step_even 25 12 16384 1073745135 177147 11609541604 rfl (checkTerras10BitTree_step_even 25 11 32768 1073745135 177147 5804770802 rfl s_66 s_67) (checkTerras10BitTree_step_odd 25 11 32768 1073761519 531441 17414578127 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073761519 1594323 26121867191 rfl s_68 s_69) s_70)) (checkTerras10BitTree_step_odd 25 12 16384 1073753327 531441 34828890533 rfl (checkTerras10BitTree_step_even 25 11 32768 1073753327 1594323 52243335800 rfl (checkTerras10BitTree_step_even 25 10 65536 1073753327 1594323 26121667900 rfl s_71 s_72) (checkTerras10BitTree_step_odd 25 10 65536 1073786095 4782969 78367395185 rfl (checkTerras10BitTree_step_even 25 9 131072 1073786095 14348907 117551092778 rfl s_73 s_74) s_75)) (checkTerras10BitTree_step_odd 25 11 32768 1073769711 531441 17414710987 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073769711 1594323 26122066481 rfl s_76 s_77) s_78))) (checkTerras10BitTree_step_odd 25 13 8192 1073749231 59049 7739723927 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073749231 177147 11609585891 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073749231 531441 17414378837 rfl (checkTerras10BitTree_step_even 25 10 65536 1073749231 1594323 26121568256 rfl s_79 s_80) s_81) (checkTerras10BitTree_step_odd 25 11 32768 1073765615 177147 5804881519 rfl s_82 s_83)) (checkTerras10BitTree_step_even 25 12 16384 1073757423 59049 3869891488 rfl s_84 (checkTerras10BitTree_step_even 25 11 32768 1073773807 177147 5804925806 rfl s_85 s_86)))))) (checkTerras10BitTree_step_odd 25 16 1024 1073742575 6561 6879711955 rfl (checkTerras10BitTree_step_odd 25 15 2048 1073742575 19683 10319567933 rfl (checkTerras10BitTree_step_even 25 14 4096 1073742575 59049 15479351900 rfl (checkTerras10BitTree_step_even 25 13 8192 1073742575 59049 7739675950 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073742575 59049 3869837975 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073742575 177147 5804756963 rfl s_87 s_88) s_89) (checkTerras10BitTree_step_odd 25 12 16384 1073750767 177147 11609602499 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073750767 531441 17414403749 rfl (checkTerras10BitTree_step_even 25 10 65536 1073750767 1594323 26121605624 rfl s_90 s_91) s_92) (checkTerras10BitTree_step_odd 25 11 32768 1073767151 177147 5804889823 rfl s_93 s_94))) (checkTerras10BitTree_step_even 25 13 8192 1073746671 177147 23219116424 rfl (checkTerras10BitTree_step_even 25 12 16384 1073746671 177147 11609558212 rfl (checkTerras10BitTree_step_even 25 11 32768 1073746671 177147 5804779106 rfl s_95 s_96) (checkTerras10BitTree_step_odd 25 11 32768 1073763055 531441 17414603039 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073763055 1594323 26121904559 rfl s_97 s_98) s_99)) (checkTerras10BitTree_step_odd 25 12 16384 1073754863 531441 34828940357 rfl (checkTerras10BitTree_step_even 25 11 32768 1073754863 1594323 52243410536 rfl (checkTerras10BitTree_step_even 25 10 65536 1073754863 1594323 26121705268 rfl s_100 s_101) (checkTerras10BitTree_step_odd 25 10 65536 1073787631 4782969 78367507289 rfl (checkTerras10BitTree_step_even 25 9 131072 1073787631 14348907 117551260934 rfl s_102 s_103) s_104)) (checkTerras10BitTree_step_odd 25 11 32768 1073771247 531441 17414735899 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073771247 1594323 26122103849 rfl s_105 s_106) s_107)))) (checkTerras10BitTree_step_even 25 14 4096 1073744623 19683 5159793808 rfl (checkTerras10BitTree_step_even 25 13 8192 1073744623 19683 2579896904 rfl s_108 (checkTerras10BitTree_step_odd 25 12 16384 1073752815 59049 3869874881 rfl (checkTerras10BitTree_step_even 25 11 32768 1073752815 177147 5804812322 rfl s_109 s_110) s_111)) (checkTerras10BitTree_step_odd 25 13 8192 1073748719 59049 7739720237 rfl (checkTerras10BitTree_step_even 25 12 16384 1073748719 177147 11609580356 rfl (checkTerras10BitTree_step_even 25 11 32768 1073748719 177147 5804790178 rfl s_112 s_113) (checkTerras10BitTree_step_odd 25 11 32768 1073765103 531441 17414636255 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073765103 1594323 26121954383 rfl s_114 s_115) s_116)) (checkTerras10BitTree_step_odd 25 12 16384 1073756911 59049 3869889643 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073756911 177147 5804834465 rfl s_117 s_118) s_119)))) (checkTerras10BitTree_step_even 25 15 2048 1073743599 6561 3439859258 rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 1073743599 6561 1719929629 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 1073743599 19683 2579894444 rfl s_120 (checkTerras10BitTree_step_odd 25 12 16384 1073751791 59049 3869871191 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073751791 177147 5804806787 rfl s_121 s_122) s_123))) (checkTerras10BitTree_step_odd 25 14 4096 1073745647 19683 5159798729 rfl (checkTerras10BitTree_step_even 25 13 8192 1073745647 59049 7739698094 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073745647 59049 3869849047 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073745647 177147 5804773571 rfl s_124 s_125) s_126) (checkTerras10BitTree_step_odd 25 12 16384 1073753839 177147 11609635715 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073753839 531441 17414453573 rfl (checkTerras10BitTree_step_even 25 10 65536 1073753839 1594323 26121680360 rfl s_127 s_128) s_129) (checkTerras10BitTree_step_odd 25 11 32768 1073770223 177147 5804906431 rfl s_130 s_131))) (checkTerras10BitTree_step_even 25 13 8192 1073749743 19683 2579909206 rfl s_132 (checkTerras10BitTree_step_even 25 12 16384 1073757935 59049 3869893334 rfl s_133 (checkTerras10BitTree_step_odd 25 11 32768 1073774319 177147 5804928575 rfl s_134 s_135)))))))

/-- Pure-kernel Terras-10 branch certificate (`rem = 20`, `772564` `T10` steps). -/
theorem w30_br_606 : checkTerras10BitTree 25 20 128 1073741915 243 2038431919 = true :=
  (checkTerras10BitTree_step_odd_prune 25 19 128 1073741915 243 2038431919 rfl rfl rfl (checkTerras10BitTree_step_odd 25 18 256 1073741915 729 3057647879 rfl (checkTerras10BitTree_step_odd 25 17 512 1073741915 2187 4586471819 rfl (checkTerras10BitTree_step_odd 25 16 1024 1073741915 6561 6879707729 rfl (checkTerras10BitTree_step_even 25 15 2048 1073741915 19683 10319561594 rfl (checkTerras10BitTree_step_odd 25 14 4096 1073741915 19683 5159780797 rfl (checkTerras10BitTree_step_even 25 13 8192 1073741915 59049 7739671196 rfl (checkTerras10BitTree_step_even 25 12 16384 1073741915 59049 3869835598 rfl s_136 (checkTerras10BitTree_step_odd 25 11 32768 1073758299 177147 5804841971 rfl s_137 s_138)) (checkTerras10BitTree_step_even 25 12 16384 1073750107 177147 11609595368 rfl (checkTerras10BitTree_step_even 25 11 32768 1073750107 177147 5804797684 rfl s_139 s_140) (checkTerras10BitTree_step_odd 25 11 32768 1073766491 531441 17414658773 rfl (checkTerras10BitTree_step_even 25 10 65536 1073766491 1594323 26121988160 rfl s_141 s_142) s_143))) (checkTerras10BitTree_step_even 25 13 8192 1073746011 19683 2579900240 rfl s_144 (checkTerras10BitTree_step_odd 25 12 16384 1073754203 59049 3869879885 rfl (checkTerras10BitTree_step_even 25 11 32768 1073754203 177147 5804819828 rfl s_145 s_146) s_147))) (checkTerras10BitTree_step_even 25 14 4096 1073743963 59049 15479371916 rfl (checkTerras10BitTree_step_even 25 13 8192 1073743963 59049 7739685958 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073743963 59049 3869842979 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073743963 177147 5804764469 rfl s_148 s_149) s_150) (checkTerras10BitTree_step_odd 25 12 16384 1073752155 177147 11609617511 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073752155 531441 17414426267 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073752155 1594323 26121639401 rfl s_151 s_152) s_153) (checkTerras10BitTree_step_odd 25 11 32768 1073768539 177147 5804897329 rfl s_154 s_155))) (checkTerras10BitTree_step_even 25 13 8192 1073748059 177147 23219146448 rfl (checkTerras10BitTree_step_even 25 12 16384 1073748059 177147 11609573224 rfl (checkTerras10BitTree_step_even 25 11 32768 1073748059 177147 5804786612 rfl s_156 s_157) (checkTerras10BitTree_step_odd 25 11 32768 1073764443 531441 17414625557 rfl (checkTerras10BitTree_step_even 25 10 65536 1073764443 1594323 26121938336 rfl s_158 s_159) s_160)) (checkTerras10BitTree_step_odd 25 12 16384 1073756251 531441 34828985393 rfl (checkTerras10BitTree_step_even 25 11 32768 1073756251 1594323 52243478090 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073756251 1594323 26121739045 rfl s_161 s_162) (checkTerras10BitTree_step_even 25 10 65536 1073789019 4782969 78367608620 rfl s_163 (checkTerras10BitTree_step_even 25 9 131072 1073854555 14348907 117558587384 rfl s_164 s_165))) (checkTerras10BitTree_step_odd 25 11 32768 1073772635 531441 17414758417 rfl (checkTerras10BitTree_step_even 25 10 65536 1073772635 1594323 26122137626 rfl s_166 s_167) s_168))))) (checkTerras10BitTree_step_odd 25 15 2048 1073742939 6561 3439857145 rfl (checkTerras10BitTree_step_even 25 14 4096 1073742939 19683 5159785718 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073742939 19683 2579892859 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073742939 59049 3869839289 rfl (checkTerras10BitTree_step_even 25 11 32768 1073742939 177147 5804758934 rfl s_169 s_170) s_171) s_172) (checkTerras10BitTree_step_even 25 13 8192 1073747035 59049 7739708102 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073747035 59049 3869854051 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073747035 177147 5804781077 rfl s_173 s_174) s_175) (checkTerras10BitTree_step_odd 25 12 16384 1073755227 177147 11609650727 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073755227 531441 17414476091 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073755227 1594323 26121714137 rfl s_176 s_177) s_178) (checkTerras10BitTree_step_odd 25 11 32768 1073771611 177147 5804913937 rfl s_179 s_180)))) (checkTerras10BitTree_step_odd_prune 25 14 4096 1073744987 6561 1719931853 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 1073744987 19683 2579897780 rfl s_181 (checkTerras10BitTree_step_odd 25 12 16384 1073753179 59049 3869876195 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073753179 177147 5804814293 rfl s_182 s_183) s_184))))) (checkTerras10BitTree_step_odd 25 16 1024 1073742427 2187 2293237003 rfl (checkTerras10BitTree_step_odd 25 15 2048 1073742427 6561 3439855505 rfl (checkTerras10BitTree_step_even 25 14 4096 1073742427 19683 5159783258 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073742427 19683 2579891629 rfl (checkTerras10BitTree_step_even 25 12 16384 1073742427 59049 3869837444 rfl s_185 (checkTerras10BitTree_step_even 25 11 32768 1073758811 177147 5804844740 rfl s_186 s_187)) s_188) (checkTerras10BitTree_step_even 25 13 8192 1073746523 59049 7739704412 rfl (checkTerras10BitTree_step_even 25 12 16384 1073746523 59049 3869852206 rfl s_189 (checkTerras10BitTree_step_odd 25 11 32768 1073762907 177147 5804866883 rfl s_190 s_191)) (checkTerras10BitTree_step_even 25 12 16384 1073754715 177147 11609645192 rfl (checkTerras10BitTree_step_even 25 11 32768 1073754715 177147 5804822596 rfl s_192 s_193) (checkTerras10BitTree_step_odd 25 11 32768 1073771099 531441 17414733509 rfl (checkTerras10BitTree_step_even 25 10 65536 1073771099 1594323 26122100264 rfl s_194 s_195) s_196)))) (checkTerras10BitTree_step_odd_prune 25 14 4096 1073744475 6561 1719931033 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 1073744475 19683 2579896550 rfl s_197 (checkTerras10BitTree_step_even 25 12 16384 1073752667 59049 3869874350 rfl s_198 (checkTerras10BitTree_step_odd 25 11 32768 1073769051 177147 5804900099 rfl s_199 s_200))))) (checkTerras10BitTree_step_odd_prune 25 15 2048 1073743451 2187 1146619595 rfl rfl rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 1073743451 6561 1719929393 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 1073743451 19683 2579894090 rfl s_201 (checkTerras10BitTree_step_even 25 12 16384 1073751643 59049 3869870660 rfl s_202 (checkTerras10BitTree_step_even 25 11 32768 1073768027 177147 5804894564 rfl s_203 s_204))))))) (checkTerras10BitTree_step_even_prune 25 17 512 1073742171 729 1528824304 rfl rfl rfl (checkTerras10BitTree_step_even 25 16 1024 1073742683 2187 2293237550 rfl (checkTerras10BitTree_step_odd_prune 25 15 2048 1073742683 2187 1146618775 rfl rfl rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 1073742683 6561 1719928163 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 1073742683 19683 2579892245 rfl (checkTerras10BitTree_step_even 25 12 16384 1073742683 59049 3869838368 rfl s_205 (checkTerras10BitTree_step_even 25 11 32768 1073759067 177147 5804846126 rfl s_206 s_207)) s_208))) (checkTerras10BitTree_step_even 25 15 2048 1073743707 6561 3439859606 rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 1073743707 6561 1719929803 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 1073743707 19683 2579894705 rfl (checkTerras10BitTree_step_even 25 12 16384 1073743707 59049 3869842058 rfl s_209 (checkTerras10BitTree_step_odd 25 11 32768 1073760091 177147 5804851661 rfl s_210 s_211)) s_212)) (checkTerras10BitTree_step_odd 25 14 4096 1073745755 19683 5159799251 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073745755 59049 7739698877 rfl (checkTerras10BitTree_step_even 25 12 16384 1073745755 177147 11609548316 rfl (checkTerras10BitTree_step_even 25 11 32768 1073745755 177147 5804774158 rfl s_213 s_214) (checkTerras10BitTree_step_odd 25 11 32768 1073762139 531441 17414588195 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073762139 1594323 26121882293 rfl s_215 s_216) s_217)) (checkTerras10BitTree_step_odd 25 12 16384 1073753947 59049 3869878963 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073753947 177147 5804818445 rfl s_218 s_219) s_220)) (checkTerras10BitTree_step_odd 25 13 8192 1073749851 19683 2579909467 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073749851 59049 3869864201 rfl (checkTerras10BitTree_step_even 25 11 32768 1073749851 177147 5804796302 rfl s_221 s_222) s_223) s_224)))))))

end ValleyTwoPowThirtyOnePartEightZeroPNT

end
