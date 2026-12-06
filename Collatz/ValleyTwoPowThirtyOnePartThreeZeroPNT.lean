module

public import Collatz.BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

/-!
# Valley Floor Terras-10 Slice 3/12 (`base = 1073741824`, `W = 30`)

100% pure-kernel reduction slice (`2` branch theorem(s), `2103232` `T10` steps, `fuel = 25`).
-/

@[expose] public section

open BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

namespace ValleyTwoPowThirtyOnePartThreeZeroPNT

private theorem s_0 : checkTerras10BitTree 25 11 65536 1073742271 531441 8707132979 = true := rfl
private theorem s_1 : checkTerras10BitTree 25 11 65536 1073775039 177147 2902466233 = true := rfl
private theorem s_2 : checkTerras10BitTree 25 12 32768 1073758655 59049 1934947964 = true := rfl
private theorem s_3 : checkTerras10BitTree 25 10 131072 1073750463 1594323 13060799113 = true := rfl
private theorem s_4 : checkTerras10BitTree 25 10 131072 1073815999 4782969 39184788824 = true := rfl
private theorem s_5 : checkTerras10BitTree 25 11 65536 1073783231 531441 8707465129 = true := rfl
private theorem s_6 : checkTerras10BitTree 25 11 65536 1073766847 531441 8707332269 = true := rfl
private theorem s_7 : checkTerras10BitTree 25 11 65536 1073799615 177147 2902532663 = true := rfl
private theorem s_8 : checkTerras10BitTree 25 13 16384 1073746367 19683 1289950547 = true := rfl
private theorem s_9 : checkTerras10BitTree 25 12 32768 1073754559 59049 1934940583 = true := rfl
private theorem s_10 : checkTerras10BitTree 25 11 65536 1073770943 531441 8707365485 = true := rfl
private theorem s_11 : checkTerras10BitTree 25 11 65536 1073803711 177147 2902543735 = true := rfl
private theorem s_12 : checkTerras10BitTree 25 12 32768 1073744319 59049 1934922130 = true := rfl
private theorem s_13 : checkTerras10BitTree 25 11 65536 1073760703 177147 2902427482 = true := rfl
private theorem s_14 : checkTerras10BitTree 25 11 65536 1073793471 531441 8707548167 = true := rfl
private theorem s_15 : checkTerras10BitTree 25 11 65536 1073752511 531441 8707216016 = true := rfl
private theorem s_16 : checkTerras10BitTree 25 11 65536 1073785279 177147 2902493912 = true := rfl
private theorem s_17 : checkTerras10BitTree 25 11 65536 1073768895 531441 8707348876 = true := rfl
private theorem s_18 : checkTerras10BitTree 25 10 131072 1073801663 1594323 13061421895 = true := rfl
private theorem s_19 : checkTerras10BitTree 25 10 131072 1073867199 4782969 39186657170 = true := rfl
private theorem s_20 : checkTerras10BitTree 25 10 131072 1073748415 1594323 13060774201 = true := rfl
private theorem s_21 : checkTerras10BitTree 25 10 131072 1073813951 4782969 39184714088 = true := rfl
private theorem s_22 : checkTerras10BitTree 25 11 65536 1073781183 531441 8707448521 = true := rfl
private theorem s_23 : checkTerras10BitTree 25 11 65536 1073764799 531441 8707315661 = true := rfl
private theorem s_24 : checkTerras10BitTree 25 11 65536 1073797567 177147 2902527127 = true := rfl
private theorem s_25 : checkTerras10BitTree 25 10 131072 1073756607 1594323 13060873846 = true := rfl
private theorem s_26 : checkTerras10BitTree 25 10 131072 1073822143 4782969 39185013023 = true := rfl
private theorem s_27 : checkTerras10BitTree 25 11 65536 1073789375 531441 8707514951 = true := rfl
private theorem s_28 : checkTerras10BitTree 25 10 131072 1073772991 4782969 39183219409 = true := rfl
private theorem s_29 : checkTerras10BitTree 25 9 262144 1073838527 43046721 176335249022 = true := rfl
private theorem s_30 : checkTerras10BitTree 25 9 262144 1073969599 14348907 58785590794 = true := rfl
private theorem s_31 : checkTerras10BitTree 25 10 131072 1073805759 1594323 13061471717 = true := rfl
private theorem s_32 : checkTerras10BitTree 25 10 131072 1073871295 4782969 39186806636 = true := rfl
private theorem s_33 : checkTerras10BitTree 25 10 131072 1073743295 1594323 13060711922 = true := rfl
private theorem s_34 : checkTerras10BitTree 25 10 131072 1073808831 4782969 39184527251 = true := rfl
private theorem s_35 : checkTerras10BitTree 25 9 262144 1073776063 14348907 58774997263 = true := rfl
private theorem s_36 : checkTerras10BitTree 25 9 262144 1073907135 43046721 176346515150 = true := rfl
private theorem s_37 : checkTerras10BitTree 25 10 131072 1073841599 4782969 39185722993 = true := rfl
private theorem s_38 : checkTerras10BitTree 25 10 131072 1073759679 4782969 39182733638 = true := rfl
private theorem s_39 : checkTerras10BitTree 25 10 131072 1073825215 1594323 13061708374 = true := rfl
private theorem s_40 : checkTerras10BitTree 25 11 65536 1073792447 531441 8707539862 = true := rfl
private theorem s_41 : checkTerras10BitTree 25 9 262144 1073751487 43046721 176320956158 = true := rfl
private theorem s_42 : checkTerras10BitTree 25 9 262144 1073882559 14348907 58780826506 = true := rfl
private theorem s_43 : checkTerras10BitTree 25 10 131072 1073817023 4782969 39184826186 = true := rfl
private theorem s_44 : checkTerras10BitTree 25 9 262144 1073784255 129140163 528979010993 = true := rfl
private theorem s_45 : checkTerras10BitTree 25 9 262144 1073915327 43046721 176347860358 = true := rfl
private theorem s_46 : checkTerras10BitTree 25 9 262144 1073849791 43046721 176337098678 = true := rfl
private theorem s_47 : checkTerras10BitTree 25 9 262144 1073980863 14348907 58786207346 = true := rfl
private theorem s_48 : checkTerras10BitTree 25 10 131072 1073767871 4782969 39183032573 = true := rfl
private theorem s_49 : checkTerras10BitTree 25 10 131072 1073833407 1594323 13061808019 = true := rfl
private theorem s_50 : checkTerras10BitTree 25 10 131072 1073800639 4782969 39184228315 = true := rfl
private theorem s_51 : checkTerras10BitTree 25 9 262144 1073866175 43046721 176339789099 = true := rfl
private theorem s_52 : checkTerras10BitTree 25 9 262144 1073997247 14348907 58787104153 = true := rfl
private theorem s_53 : checkTerras10BitTree 25 10 131072 1073747391 1594323 13060761745 = true := rfl
private theorem s_54 : checkTerras10BitTree 25 10 131072 1073812927 4782969 39184676720 = true := rfl
private theorem s_55 : checkTerras10BitTree 25 11 65536 1073780159 531441 8707440217 = true := rfl
private theorem s_56 : checkTerras10BitTree 25 11 65536 1073763775 531441 8707307357 = true := rfl
private theorem s_57 : checkTerras10BitTree 25 11 65536 1073796543 177147 2902524359 = true := rfl
private theorem s_58 : checkTerras10BitTree 25 10 131072 1073755583 1594323 13060861390 = true := rfl
private theorem s_59 : checkTerras10BitTree 25 10 131072 1073821119 4782969 39184975655 = true := rfl
private theorem s_60 : checkTerras10BitTree 25 11 65536 1073788351 531441 8707506647 = true := rfl
private theorem s_61 : checkTerras10BitTree 25 10 131072 1073771967 4782969 39183182041 = true := rfl
private theorem s_62 : checkTerras10BitTree 25 9 262144 1073837503 43046721 176335080866 = true := rfl
private theorem s_63 : checkTerras10BitTree 25 9 262144 1073968575 14348907 58785534742 = true := rfl
private theorem s_64 : checkTerras10BitTree 25 10 131072 1073804735 1594323 13061459261 = true := rfl
private theorem s_65 : checkTerras10BitTree 25 10 131072 1073870271 4782969 39186769268 = true := rfl
private theorem s_66 : checkTerras10BitTree 25 11 65536 1073745343 177147 2902385963 = true := rfl
private theorem s_67 : checkTerras10BitTree 25 11 65536 1073778111 531441 8707423610 = true := rfl
private theorem s_68 : checkTerras10BitTree 25 10 131072 1073761727 4782969 39182808374 = true := rfl
private theorem s_69 : checkTerras10BitTree 25 10 131072 1073827263 1594323 13061733286 = true := rfl
private theorem s_70 : checkTerras10BitTree 25 11 65536 1073794495 531441 8707556470 = true := rfl
private theorem s_71 : checkTerras10BitTree 25 11 65536 1073753535 531441 8707224320 = true := rfl
private theorem s_72 : checkTerras10BitTree 25 11 65536 1073786303 177147 2902496680 = true := rfl
private theorem s_73 : checkTerras10BitTree 25 12 32768 1073769919 59049 1934968262 = true := rfl
private theorem s_74 : checkTerras10BitTree 25 11 65536 1073749439 531441 8707191104 = true := rfl
private theorem s_75 : checkTerras10BitTree 25 10 131072 1073782207 1594323 13061185237 = true := rfl
private theorem s_76 : checkTerras10BitTree 25 10 131072 1073847743 4782969 39185947196 = true := rfl
private theorem s_77 : checkTerras10BitTree 25 10 131072 1073765823 4782969 39182957840 = true := rfl
private theorem s_78 : checkTerras10BitTree 25 10 131072 1073831359 1594323 13061783108 = true := rfl
private theorem s_79 : checkTerras10BitTree 25 10 131072 1073798591 4782969 39184153582 = true := rfl
private theorem s_80 : checkTerras10BitTree 25 9 262144 1073864127 14348907 58779817600 = true := rfl
private theorem s_81 : checkTerras10BitTree 25 9 262144 1073995199 43046721 176360976161 = true := rfl
private theorem s_82 : checkTerras10BitTree 25 11 65536 1073757631 177147 2902419178 = true := rfl
private theorem s_83 : checkTerras10BitTree 25 11 65536 1073790399 531441 8707523255 = true := rfl
private theorem s_84 : checkTerras10BitTree 25 10 131072 1073774015 1594323 13061085592 = true := rfl
private theorem s_85 : checkTerras10BitTree 25 10 131072 1073839551 4782969 39185648261 = true := rfl
private theorem s_86 : checkTerras10BitTree 25 11 65536 1073806783 531441 8707656115 = true := rfl
private theorem s_87 : checkTerras10BitTree 25 11 65536 1073742783 531441 8707137130 = true := rfl
private theorem s_88 : checkTerras10BitTree 25 10 131072 1073775551 1594323 13061104276 = true := rfl
private theorem s_89 : checkTerras10BitTree 25 10 131072 1073841087 4782969 39185704313 = true := rfl
private theorem s_90 : checkTerras10BitTree 25 11 65536 1073759167 177147 2902423330 = true := rfl
private theorem s_91 : checkTerras10BitTree 25 11 65536 1073791935 531441 8707535711 = true := rfl
private theorem s_92 : checkTerras10BitTree 25 11 65536 1073750975 531441 8707203560 = true := rfl
private theorem s_93 : checkTerras10BitTree 25 10 131072 1073783743 1594323 13061203921 = true := rfl
private theorem s_94 : checkTerras10BitTree 25 10 131072 1073849279 4782969 39186003248 = true := rfl
private theorem s_95 : checkTerras10BitTree 25 10 131072 1073767359 4782969 39183013892 = true := rfl
private theorem s_96 : checkTerras10BitTree 25 10 131072 1073832895 1594323 13061801792 = true := rfl
private theorem s_97 : checkTerras10BitTree 25 10 131072 1073800127 4782969 39184209634 = true := rfl
private theorem s_98 : checkTerras10BitTree 25 9 262144 1073865663 14348907 58779901678 = true := rfl
private theorem s_99 : checkTerras10BitTree 25 9 262144 1073996735 43046721 176361228395 = true := rfl
private theorem s_100 : checkTerras10BitTree 25 11 65536 1073746879 177147 2902390115 = true := rfl
private theorem s_101 : checkTerras10BitTree 25 11 65536 1073779647 531441 8707436066 = true := rfl
private theorem s_102 : checkTerras10BitTree 25 10 131072 1073763263 4782969 39182864426 = true := rfl
private theorem s_103 : checkTerras10BitTree 25 10 131072 1073828799 1594323 13061751970 = true := rfl
private theorem s_104 : checkTerras10BitTree 25 11 65536 1073796031 531441 8707568926 = true := rfl
private theorem s_105 : checkTerras10BitTree 25 11 65536 1073755071 531441 8707236776 = true := rfl
private theorem s_106 : checkTerras10BitTree 25 11 65536 1073787839 177147 2902500832 = true := rfl
private theorem s_107 : checkTerras10BitTree 25 12 32768 1073771455 59049 1934971030 = true := rfl
private theorem s_108 : checkTerras10BitTree 25 11 65536 1073744831 531441 8707153738 = true := rfl
private theorem s_109 : checkTerras10BitTree 25 10 131072 1073777599 1594323 13061129188 = true := rfl
private theorem s_110 : checkTerras10BitTree 25 10 131072 1073843135 4782969 39185779049 = true := rfl
private theorem s_111 : checkTerras10BitTree 25 11 65536 1073761215 177147 2902428866 = true := rfl
private theorem s_112 : checkTerras10BitTree 25 11 65536 1073793983 531441 8707552319 = true := rfl
private theorem s_113 : checkTerras10BitTree 25 12 32768 1073753023 59049 1934937815 = true := rfl
private theorem s_114 : checkTerras10BitTree 25 11 65536 1073769407 531441 8707353029 = true := rfl
private theorem s_115 : checkTerras10BitTree 25 11 65536 1073802175 177147 2902539583 = true := rfl
private theorem s_116 : checkTerras10BitTree 25 12 32768 1073748927 59049 1934930434 = true := rfl
private theorem s_117 : checkTerras10BitTree 25 11 65536 1073765311 177147 2902439938 = true := rfl
private theorem s_118 : checkTerras10BitTree 25 11 65536 1073798079 531441 8707585535 = true := rfl
private theorem s_119 : checkTerras10BitTree 25 13 16384 1073757119 19683 1289963464 = true := rfl
private theorem s_120 : checkTerras10BitTree 25 12 32768 1073747903 59049 1934928589 = true := rfl
private theorem s_121 : checkTerras10BitTree 25 11 65536 1073764287 531441 8707311512 = true := rfl
private theorem s_122 : checkTerras10BitTree 25 11 65536 1073797055 177147 2902525744 = true := rfl
private theorem s_123 : checkTerras10BitTree 25 13 16384 1073756095 19683 1289962234 = true := rfl
private theorem s_124 : checkTerras10BitTree 25 13 16384 1073745855 19683 1289949932 = true := rfl
private theorem s_125 : checkTerras10BitTree 25 11 65536 1073754047 177147 2902409491 = true := rfl
private theorem s_126 : checkTerras10BitTree 25 11 65536 1073786815 531441 8707494194 = true := rfl
private theorem s_127 : checkTerras10BitTree 25 12 32768 1073770431 59049 1934969185 = true := rfl
private theorem s_128 : checkTerras10BitTree 25 11 65536 1073749951 177147 2902398419 = true := rfl
private theorem s_129 : checkTerras10BitTree 25 11 65536 1073782719 531441 8707460978 = true := rfl
private theorem s_130 : checkTerras10BitTree 25 10 131072 1073766335 4782969 39182976530 = true := rfl
private theorem s_131 : checkTerras10BitTree 25 10 131072 1073831871 1594323 13061789338 = true := rfl
private theorem s_132 : checkTerras10BitTree 25 11 65536 1073799103 531441 8707593838 = true := rfl
private theorem s_133 : checkTerras10BitTree 25 11 65536 1073758143 531441 8707261688 = true := rfl
private theorem s_134 : checkTerras10BitTree 25 11 65536 1073790911 177147 2902509136 = true := rfl
private theorem s_135 : checkTerras10BitTree 25 12 32768 1073774527 59049 1934976566 = true := rfl
private theorem s_136 : checkTerras10BitTree 25 11 65536 1073741895 531441 8707129937 = true := rfl
private theorem s_137 : checkTerras10BitTree 25 11 65536 1073774663 177147 2902465219 = true := rfl
private theorem s_138 : checkTerras10BitTree 25 12 32768 1073758279 59049 1934947288 = true := rfl
private theorem s_139 : checkTerras10BitTree 25 13 16384 1073750087 19683 1289955017 = true := rfl
private theorem s_140 : checkTerras10BitTree 25 11 65536 1073745991 177147 2902387717 = true := rfl
private theorem s_141 : checkTerras10BitTree 25 11 65536 1073778759 531441 8707428872 = true := rfl
private theorem s_142 : checkTerras10BitTree 25 12 32768 1073762375 59049 1934954669 = true := rfl
private theorem s_143 : checkTerras10BitTree 25 11 65536 1073754183 531441 8707229581 = true := rfl
private theorem s_144 : checkTerras10BitTree 25 10 131072 1073786951 4782969 39183728858 = true := rfl
private theorem s_145 : checkTerras10BitTree 25 10 131072 1073852487 1594323 13062040114 = true := rfl
private theorem s_146 : checkTerras10BitTree 25 11 65536 1073770567 177147 2902454147 = true := rfl
private theorem s_147 : checkTerras10BitTree 25 11 65536 1073803335 531441 8707628162 = true := rfl
private theorem s_148 : checkTerras10BitTree 25 13 16384 1073743943 19683 1289947636 = true := rfl
private theorem s_149 : checkTerras10BitTree 25 11 65536 1073752135 177147 2902404325 = true := rfl
private theorem s_150 : checkTerras10BitTree 25 11 65536 1073784903 531441 8707478696 = true := rfl
private theorem s_151 : checkTerras10BitTree 25 12 32768 1073768519 59049 1934965741 = true := rfl
private theorem s_152 : checkTerras10BitTree 25 13 16384 1073742919 19683 1289946406 = true := rfl
private theorem s_153 : checkTerras10BitTree 25 11 65536 1073751111 531441 8707204673 = true := rfl
private theorem s_154 : checkTerras10BitTree 25 11 65536 1073783879 177147 2902490131 = true := rfl
private theorem s_155 : checkTerras10BitTree 25 12 32768 1073767495 59049 1934963896 = true := rfl
private theorem s_156 : checkTerras10BitTree 25 11 65536 1073742151 531441 8707132010 = true := rfl
private theorem s_157 : checkTerras10BitTree 25 11 65536 1073774919 177147 2902465910 = true := rfl
private theorem s_158 : checkTerras10BitTree 25 11 65536 1073758535 531441 8707264870 = true := rfl
private theorem s_159 : checkTerras10BitTree 25 10 131072 1073791303 1594323 13061295886 = true := rfl
private theorem s_160 : checkTerras10BitTree 25 10 131072 1073856839 4782969 39186279143 = true := rfl
private theorem s_161 : checkTerras10BitTree 25 11 65536 1073750343 177147 2902399480 = true := rfl
private theorem s_162 : checkTerras10BitTree 25 11 65536 1073783111 531441 8707464161 = true := rfl
private theorem s_163 : checkTerras10BitTree 25 12 32768 1073766727 59049 1934962511 = true := rfl
private theorem s_164 : checkTerras10BitTree 25 11 65536 1073746247 531441 8707165226 = true := rfl
private theorem s_165 : checkTerras10BitTree 25 11 65536 1073779015 177147 2902476982 = true := rfl
private theorem s_166 : checkTerras10BitTree 25 12 32768 1073762631 59049 1934955130 = true := rfl
private theorem s_167 : checkTerras10BitTree 25 13 16384 1073754439 19683 1289960245 = true := rfl
private theorem s_168 : checkTerras10BitTree 25 11 65536 1073744199 531441 8707148617 = true := rfl
private theorem s_169 : checkTerras10BitTree 25 10 131072 1073776967 4782969 39183364520 = true := rfl
private theorem s_170 : checkTerras10BitTree 25 10 131072 1073842503 1594323 13061918668 = true := rfl
private theorem s_171 : checkTerras10BitTree 25 11 65536 1073760583 177147 2902427159 = true := rfl
private theorem s_172 : checkTerras10BitTree 25 11 65536 1073793351 531441 8707547198 = true := rfl
private theorem s_173 : checkTerras10BitTree 25 12 32768 1073752391 59049 1934936677 = true := rfl
private theorem s_174 : checkTerras10BitTree 25 11 65536 1073768775 531441 8707347908 = true := rfl
private theorem s_175 : checkTerras10BitTree 25 11 65536 1073801543 177147 2902537876 = true := rfl
private theorem s_176 : checkTerras10BitTree 25 9 262144 1073748295 43046721 176320432097 = true := rfl
private theorem s_177 : checkTerras10BitTree 25 9 262144 1073879367 14348907 58780651819 = true := rfl
private theorem s_178 : checkTerras10BitTree 25 10 131072 1073813831 4782969 39184709728 = true := rfl
private theorem s_179 : checkTerras10BitTree 25 10 131072 1073781063 4782969 39183513986 = true := rfl
private theorem s_180 : checkTerras10BitTree 25 10 131072 1073846599 1594323 13061968490 = true := rfl
private theorem s_181 : checkTerras10BitTree 25 11 65536 1073764679 531441 8707314692 = true := rfl
private theorem s_182 : checkTerras10BitTree 25 10 131072 1073797447 1594323 13061370619 = true := rfl
private theorem s_183 : checkTerras10BitTree 25 10 131072 1073862983 4782969 39186503342 = true := rfl
private theorem s_184 : checkTerras10BitTree 25 11 65536 1073756487 531441 8707248262 = true := rfl
private theorem s_185 : checkTerras10BitTree 25 10 131072 1073789255 1594323 13061270974 = true := rfl
private theorem s_186 : checkTerras10BitTree 25 10 131072 1073854791 4782969 39186204407 = true := rfl
private theorem s_187 : checkTerras10BitTree 25 11 65536 1073772871 177147 2902460374 = true := rfl
private theorem s_188 : checkTerras10BitTree 25 11 65536 1073805639 531441 8707646843 = true := rfl
private theorem s_189 : checkTerras10BitTree 25 13 16384 1073743175 19683 1289946713 = true := rfl
private theorem s_190 : checkTerras10BitTree 25 12 32768 1073751367 59049 1934934832 = true := rfl
private theorem s_191 : checkTerras10BitTree 25 11 65536 1073767751 177147 2902446535 = true := rfl
private theorem s_192 : checkTerras10BitTree 25 11 65536 1073800519 531441 8707605326 = true := rfl
private theorem s_193 : checkTerras10BitTree 25 11 65536 1073747271 531441 8707173529 = true := rfl
private theorem s_194 : checkTerras10BitTree 25 10 131072 1073780039 4782969 39183476624 = true := rfl
private theorem s_195 : checkTerras10BitTree 25 10 131072 1073845575 1594323 13061956036 = true := rfl
private theorem s_196 : checkTerras10BitTree 25 11 65536 1073763655 177147 2902435463 = true := rfl
private theorem s_197 : checkTerras10BitTree 25 11 65536 1073796423 531441 8707572110 = true := rfl
private theorem s_198 : checkTerras10BitTree 25 12 32768 1073755463 59049 1934942213 = true := rfl
private theorem s_199 : checkTerras10BitTree 25 11 65536 1073771847 531441 8707372820 = true := rfl
private theorem s_200 : checkTerras10BitTree 25 11 65536 1073804615 177147 2902546180 = true := rfl
private theorem s_201 : checkTerras10BitTree 25 11 65536 1073745223 177147 2902385641 = true := rfl
private theorem s_202 : checkTerras10BitTree 25 11 65536 1073777991 531441 8707422644 = true := rfl
private theorem s_203 : checkTerras10BitTree 25 12 32768 1073761607 59049 1934953285 = true := rfl
private theorem s_204 : checkTerras10BitTree 25 13 16384 1073753415 19683 1289959015 = true := rfl
private theorem s_205 : checkTerras10BitTree 25 13 16384 1073742663 19683 1289946098 = true := rfl
private theorem s_206 : checkTerras10BitTree 25 11 65536 1073750855 531441 8707202594 = true := rfl
private theorem s_207 : checkTerras10BitTree 25 11 65536 1073783623 177147 2902489438 = true := rfl
private theorem s_208 : checkTerras10BitTree 25 12 32768 1073767239 59049 1934963434 = true := rfl
private theorem s_209 : checkTerras10BitTree 25 11 65536 1073746759 531441 8707169378 = true := rfl
private theorem s_210 : checkTerras10BitTree 25 11 65536 1073779527 177147 2902478366 = true := rfl
private theorem s_211 : checkTerras10BitTree 25 11 65536 1073763143 531441 8707302238 = true := rfl
private theorem s_212 : checkTerras10BitTree 25 10 131072 1073795911 1594323 13061351938 = true := rfl
private theorem s_213 : checkTerras10BitTree 25 10 131072 1073861447 4782969 39186447299 = true := rfl
private theorem s_214 : checkTerras10BitTree 25 11 65536 1073754951 177147 2902411936 = true := rfl
private theorem s_215 : checkTerras10BitTree 25 11 65536 1073787719 531441 8707501529 = true := rfl
private theorem s_216 : checkTerras10BitTree 25 12 32768 1073771335 59049 1934970815 = true := rfl
private theorem s_217 : checkTerras10BitTree 25 12 32768 1073744711 59049 1934922838 = true := rfl
private theorem s_218 : checkTerras10BitTree 25 11 65536 1073761095 177147 2902428544 = true := rfl
private theorem s_219 : checkTerras10BitTree 25 11 65536 1073793863 531441 8707551353 = true := rfl
private theorem s_220 : checkTerras10BitTree 25 13 16384 1073752903 19683 1289958400 = true := rfl
private theorem s_221 : checkTerras10BitTree 25 12 32768 1073743687 59049 1934920993 = true := rfl
private theorem s_222 : checkTerras10BitTree 25 11 65536 1073760071 531441 8707277330 = true := rfl
private theorem s_223 : checkTerras10BitTree 25 11 65536 1073792839 177147 2902514350 = true := rfl
private theorem s_224 : checkTerras10BitTree 25 13 16384 1073751879 19683 1289957170 = true := rfl

/-- Pure-kernel Terras-10 branch certificate (`rem = 18`, `1331565` `T10` steps). -/
theorem w30_br_4049 : checkTerras10BitTree 25 18 512 1073742271 6561 13759420013 = true :=
  (checkTerras10BitTree_step_odd 25 17 512 1073742271 6561 13759420013 rfl (checkTerras10BitTree_step_even 25 16 1024 1073742271 19683 20639130020 rfl (checkTerras10BitTree_step_even 25 15 2048 1073742271 19683 10319565010 rfl (checkTerras10BitTree_step_odd 25 14 4096 1073742271 19683 5159782505 rfl (checkTerras10BitTree_step_even 25 13 8192 1073742271 59049 7739673758 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073742271 59049 3869836879 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073742271 177147 5804755319 rfl s_0 s_1) s_2) (checkTerras10BitTree_step_odd 25 12 16384 1073750463 177147 11609599211 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073750463 531441 17414398817 rfl (checkTerras10BitTree_step_even 25 10 65536 1073750463 1594323 26121598226 rfl s_3 s_4) s_5) (checkTerras10BitTree_step_odd 25 11 32768 1073766847 177147 5804888179 rfl s_6 s_7))) (checkTerras10BitTree_step_even 25 13 8192 1073746367 19683 2579901094 rfl s_8 (checkTerras10BitTree_step_even 25 12 16384 1073754559 59049 3869881166 rfl s_9 (checkTerras10BitTree_step_odd 25 11 32768 1073770943 177147 5804910323 rfl s_10 s_11)))) (checkTerras10BitTree_step_even 25 14 4096 1073744319 59049 15479377040 rfl (checkTerras10BitTree_step_even 25 13 8192 1073744319 59049 7739688520 rfl (checkTerras10BitTree_step_even 25 12 16384 1073744319 59049 3869844260 rfl s_12 (checkTerras10BitTree_step_even 25 11 32768 1073760703 177147 5804854964 rfl s_13 s_14)) (checkTerras10BitTree_step_even 25 12 16384 1073752511 177147 11609621354 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073752511 177147 5804810677 rfl s_15 s_16) (checkTerras10BitTree_step_even 25 11 32768 1073768895 531441 17414697752 rfl s_17 (checkTerras10BitTree_step_even 25 10 65536 1073801663 1594323 26122843790 rfl s_18 s_19)))) (checkTerras10BitTree_step_even 25 13 8192 1073748415 177147 23219154134 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073748415 177147 11609577067 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073748415 531441 17414365601 rfl (checkTerras10BitTree_step_even 25 10 65536 1073748415 1594323 26121548402 rfl s_20 s_21) s_22) (checkTerras10BitTree_step_odd 25 11 32768 1073764799 177147 5804877107 rfl s_23 s_24)) (checkTerras10BitTree_step_even 25 12 16384 1073756607 531441 34828996922 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073756607 531441 17414498461 rfl (checkTerras10BitTree_step_even 25 10 65536 1073756607 1594323 26121747692 rfl s_25 s_26) s_27) (checkTerras10BitTree_step_odd 25 11 32768 1073772991 1594323 52244292545 rfl (checkTerras10BitTree_step_even 25 10 65536 1073772991 4782969 78366438818 rfl s_28 (checkTerras10BitTree_step_odd 25 9 131072 1073838527 14348907 117556832681 rfl s_29 s_30)) (checkTerras10BitTree_step_even 25 10 65536 1073805759 1594323 26122943434 rfl s_31 s_32)))))) (checkTerras10BitTree_step_odd 25 15 2048 1073743295 59049 30958724555 rfl (checkTerras10BitTree_step_odd 25 14 4096 1073743295 177147 46438086833 rfl (checkTerras10BitTree_step_even 25 13 8192 1073743295 531441 69657130250 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073743295 531441 34828565125 rfl (checkTerras10BitTree_step_even 25 11 32768 1073743295 1594323 52242847688 rfl (checkTerras10BitTree_step_even 25 10 65536 1073743295 1594323 26121423844 rfl s_33 s_34) (checkTerras10BitTree_step_odd 25 10 65536 1073776063 4782969 78366663017 rfl (checkTerras10BitTree_step_even 25 9 131072 1073776063 14348907 117549994526 rfl s_35 s_36) s_37)) (checkTerras10BitTree_step_odd 25 11 32768 1073759679 531441 17414548283 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073759679 1594323 26121822425 rfl s_38 s_39) s_40)) (checkTerras10BitTree_step_odd 25 12 16384 1073751487 1594323 104486492537 rfl (checkTerras10BitTree_step_even 25 11 32768 1073751487 4782969 156729738806 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073751487 4782969 78364869403 rfl (checkTerras10BitTree_step_odd 25 9 131072 1073751487 14348907 117547304105 rfl s_41 s_42) s_43) (checkTerras10BitTree_step_odd 25 10 65536 1073784255 14348907 235101782663 rfl (checkTerras10BitTree_step_odd 25 9 131072 1073784255 43046721 352652673995 rfl s_44 s_45) (checkTerras10BitTree_step_odd 25 9 131072 1073849791 14348907 117558065785 rfl s_46 s_47))) (checkTerras10BitTree_step_even 25 11 32768 1073767871 1594323 52244043430 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073767871 1594323 26122021715 rfl s_48 s_49) (checkTerras10BitTree_step_even 25 10 65536 1073800639 4782969 78368456630 rfl s_50 (checkTerras10BitTree_step_odd 25 9 131072 1073866175 14348907 117559859399 rfl s_51 s_52))))) (checkTerras10BitTree_step_even 25 13 8192 1073747391 177147 23219131990 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073747391 177147 11609565995 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073747391 531441 17414348993 rfl (checkTerras10BitTree_step_even 25 10 65536 1073747391 1594323 26121523490 rfl s_53 s_54) s_55) (checkTerras10BitTree_step_odd 25 11 32768 1073763775 177147 5804871571 rfl s_56 s_57)) (checkTerras10BitTree_step_even 25 12 16384 1073755583 531441 34828963706 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073755583 531441 17414481853 rfl (checkTerras10BitTree_step_even 25 10 65536 1073755583 1594323 26121722780 rfl s_58 s_59) s_60) (checkTerras10BitTree_step_odd 25 11 32768 1073771967 1594323 52244242721 rfl (checkTerras10BitTree_step_even 25 10 65536 1073771967 4782969 78366364082 rfl s_61 (checkTerras10BitTree_step_odd 25 9 131072 1073837503 14348907 117556720577 rfl s_62 s_63)) (checkTerras10BitTree_step_even 25 10 65536 1073804735 1594323 26122918522 rfl s_64 s_65))))) (checkTerras10BitTree_step_even 25 14 4096 1073745343 59049 15479391802 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073745343 59049 7739695901 rfl (checkTerras10BitTree_step_even 25 12 16384 1073745343 177147 11609543852 rfl (checkTerras10BitTree_step_even 25 11 32768 1073745343 177147 5804771926 rfl s_66 s_67) (checkTerras10BitTree_step_odd 25 11 32768 1073761727 531441 17414581499 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073761727 1594323 26121872249 rfl s_68 s_69) s_70)) (checkTerras10BitTree_step_odd 25 12 16384 1073753535 59049 3869877475 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073753535 177147 5804816213 rfl s_71 s_72) s_73)) (checkTerras10BitTree_step_odd 25 13 8192 1073749439 177147 23219176277 rfl (checkTerras10BitTree_step_even 25 12 16384 1073749439 531441 34828764416 rfl (checkTerras10BitTree_step_even 25 11 32768 1073749439 531441 17414382208 rfl s_74 (checkTerras10BitTree_step_even 25 10 65536 1073782207 1594323 26122370474 rfl s_75 s_76)) (checkTerras10BitTree_step_even 25 11 32768 1073765823 1594323 52243943786 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073765823 1594323 26121971893 rfl s_77 s_78) (checkTerras10BitTree_step_even 25 10 65536 1073798591 4782969 78368307164 rfl s_79 (checkTerras10BitTree_step_even 25 9 131072 1073864127 14348907 117559635200 rfl s_80 s_81)))) (checkTerras10BitTree_step_even 25 12 16384 1073757631 177147 11609676712 rfl (checkTerras10BitTree_step_even 25 11 32768 1073757631 177147 5804838356 rfl s_82 s_83) (checkTerras10BitTree_step_odd 25 11 32768 1073774015 531441 17414780789 rfl (checkTerras10BitTree_step_even 25 10 65536 1073774015 1594323 26122171184 rfl s_84 s_85) s_86)))))) (checkTerras10BitTree_step_odd 25 16 1024 1073742783 6561 6879713287 rfl (checkTerras10BitTree_step_odd 25 15 2048 1073742783 19683 10319569931 rfl (checkTerras10BitTree_step_odd 25 14 4096 1073742783 59049 15479354897 rfl (checkTerras10BitTree_step_even 25 13 8192 1073742783 177147 23219032346 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073742783 177147 11609516173 rfl (checkTerras10BitTree_step_even 25 11 32768 1073742783 531441 17414274260 rfl s_87 (checkTerras10BitTree_step_even 25 10 65536 1073775551 1594323 26122208552 rfl s_88 s_89)) (checkTerras10BitTree_step_even 25 11 32768 1073759167 177147 5804846660 rfl s_90 s_91)) (checkTerras10BitTree_step_even 25 12 16384 1073750975 531441 34828814240 rfl (checkTerras10BitTree_step_even 25 11 32768 1073750975 531441 17414407120 rfl s_92 (checkTerras10BitTree_step_even 25 10 65536 1073783743 1594323 26122407842 rfl s_93 s_94)) (checkTerras10BitTree_step_even 25 11 32768 1073767359 1594323 52244018522 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073767359 1594323 26122009261 rfl s_95 s_96) (checkTerras10BitTree_step_even 25 10 65536 1073800127 4782969 78368419268 rfl s_97 (checkTerras10BitTree_step_even 25 9 131072 1073865663 14348907 117559803356 rfl s_98 s_99))))) (checkTerras10BitTree_step_odd 25 13 8192 1073746879 59049 7739706973 rfl (checkTerras10BitTree_step_even 25 12 16384 1073746879 177147 11609560460 rfl (checkTerras10BitTree_step_even 25 11 32768 1073746879 177147 5804780230 rfl s_100 s_101) (checkTerras10BitTree_step_odd 25 11 32768 1073763263 531441 17414606411 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073763263 1594323 26121909617 rfl s_102 s_103) s_104)) (checkTerras10BitTree_step_odd 25 12 16384 1073755071 59049 3869883011 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073755071 177147 5804824517 rfl s_105 s_106) s_107))) (checkTerras10BitTree_step_odd 25 14 4096 1073744831 19683 5159794807 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073744831 59049 7739692211 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073744831 177147 11609538317 rfl (checkTerras10BitTree_step_even 25 11 32768 1073744831 531441 17414307476 rfl s_108 (checkTerras10BitTree_step_even 25 10 65536 1073777599 1594323 26122258376 rfl s_109 s_110)) (checkTerras10BitTree_step_even 25 11 32768 1073761215 177147 5804857732 rfl s_111 s_112)) (checkTerras10BitTree_step_even 25 12 16384 1073753023 59049 3869875630 rfl s_113 (checkTerras10BitTree_step_odd 25 11 32768 1073769407 177147 5804902019 rfl s_114 s_115))) (checkTerras10BitTree_step_odd 25 13 8192 1073748927 19683 2579907245 rfl (checkTerras10BitTree_step_even 25 12 16384 1073748927 59049 3869860868 rfl s_116 (checkTerras10BitTree_step_even 25 11 32768 1073765311 177147 5804879876 rfl s_117 s_118)) s_119))) (checkTerras10BitTree_step_even 25 15 2048 1073743807 6561 3439859924 rfl (checkTerras10BitTree_step_even_prune 25 14 4096 1073743807 6561 1719929962 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 1073747903 19683 2579904785 rfl (checkTerras10BitTree_step_even 25 12 16384 1073747903 59049 3869857178 rfl s_120 (checkTerras10BitTree_step_odd 25 11 32768 1073764287 177147 5804874341 rfl s_121 s_122)) s_123)) (checkTerras10BitTree_step_even 25 14 4096 1073745855 19683 5159799728 rfl (checkTerras10BitTree_step_even 25 13 8192 1073745855 19683 2579899864 rfl s_124 (checkTerras10BitTree_step_odd 25 12 16384 1073754047 59049 3869879321 rfl (checkTerras10BitTree_step_even 25 11 32768 1073754047 177147 5804818982 rfl s_125 s_126) s_127)) (checkTerras10BitTree_step_odd 25 13 8192 1073749951 59049 7739729117 rfl (checkTerras10BitTree_step_even 25 12 16384 1073749951 177147 11609593676 rfl (checkTerras10BitTree_step_even 25 11 32768 1073749951 177147 5804796838 rfl s_128 s_129) (checkTerras10BitTree_step_odd 25 11 32768 1073766335 531441 17414656235 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073766335 1594323 26121984353 rfl s_130 s_131) s_132)) (checkTerras10BitTree_step_odd 25 12 16384 1073758143 59049 3869894083 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073758143 177147 5804841125 rfl s_133 s_134) s_135))))))

/-- Pure-kernel Terras-10 branch certificate (`rem = 21`, `771667` `T10` steps). -/
theorem w30_br_982 : checkTerras10BitTree 25 21 64 1073741831 81 1358954506 = true :=
  (checkTerras10BitTree_step_even_prune 25 20 64 1073741831 81 1358954506 rfl rfl rfl (checkTerras10BitTree_step_odd_prune 25 19 128 1073741895 243 2038431881 rfl rfl rfl (checkTerras10BitTree_step_even 25 18 256 1073741895 729 3057647822 rfl (checkTerras10BitTree_step_odd_prune 25 17 512 1073741895 729 1528823911 rfl rfl rfl (checkTerras10BitTree_step_odd 25 16 1024 1073741895 2187 2293235867 rfl (checkTerras10BitTree_step_odd 25 15 2048 1073741895 6561 3439853801 rfl (checkTerras10BitTree_step_even 25 14 4096 1073741895 19683 5159780702 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073741895 19683 2579890351 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073741895 59049 3869835527 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073741895 177147 5804753291 rfl s_136 s_137) s_138) s_139) (checkTerras10BitTree_step_even 25 13 8192 1073745991 59049 7739700578 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073745991 59049 3869850289 rfl (checkTerras10BitTree_step_even 25 11 32768 1073745991 177147 5804775434 rfl s_140 s_141) s_142) (checkTerras10BitTree_step_odd 25 12 16384 1073754183 177147 11609639441 rfl (checkTerras10BitTree_step_even 25 11 32768 1073754183 531441 17414459162 rfl s_143 (checkTerras10BitTree_step_odd 25 10 65536 1073786951 1594323 26122485905 rfl s_144 s_145)) (checkTerras10BitTree_step_even 25 11 32768 1073770567 177147 5804908294 rfl s_146 s_147)))) (checkTerras10BitTree_step_odd_prune 25 14 4096 1073743943 6561 1719930181 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 1073743943 19683 2579895272 rfl s_148 (checkTerras10BitTree_step_odd 25 12 16384 1073752135 59049 3869872433 rfl (checkTerras10BitTree_step_even 25 11 32768 1073752135 177147 5804808650 rfl s_149 s_150) s_151)))) (checkTerras10BitTree_step_odd_prune 25 15 2048 1073742919 2187 1146619027 rfl rfl rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 1073742919 6561 1719928541 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 1073742919 19683 2579892812 rfl s_152 (checkTerras10BitTree_step_odd 25 12 16384 1073751111 59049 3869868743 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073751111 177147 5804803115 rfl s_153 s_154) s_155)))))) (checkTerras10BitTree_step_odd 25 17 512 1073742151 2187 4586472827 rfl (checkTerras10BitTree_step_odd 25 16 1024 1073742151 6561 6879709241 rfl (checkTerras10BitTree_step_even 25 15 2048 1073742151 19683 10319563862 rfl (checkTerras10BitTree_step_odd 25 14 4096 1073742151 19683 5159781931 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073742151 59049 7739672897 rfl (checkTerras10BitTree_step_even 25 12 16384 1073742151 177147 11609509346 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073742151 177147 5804754673 rfl s_156 s_157) (checkTerras10BitTree_step_even 25 11 32768 1073758535 531441 17414529740 rfl s_158 (checkTerras10BitTree_step_even 25 10 65536 1073791303 1594323 26122591772 rfl s_159 s_160))) (checkTerras10BitTree_step_odd 25 12 16384 1073750343 59049 3869865973 rfl (checkTerras10BitTree_step_even 25 11 32768 1073750343 177147 5804798960 rfl s_161 s_162) s_163)) (checkTerras10BitTree_step_odd 25 13 8192 1073746247 19683 2579900807 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073746247 59049 3869851211 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073746247 177147 5804776817 rfl s_164 s_165) s_166) s_167)) (checkTerras10BitTree_step_even 25 14 4096 1073744199 59049 15479375318 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073744199 59049 7739687659 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073744199 177147 11609531489 rfl (checkTerras10BitTree_step_even 25 11 32768 1073744199 531441 17414297234 rfl s_168 (checkTerras10BitTree_step_odd 25 10 65536 1073776967 1594323 26122243013 rfl s_169 s_170)) (checkTerras10BitTree_step_even 25 11 32768 1073760583 177147 5804854318 rfl s_171 s_172)) (checkTerras10BitTree_step_even 25 12 16384 1073752391 59049 3869873354 rfl s_173 (checkTerras10BitTree_step_odd 25 11 32768 1073768775 177147 5804898605 rfl s_174 s_175))) (checkTerras10BitTree_step_odd 25 13 8192 1073748295 177147 23219151551 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073748295 531441 34828727327 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073748295 1594323 52243090991 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073748295 4782969 78364636487 rfl (checkTerras10BitTree_step_odd 25 9 131072 1073748295 14348907 117546954731 rfl s_176 s_177) s_178) (checkTerras10BitTree_step_odd 25 10 65536 1073781063 1594323 26122342657 rfl s_179 s_180)) (checkTerras10BitTree_step_even 25 11 32768 1073764679 531441 17414629384 rfl s_181 (checkTerras10BitTree_step_even 25 10 65536 1073797447 1594323 26122741238 rfl s_182 s_183))) (checkTerras10BitTree_step_odd 25 12 16384 1073756487 177147 11609664349 rfl (checkTerras10BitTree_step_even 25 11 32768 1073756487 531441 17414496524 rfl s_184 (checkTerras10BitTree_step_even 25 10 65536 1073789255 1594323 26122541948 rfl s_185 s_186)) (checkTerras10BitTree_step_even 25 11 32768 1073772871 177147 5804920748 rfl s_187 s_188))))) (checkTerras10BitTree_step_odd 25 15 2048 1073743175 6561 3439857901 rfl (checkTerras10BitTree_step_even 25 14 4096 1073743175 19683 5159786852 rfl (checkTerras10BitTree_step_even 25 13 8192 1073743175 19683 2579893426 rfl s_189 (checkTerras10BitTree_step_even 25 12 16384 1073751367 59049 3869869664 rfl s_190 (checkTerras10BitTree_step_even 25 11 32768 1073767751 177147 5804893070 rfl s_191 s_192))) (checkTerras10BitTree_step_odd 25 13 8192 1073747271 59049 7739709803 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073747271 177147 11609564705 rfl (checkTerras10BitTree_step_even 25 11 32768 1073747271 531441 17414347058 rfl s_193 (checkTerras10BitTree_step_odd 25 10 65536 1073780039 1594323 26122317749 rfl s_194 s_195)) (checkTerras10BitTree_step_even 25 11 32768 1073763655 177147 5804870926 rfl s_196 s_197)) (checkTerras10BitTree_step_even 25 12 16384 1073755463 59049 3869884426 rfl s_198 (checkTerras10BitTree_step_odd 25 11 32768 1073771847 177147 5804915213 rfl s_199 s_200)))) (checkTerras10BitTree_step_odd_prune 25 14 4096 1073745223 6561 1719932231 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 1073745223 19683 2579898347 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073745223 59049 3869847521 rfl (checkTerras10BitTree_step_even 25 11 32768 1073745223 177147 5804771282 rfl s_201 s_202) s_203) s_204)))) (checkTerras10BitTree_step_odd 25 16 1024 1073742663 2187 2293237507 rfl (checkTerras10BitTree_step_odd 25 15 2048 1073742663 6561 3439856261 rfl (checkTerras10BitTree_step_even 25 14 4096 1073742663 19683 5159784392 rfl (checkTerras10BitTree_step_even 25 13 8192 1073742663 19683 2579892196 rfl s_205 (checkTerras10BitTree_step_odd 25 12 16384 1073750855 59049 3869867819 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073750855 177147 5804801729 rfl s_206 s_207) s_208)) (checkTerras10BitTree_step_odd 25 13 8192 1073746759 59049 7739706113 rfl (checkTerras10BitTree_step_even 25 12 16384 1073746759 177147 11609559170 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073746759 177147 5804779585 rfl s_209 s_210) (checkTerras10BitTree_step_even 25 11 32768 1073763143 531441 17414604476 rfl s_211 (checkTerras10BitTree_step_even 25 10 65536 1073795911 1594323 26122703876 rfl s_212 s_213))) (checkTerras10BitTree_step_odd 25 12 16384 1073754951 59049 3869882581 rfl (checkTerras10BitTree_step_even 25 11 32768 1073754951 177147 5804823872 rfl s_214 s_215) s_216))) (checkTerras10BitTree_step_odd_prune 25 14 4096 1073744711 6561 1719931411 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 1073744711 19683 2579897117 rfl (checkTerras10BitTree_step_even 25 12 16384 1073744711 59049 3869845676 rfl s_217 (checkTerras10BitTree_step_even 25 11 32768 1073761095 177147 5804857088 rfl s_218 s_219)) s_220))) (checkTerras10BitTree_step_odd_prune 25 15 2048 1073743687 2187 1146619847 rfl rfl rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 1073743687 6561 1719929771 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 1073743687 19683 2579894657 rfl (checkTerras10BitTree_step_even 25 12 16384 1073743687 59049 3869841986 rfl s_221 (checkTerras10BitTree_step_odd 25 11 32768 1073760071 177147 5804851553 rfl s_222 s_223)) s_224))))))))

end ValleyTwoPowThirtyOnePartThreeZeroPNT

end
