module

public import Collatz.BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

/-!
# Valley Floor Terras-10 Slice 10/12 (`base = 1073741824`, `W = 30`)

100% pure-kernel reduction slice (`2` branch theorem(s), `1546150` `T10` steps, `fuel = 25`).
-/

@[expose] public section

open BirkhoffSturmianThreeHundredSixAndFiveThousandFiveHundredRouteCZeroPNT

namespace ValleyTwoPowThirtyOnePartTenZeroPNT

private theorem s_0 : checkTerras10BitTree 25 11 65536 1073746127 531441 8707164254 = true := rfl
private theorem s_1 : checkTerras10BitTree 25 11 65536 1073778895 177147 2902476658 = true := rfl
private theorem s_2 : checkTerras10BitTree 25 12 32768 1073762511 59049 1934954914 = true := rfl
private theorem s_3 : checkTerras10BitTree 25 13 16384 1073754319 19683 1289960101 = true := rfl
private theorem s_4 : checkTerras10BitTree 25 13 16384 1073744079 19683 1289947799 = true := rfl
private theorem s_5 : checkTerras10BitTree 25 12 32768 1073752271 59049 1934936461 = true := rfl
private theorem s_6 : checkTerras10BitTree 25 11 65536 1073768655 531441 8707346936 = true := rfl
private theorem s_7 : checkTerras10BitTree 25 11 65536 1073801423 177147 2902537552 = true := rfl
private theorem s_8 : checkTerras10BitTree 25 10 131072 1073748175 4782969 39182313869 = true := rfl
private theorem s_9 : checkTerras10BitTree 25 10 131072 1073813711 1594323 13061568451 = true := rfl
private theorem s_10 : checkTerras10BitTree 25 11 65536 1073780943 531441 8707446580 = true := rfl
private theorem s_11 : checkTerras10BitTree 25 11 65536 1073764559 531441 8707313720 = true := rfl
private theorem s_12 : checkTerras10BitTree 25 11 65536 1073797327 177147 2902526480 = true := rfl
private theorem s_13 : checkTerras10BitTree 25 12 32768 1073756367 59049 1934943842 = true := rfl
private theorem s_14 : checkTerras10BitTree 25 11 65536 1073772751 177147 2902460050 = true := rfl
private theorem s_15 : checkTerras10BitTree 25 11 65536 1073805519 531441 8707645871 = true := rfl
private theorem s_16 : checkTerras10BitTree 25 11 65536 1073745103 177147 2902385317 = true := rfl
private theorem s_17 : checkTerras10BitTree 25 11 65536 1073777871 531441 8707421672 = true := rfl
private theorem s_18 : checkTerras10BitTree 25 12 32768 1073761487 59049 1934953069 = true := rfl
private theorem s_19 : checkTerras10BitTree 25 13 16384 1073753295 19683 1289958871 = true := rfl
private theorem s_20 : checkTerras10BitTree 25 12 32768 1073746639 59049 1934926312 = true := rfl
private theorem s_21 : checkTerras10BitTree 25 11 65536 1073763023 177147 2902433755 = true := rfl
private theorem s_22 : checkTerras10BitTree 25 11 65536 1073795791 531441 8707566986 = true := rfl
private theorem s_23 : checkTerras10BitTree 25 13 16384 1073754831 19683 1289960716 = true := rfl
private theorem s_24 : checkTerras10BitTree 25 13 16384 1073744591 19683 1289948414 = true := rfl
private theorem s_25 : checkTerras10BitTree 25 11 65536 1073752783 531441 8707218227 = true := rfl
private theorem s_26 : checkTerras10BitTree 25 11 65536 1073785551 177147 2902494649 = true := rfl
private theorem s_27 : checkTerras10BitTree 25 12 32768 1073769167 59049 1934966908 = true := rfl
private theorem s_28 : checkTerras10BitTree 25 11 65536 1073748687 531441 8707185011 = true := rfl
private theorem s_29 : checkTerras10BitTree 25 11 65536 1073781455 177147 2902483577 = true := rfl
private theorem s_30 : checkTerras10BitTree 25 11 65536 1073765071 531441 8707317871 = true := rfl
private theorem s_31 : checkTerras10BitTree 25 10 131072 1073797839 4782969 39184126163 = true := rfl
private theorem s_32 : checkTerras10BitTree 25 10 131072 1073863375 1594323 13062172549 = true := rfl
private theorem s_33 : checkTerras10BitTree 25 11 65536 1073756879 177147 2902417147 = true := rfl
private theorem s_34 : checkTerras10BitTree 25 11 65536 1073789647 531441 8707517162 = true := rfl
private theorem s_35 : checkTerras10BitTree 25 12 32768 1073773263 59049 1934974289 = true := rfl
private theorem s_36 : checkTerras10BitTree 25 10 131072 1073743567 4782969 39182145713 = true := rfl
private theorem s_37 : checkTerras10BitTree 25 10 131072 1073809103 1594323 13061512399 = true := rfl
private theorem s_38 : checkTerras10BitTree 25 11 65536 1073776335 531441 8707409212 = true := rfl
private theorem s_39 : checkTerras10BitTree 25 11 65536 1073759951 531441 8707276352 = true := rfl
private theorem s_40 : checkTerras10BitTree 25 11 65536 1073792719 177147 2902514024 = true := rfl
private theorem s_41 : checkTerras10BitTree 25 12 32768 1073751759 59049 1934935538 = true := rfl
private theorem s_42 : checkTerras10BitTree 25 11 65536 1073768143 177147 2902447594 = true := rfl
private theorem s_43 : checkTerras10BitTree 25 11 65536 1073800911 531441 8707608503 = true := rfl
private theorem s_44 : checkTerras10BitTree 25 12 32768 1073747663 59049 1934928157 = true := rfl
private theorem s_45 : checkTerras10BitTree 25 11 65536 1073764047 531441 8707309568 = true := rfl
private theorem s_46 : checkTerras10BitTree 25 11 65536 1073796815 177147 2902525096 = true := rfl
private theorem s_47 : checkTerras10BitTree 25 13 16384 1073755855 19683 1289961946 = true := rfl
private theorem s_48 : checkTerras10BitTree 25 11 65536 1073745615 531441 8707160099 = true := rfl
private theorem s_49 : checkTerras10BitTree 25 11 65536 1073778383 177147 2902475273 = true := rfl
private theorem s_50 : checkTerras10BitTree 25 11 65536 1073761999 531441 8707292959 = true := rfl
private theorem s_51 : checkTerras10BitTree 25 10 131072 1073794767 4782969 39184014059 = true := rfl
private theorem s_52 : checkTerras10BitTree 25 10 131072 1073860303 1594323 13062135181 = true := rfl
private theorem s_53 : checkTerras10BitTree 25 11 65536 1073753807 177147 2902408843 = true := rfl
private theorem s_54 : checkTerras10BitTree 25 11 65536 1073786575 531441 8707492250 = true := rfl
private theorem s_55 : checkTerras10BitTree 25 12 32768 1073770191 59049 1934968753 = true := rfl
private theorem s_56 : checkTerras10BitTree 25 10 131072 1073749711 4782969 39182369912 = true := rfl
private theorem s_57 : checkTerras10BitTree 25 10 131072 1073815247 1594323 13061587132 = true := rfl
private theorem s_58 : checkTerras10BitTree 25 11 65536 1073782479 531441 8707459034 = true := rfl
private theorem s_59 : checkTerras10BitTree 25 9 262144 1073766095 14348907 58774451674 = true := rfl
private theorem s_60 : checkTerras10BitTree 25 9 262144 1073897167 43046721 176344878383 = true := rfl
private theorem s_61 : checkTerras10BitTree 25 10 131072 1073831631 4782969 39185359267 = true := rfl
private theorem s_62 : checkTerras10BitTree 25 10 131072 1073798863 4782969 39184163525 = true := rfl
private theorem s_63 : checkTerras10BitTree 25 10 131072 1073864399 1594323 13062185003 = true := rfl
private theorem s_64 : checkTerras10BitTree 25 11 65536 1073757903 531441 8707259744 = true := rfl
private theorem s_65 : checkTerras10BitTree 25 11 65536 1073790671 177147 2902508488 = true := rfl
private theorem s_66 : checkTerras10BitTree 25 11 65536 1073774287 531441 8707392604 = true := rfl
private theorem s_67 : checkTerras10BitTree 25 10 131072 1073807055 1594323 13061487487 = true := rfl
private theorem s_68 : checkTerras10BitTree 25 10 131072 1073872591 4782969 39186853946 = true := rfl
private theorem s_69 : checkTerras10BitTree 25 13 16384 1073744335 19683 1289948107 = true := rfl
private theorem s_70 : checkTerras10BitTree 25 12 32768 1073752527 59049 1934936923 = true := rfl
private theorem s_71 : checkTerras10BitTree 25 11 65536 1073768911 531441 8707349015 = true := rfl
private theorem s_72 : checkTerras10BitTree 25 11 65536 1073801679 177147 2902538245 = true := rfl
private theorem s_73 : checkTerras10BitTree 25 12 32768 1073743311 59049 1934920315 = true := rfl
private theorem s_74 : checkTerras10BitTree 25 11 65536 1073759695 531441 8707274279 = true := rfl
private theorem s_75 : checkTerras10BitTree 25 11 65536 1073792463 177147 2902513333 = true := rfl
private theorem s_76 : checkTerras10BitTree 25 13 16384 1073751503 19683 1289956718 = true := rfl
private theorem s_77 : checkTerras10BitTree 25 12 32768 1073747407 59049 1934927696 = true := rfl
private theorem s_78 : checkTerras10BitTree 25 11 65536 1073763791 177147 2902435831 = true := rfl
private theorem s_79 : checkTerras10BitTree 25 11 65536 1073796559 531441 8707573214 = true := rfl
private theorem s_80 : checkTerras10BitTree 25 11 65536 1073755599 531441 8707241063 = true := rfl
private theorem s_81 : checkTerras10BitTree 25 11 65536 1073788367 177147 2902502261 = true := rfl
private theorem s_82 : checkTerras10BitTree 25 11 65536 1073771983 531441 8707373923 = true := rfl
private theorem s_83 : checkTerras10BitTree 25 10 131072 1073804751 4782969 39184378397 = true := rfl
private theorem s_84 : checkTerras10BitTree 25 10 131072 1073870287 1594323 13062256627 = true := rfl
private theorem s_85 : checkTerras10BitTree 25 13 16384 1073745359 19683 1289949337 = true := rfl
private theorem s_86 : checkTerras10BitTree 25 12 32768 1073753551 59049 1934938768 = true := rfl
private theorem s_87 : checkTerras10BitTree 25 11 65536 1073769935 177147 2902452439 = true := rfl
private theorem s_88 : checkTerras10BitTree 25 11 65536 1073802703 531441 8707623038 = true := rfl
private theorem s_89 : checkTerras10BitTree 25 11 65536 1073742047 531441 8707131166 = true := rfl
private theorem s_90 : checkTerras10BitTree 25 10 131072 1073774815 1594323 13061095330 = true := rfl
private theorem s_91 : checkTerras10BitTree 25 10 131072 1073840351 4782969 39185677475 = true := rfl
private theorem s_92 : checkTerras10BitTree 25 11 65536 1073758431 177147 2902421342 = true := rfl
private theorem s_93 : checkTerras10BitTree 25 11 65536 1073791199 531441 8707529747 = true := rfl
private theorem s_94 : checkTerras10BitTree 25 12 32768 1073750239 59049 1934932799 = true := rfl
private theorem s_95 : checkTerras10BitTree 25 11 65536 1073766623 531441 8707330457 = true := rfl
private theorem s_96 : checkTerras10BitTree 25 11 65536 1073799391 177147 2902532059 = true := rfl
private theorem s_97 : checkTerras10BitTree 25 12 32768 1073746143 59049 1934925418 = true := rfl
private theorem s_98 : checkTerras10BitTree 25 11 65536 1073762527 177147 2902432414 = true := rfl
private theorem s_99 : checkTerras10BitTree 25 11 65536 1073795295 531441 8707562963 = true := rfl
private theorem s_100 : checkTerras10BitTree 25 13 16384 1073754335 19683 1289960120 = true := rfl
private theorem s_101 : checkTerras10BitTree 25 13 16384 1073748191 19683 1289952739 = true := rfl
private theorem s_102 : checkTerras10BitTree 25 12 32768 1073756383 59049 1934943871 = true := rfl
private theorem s_103 : checkTerras10BitTree 25 11 65536 1073772767 531441 8707380281 = true := rfl
private theorem s_104 : checkTerras10BitTree 25 11 65536 1073805535 177147 2902548667 = true := rfl
private theorem s_105 : checkTerras10BitTree 25 13 16384 1073747167 19683 1289951509 = true := rfl
private theorem s_106 : checkTerras10BitTree 25 12 32768 1073755359 59049 1934942026 = true := rfl
private theorem s_107 : checkTerras10BitTree 25 11 65536 1073771743 177147 2902457326 = true := rfl
private theorem s_108 : checkTerras10BitTree 25 11 65536 1073804511 531441 8707637699 = true := rfl
private theorem s_109 : checkTerras10BitTree 25 13 16384 1073742303 19683 1289945665 = true := rfl
private theorem s_110 : checkTerras10BitTree 25 12 32768 1073750495 59049 1934933260 = true := rfl
private theorem s_111 : checkTerras10BitTree 25 11 65536 1073766879 177147 2902444177 = true := rfl
private theorem s_112 : checkTerras10BitTree 25 11 65536 1073799647 531441 8707598252 = true := rfl
private theorem s_113 : checkTerras10BitTree 25 11 65536 1073746399 531441 8707166455 = true := rfl
private theorem s_114 : checkTerras10BitTree 25 10 131072 1073779167 4782969 39183444791 = true := rfl
private theorem s_115 : checkTerras10BitTree 25 10 131072 1073844703 1594323 13061945425 = true := rfl
private theorem s_116 : checkTerras10BitTree 25 11 65536 1073762783 177147 2902433105 = true := rfl
private theorem s_117 : checkTerras10BitTree 25 11 65536 1073795551 531441 8707565036 = true := rfl
private theorem s_118 : checkTerras10BitTree 25 12 32768 1073754591 59049 1934940641 = true := rfl
private theorem s_119 : checkTerras10BitTree 25 11 65536 1073770975 531441 8707365746 = true := rfl
private theorem s_120 : checkTerras10BitTree 25 11 65536 1073803743 177147 2902543822 = true := rfl
private theorem s_121 : checkTerras10BitTree 25 11 65536 1073744351 531441 8707149847 = true := rfl
private theorem s_122 : checkTerras10BitTree 25 10 131072 1073777119 4782969 39183370055 = true := rfl
private theorem s_123 : checkTerras10BitTree 25 10 131072 1073842655 1594323 13061920513 = true := rfl
private theorem s_124 : checkTerras10BitTree 25 11 65536 1073760735 177147 2902427569 = true := rfl
private theorem s_125 : checkTerras10BitTree 25 11 65536 1073793503 531441 8707548428 = true := rfl
private theorem s_126 : checkTerras10BitTree 25 11 65536 1073752543 531441 8707216277 = true := rfl
private theorem s_127 : checkTerras10BitTree 25 10 131072 1073785311 4782969 39183668990 = true := rfl
private theorem s_128 : checkTerras10BitTree 25 10 131072 1073850847 1594323 13062020158 = true := rfl
private theorem s_129 : checkTerras10BitTree 25 10 131072 1073768927 1594323 13061023706 = true := rfl
private theorem s_130 : checkTerras10BitTree 25 10 131072 1073834463 4782969 39185462603 = true := rfl
private theorem s_131 : checkTerras10BitTree 25 9 262144 1073801695 14348907 58776400291 = true := rfl
private theorem s_132 : checkTerras10BitTree 25 9 262144 1073932767 43046721 176350724234 = true := rfl
private theorem s_133 : checkTerras10BitTree 25 10 131072 1073867231 4782969 39186658345 = true := rfl
private theorem s_134 : checkTerras10BitTree 25 11 65536 1073748447 177147 2902394354 = true := rfl
private theorem s_135 : checkTerras10BitTree 25 11 65536 1073781215 531441 8707448783 = true := rfl
private theorem s_136 : checkTerras10BitTree 25 10 131072 1073764831 1594323 13060973884 = true := rfl
private theorem s_137 : checkTerras10BitTree 25 10 131072 1073830367 4782969 39185313137 = true := rfl
private theorem s_138 : checkTerras10BitTree 25 11 65536 1073797599 531441 8707581643 = true := rfl
private theorem s_139 : checkTerras10BitTree 25 11 65536 1073756639 531441 8707249493 = true := rfl
private theorem s_140 : checkTerras10BitTree 25 11 65536 1073789407 177147 2902505071 = true := rfl
private theorem s_141 : checkTerras10BitTree 25 12 32768 1073773023 59049 1934973856 = true := rfl
private theorem s_142 : checkTerras10BitTree 25 12 32768 1073743327 59049 1934920343 = true := rfl
private theorem s_143 : checkTerras10BitTree 25 11 65536 1073759711 531441 8707274405 = true := rfl
private theorem s_144 : checkTerras10BitTree 25 11 65536 1073792479 177147 2902513375 = true := rfl
private theorem s_145 : checkTerras10BitTree 25 11 65536 1073751519 177147 2902402658 = true := rfl
private theorem s_146 : checkTerras10BitTree 25 11 65536 1073784287 531441 8707473695 = true := rfl
private theorem s_147 : checkTerras10BitTree 25 10 131072 1073767903 1594323 13061011252 = true := rfl
private theorem s_148 : checkTerras10BitTree 25 10 131072 1073833439 4782969 39185425241 = true := rfl
private theorem s_149 : checkTerras10BitTree 25 11 65536 1073800671 531441 8707606555 = true := rfl
private theorem s_150 : checkTerras10BitTree 25 13 16384 1073747423 19683 1289951816 = true := rfl
private theorem s_151 : checkTerras10BitTree 25 11 65536 1073755615 177147 2902413730 = true := rfl
private theorem s_152 : checkTerras10BitTree 25 11 65536 1073788383 531441 8707506911 = true := rfl
private theorem s_153 : checkTerras10BitTree 25 12 32768 1073771999 59049 1934972011 = true := rfl
private theorem s_154 : checkTerras10BitTree 25 12 32768 1073749471 59049 1934931415 = true := rfl
private theorem s_155 : checkTerras10BitTree 25 11 65536 1073765855 531441 8707324229 = true := rfl
private theorem s_156 : checkTerras10BitTree 25 11 65536 1073798623 177147 2902529983 = true := rfl
private theorem s_157 : checkTerras10BitTree 25 13 16384 1073757663 19683 1289964118 = true := rfl
private theorem s_158 : checkTerras10BitTree 25 11 65536 1073742815 177147 2902379131 = true := rfl
private theorem s_159 : checkTerras10BitTree 25 11 65536 1073775583 531441 8707403114 = true := rfl
private theorem s_160 : checkTerras10BitTree 25 12 32768 1073759199 59049 1934948945 = true := rfl
private theorem s_161 : checkTerras10BitTree 25 11 65536 1073751007 531441 8707203823 = true := rfl
private theorem s_162 : checkTerras10BitTree 25 10 131072 1073783775 4782969 39183612947 = true := rfl
private theorem s_163 : checkTerras10BitTree 25 10 131072 1073849311 1594323 13062001477 = true := rfl
private theorem s_164 : checkTerras10BitTree 25 11 65536 1073767391 177147 2902445561 = true := rfl
private theorem s_165 : checkTerras10BitTree 25 11 65536 1073800159 531441 8707602404 = true := rfl
private theorem s_166 : checkTerras10BitTree 25 13 16384 1073746911 19683 1289951201 = true := rfl
private theorem s_167 : checkTerras10BitTree 25 12 32768 1073755103 59049 1934941564 = true := rfl
private theorem s_168 : checkTerras10BitTree 25 11 65536 1073771487 177147 2902456633 = true := rfl
private theorem s_169 : checkTerras10BitTree 25 11 65536 1073804255 531441 8707635620 = true := rfl
private theorem s_170 : checkTerras10BitTree 25 11 65536 1073748959 177147 2902395739 = true := rfl
private theorem s_171 : checkTerras10BitTree 25 11 65536 1073781727 531441 8707452938 = true := rfl
private theorem s_172 : checkTerras10BitTree 25 12 32768 1073765343 59049 1934960017 = true := rfl
private theorem s_173 : checkTerras10BitTree 25 13 16384 1073757151 19683 1289963503 = true := rfl
private theorem s_174 : checkTerras10BitTree 25 11 65536 1073747935 531441 8707178915 = true := rfl
private theorem s_175 : checkTerras10BitTree 25 11 65536 1073780703 177147 2902481545 = true := rfl
private theorem s_176 : checkTerras10BitTree 25 12 32768 1073764319 59049 1934958172 = true := rfl
private theorem s_177 : checkTerras10BitTree 25 13 16384 1073756127 19683 1289962273 = true := rfl

/-- Pure-kernel Terras-10 branch certificate (`rem = 21`, `773356` `T10` steps). -/
theorem w30_br_1958 : checkTerras10BitTree 25 21 64 1073741839 81 1358954516 = true :=
  (checkTerras10BitTree_step_even_prune 25 20 64 1073741839 81 1358954516 rfl rfl rfl (checkTerras10BitTree_step_even_prune 25 19 128 1073741903 243 2038431896 rfl rfl rfl (checkTerras10BitTree_step_odd 25 18 256 1073742031 729 3057648209 rfl (checkTerras10BitTree_step_even 25 17 512 1073742031 2187 4586472314 rfl (checkTerras10BitTree_step_odd 25 16 1024 1073742031 2187 2293236157 rfl (checkTerras10BitTree_step_even 25 15 2048 1073742031 6561 3439854236 rfl (checkTerras10BitTree_step_even_prune 25 14 4096 1073742031 6561 1719927118 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 1073746127 19683 2579900519 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073746127 59049 3869850779 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073746127 177147 5804776169 rfl s_0 s_1) s_2) s_3)) (checkTerras10BitTree_step_even 25 14 4096 1073744079 19683 5159791196 rfl (checkTerras10BitTree_step_even 25 13 8192 1073744079 19683 2579895598 rfl s_4 (checkTerras10BitTree_step_even 25 12 16384 1073752271 59049 3869872922 rfl s_5 (checkTerras10BitTree_step_odd 25 11 32768 1073768655 177147 5804897957 rfl s_6 s_7))) (checkTerras10BitTree_step_odd 25 13 8192 1073748175 59049 7739716319 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073748175 177147 11609574479 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073748175 531441 17414361719 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073748175 1594323 26121542579 rfl s_8 s_9) s_10) (checkTerras10BitTree_step_odd 25 11 32768 1073764559 177147 5804875813 rfl s_11 s_12)) (checkTerras10BitTree_step_even 25 12 16384 1073756367 59049 3869887684 rfl s_13 (checkTerras10BitTree_step_even 25 11 32768 1073772751 177147 5804920100 rfl s_14 s_15))))) (checkTerras10BitTree_step_even_prune 25 15 2048 1073743055 2187 1146619172 rfl rfl rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 1073745103 6561 1719932039 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 1073745103 19683 2579898059 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073745103 59049 3869847089 rfl (checkTerras10BitTree_step_even 25 11 32768 1073745103 177147 5804770634 rfl s_16 s_17) s_18) s_19)))) (checkTerras10BitTree_step_even 25 16 1024 1073742543 6561 6879711752 rfl (checkTerras10BitTree_step_even 25 15 2048 1073742543 6561 3439855876 rfl (checkTerras10BitTree_step_even_prune 25 14 4096 1073742543 6561 1719927938 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 1073746639 19683 2579901749 rfl (checkTerras10BitTree_step_even 25 12 16384 1073746639 59049 3869852624 rfl s_20 (checkTerras10BitTree_step_even 25 11 32768 1073763023 177147 5804867510 rfl s_21 s_22)) s_23)) (checkTerras10BitTree_step_even 25 14 4096 1073744591 19683 5159793656 rfl (checkTerras10BitTree_step_even 25 13 8192 1073744591 19683 2579896828 rfl s_24 (checkTerras10BitTree_step_odd 25 12 16384 1073752783 59049 3869874767 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073752783 177147 5804812151 rfl s_25 s_26) s_27)) (checkTerras10BitTree_step_odd 25 13 8192 1073748687 59049 7739720009 rfl (checkTerras10BitTree_step_even 25 12 16384 1073748687 177147 11609580014 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073748687 177147 5804790007 rfl s_28 s_29) (checkTerras10BitTree_step_even 25 11 32768 1073765071 531441 17414635742 rfl s_30 (checkTerras10BitTree_step_odd 25 10 65536 1073797839 1594323 26122750775 rfl s_31 s_32))) (checkTerras10BitTree_step_odd 25 12 16384 1073756879 59049 3869889529 rfl (checkTerras10BitTree_step_even 25 11 32768 1073756879 177147 5804834294 rfl s_33 s_34) s_35)))) (checkTerras10BitTree_step_even 25 15 2048 1073743567 19683 10319577470 rfl (checkTerras10BitTree_step_odd 25 14 4096 1073743567 19683 5159788735 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073743567 59049 7739683103 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073743567 177147 11609524655 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073743567 531441 17414286983 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073743567 1594323 26121430475 rfl s_36 s_37) s_38) (checkTerras10BitTree_step_odd 25 11 32768 1073759951 177147 5804850901 rfl s_39 s_40)) (checkTerras10BitTree_step_even 25 12 16384 1073751759 59049 3869871076 rfl s_41 (checkTerras10BitTree_step_even 25 11 32768 1073768143 177147 5804895188 rfl s_42 s_43))) (checkTerras10BitTree_step_odd 25 13 8192 1073747663 19683 2579904209 rfl (checkTerras10BitTree_step_even 25 12 16384 1073747663 59049 3869856314 rfl s_44 (checkTerras10BitTree_step_odd 25 11 32768 1073764047 177147 5804873045 rfl s_45 s_46)) s_47)) (checkTerras10BitTree_step_even 25 14 4096 1073745615 59049 15479395730 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073745615 59049 7739697865 rfl (checkTerras10BitTree_step_even 25 12 16384 1073745615 177147 11609546798 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073745615 177147 5804773399 rfl s_48 s_49) (checkTerras10BitTree_step_even 25 11 32768 1073761999 531441 17414585918 rfl s_50 (checkTerras10BitTree_step_odd 25 10 65536 1073794767 1594323 26122676039 rfl s_51 s_52))) (checkTerras10BitTree_step_odd 25 12 16384 1073753807 59049 3869878457 rfl (checkTerras10BitTree_step_even 25 11 32768 1073753807 177147 5804817686 rfl s_53 s_54) s_55)) (checkTerras10BitTree_step_odd 25 13 8192 1073749711 177147 23219182169 rfl (checkTerras10BitTree_step_even 25 12 16384 1073749711 531441 34828773254 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073749711 531441 17414386627 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073749711 1594323 26121579941 rfl s_56 s_57) s_58) (checkTerras10BitTree_step_odd 25 11 32768 1073766095 1594323 52243957043 rfl (checkTerras10BitTree_step_odd 25 10 65536 1073766095 4782969 78365935565 rfl (checkTerras10BitTree_step_even 25 9 131072 1073766095 14348907 117548903348 rfl s_59 s_60) s_61) (checkTerras10BitTree_step_odd 25 10 65536 1073798863 1594323 26122775683 rfl s_62 s_63))) (checkTerras10BitTree_step_even 25 12 16384 1073757903 177147 11609679658 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073757903 177147 5804839829 rfl s_64 s_65) (checkTerras10BitTree_step_even 25 11 32768 1073774287 531441 17414785208 rfl s_66 (checkTerras10BitTree_step_even 25 10 65536 1073807055 1594323 26122974974 rfl s_67 s_68)))))))) (checkTerras10BitTree_step_odd_prune 25 17 512 1073742287 729 1528824469 rfl rfl rfl (checkTerras10BitTree_step_even 25 16 1024 1073742287 2187 2293236704 rfl (checkTerras10BitTree_step_even_prune 25 15 2048 1073742287 2187 1146618352 rfl rfl rfl (checkTerras10BitTree_step_odd_prune 25 14 4096 1073744335 6561 1719930809 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 1073744335 19683 2579896214 rfl s_69 (checkTerras10BitTree_step_even 25 12 16384 1073752527 59049 3869873846 rfl s_70 (checkTerras10BitTree_step_odd 25 11 32768 1073768911 177147 5804899343 rfl s_71 s_72))))) (checkTerras10BitTree_step_odd 25 15 2048 1073743311 6561 3439858337 rfl (checkTerras10BitTree_step_even 25 14 4096 1073743311 19683 5159787506 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073743311 19683 2579893753 rfl (checkTerras10BitTree_step_even 25 12 16384 1073743311 59049 3869840630 rfl s_73 (checkTerras10BitTree_step_odd 25 11 32768 1073759695 177147 5804849519 rfl s_74 s_75)) s_76) (checkTerras10BitTree_step_even 25 13 8192 1073747407 59049 7739710784 rfl (checkTerras10BitTree_step_even 25 12 16384 1073747407 59049 3869855392 rfl s_77 (checkTerras10BitTree_step_even 25 11 32768 1073763791 177147 5804871662 rfl s_78 s_79)) (checkTerras10BitTree_step_even 25 12 16384 1073755599 177147 11609654750 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073755599 177147 5804827375 rfl s_80 s_81) (checkTerras10BitTree_step_even 25 11 32768 1073771983 531441 17414747846 rfl s_82 (checkTerras10BitTree_step_odd 25 10 65536 1073804751 1594323 26122918931 rfl s_83 s_84))))) (checkTerras10BitTree_step_odd_prune 25 14 4096 1073745359 6561 1719932449 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 1073745359 19683 2579898674 rfl s_85 (checkTerras10BitTree_step_even 25 12 16384 1073753551 59049 3869877536 rfl s_86 (checkTerras10BitTree_step_even 25 11 32768 1073769935 177147 5804904878 rfl s_87 s_88))))))))))

/-- Pure-kernel Terras-10 branch certificate (`rem = 20`, `772794` `T10` steps). -/
theorem w30_br_3534 : checkTerras10BitTree 25 20 128 1073741919 243 2038431926 = true :=
  (checkTerras10BitTree_step_even_prune 25 19 128 1073741919 243 2038431926 rfl rfl rfl (checkTerras10BitTree_step_even 25 18 256 1073742047 729 3057648254 rfl (checkTerras10BitTree_step_odd_prune 25 17 512 1073742047 729 1528824127 rfl rfl rfl (checkTerras10BitTree_step_odd 25 16 1024 1073742047 2187 2293236191 rfl (checkTerras10BitTree_step_odd 25 15 2048 1073742047 6561 3439854287 rfl (checkTerras10BitTree_step_odd 25 14 4096 1073742047 19683 5159781431 rfl (checkTerras10BitTree_step_odd 25 13 8192 1073742047 59049 7739672147 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073742047 177147 11609508221 rfl (checkTerras10BitTree_step_even 25 11 32768 1073742047 531441 17414262332 rfl s_89 (checkTerras10BitTree_step_even 25 10 65536 1073774815 1594323 26122190660 rfl s_90 s_91)) (checkTerras10BitTree_step_even 25 11 32768 1073758431 177147 5804842684 rfl s_92 s_93)) (checkTerras10BitTree_step_even 25 12 16384 1073750239 59049 3869865598 rfl s_94 (checkTerras10BitTree_step_odd 25 11 32768 1073766623 177147 5804886971 rfl s_95 s_96))) (checkTerras10BitTree_step_odd 25 13 8192 1073746143 19683 2579900557 rfl (checkTerras10BitTree_step_even 25 12 16384 1073746143 59049 3869850836 rfl s_97 (checkTerras10BitTree_step_even 25 11 32768 1073762527 177147 5804864828 rfl s_98 s_99)) s_100)) (checkTerras10BitTree_step_even_prune 25 14 4096 1073744095 6561 1719930424 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 1073748191 19683 2579905478 rfl s_101 (checkTerras10BitTree_step_even 25 12 16384 1073756383 59049 3869887742 rfl s_102 (checkTerras10BitTree_step_odd 25 11 32768 1073772767 177147 5804920187 rfl s_103 s_104))))) (checkTerras10BitTree_step_odd_prune 25 15 2048 1073743071 2187 1146619189 rfl rfl rfl (checkTerras10BitTree_step_even_prune 25 14 4096 1073743071 6561 1719928784 rfl rfl rfl (checkTerras10BitTree_step_even 25 13 8192 1073747167 19683 2579903018 rfl s_105 (checkTerras10BitTree_step_even 25 12 16384 1073755359 59049 3869884052 rfl s_106 (checkTerras10BitTree_step_even 25 11 32768 1073771743 177147 5804914652 rfl s_107 s_108))))))) (checkTerras10BitTree_step_odd 25 17 512 1073742303 2187 4586473475 rfl (checkTerras10BitTree_step_odd 25 16 1024 1073742303 6561 6879710213 rfl (checkTerras10BitTree_step_even 25 15 2048 1073742303 19683 10319565320 rfl (checkTerras10BitTree_step_even 25 14 4096 1073742303 19683 5159782660 rfl (checkTerras10BitTree_step_even 25 13 8192 1073742303 19683 2579891330 rfl s_109 (checkTerras10BitTree_step_even 25 12 16384 1073750495 59049 3869866520 rfl s_110 (checkTerras10BitTree_step_even 25 11 32768 1073766879 177147 5804888354 rfl s_111 s_112))) (checkTerras10BitTree_step_odd 25 13 8192 1073746399 59049 7739703515 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073746399 177147 11609555273 rfl (checkTerras10BitTree_step_even 25 11 32768 1073746399 531441 17414332910 rfl s_113 (checkTerras10BitTree_step_odd 25 10 65536 1073779167 1594323 26122296527 rfl s_114 s_115)) (checkTerras10BitTree_step_even 25 11 32768 1073762783 177147 5804866210 rfl s_116 s_117)) (checkTerras10BitTree_step_even 25 12 16384 1073754591 59049 3869881282 rfl s_118 (checkTerras10BitTree_step_odd 25 11 32768 1073770975 177147 5804910497 rfl s_119 s_120)))) (checkTerras10BitTree_step_odd 25 14 4096 1073744351 59049 15479377505 rfl (checkTerras10BitTree_step_even 25 13 8192 1073744351 177147 23219066258 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073744351 177147 11609533129 rfl (checkTerras10BitTree_step_even 25 11 32768 1073744351 531441 17414299694 rfl s_121 (checkTerras10BitTree_step_odd 25 10 65536 1073777119 1594323 26122246703 rfl s_122 s_123)) (checkTerras10BitTree_step_even 25 11 32768 1073760735 177147 5804855138 rfl s_124 s_125)) (checkTerras10BitTree_step_even 25 12 16384 1073752543 531441 34828865108 rfl (checkTerras10BitTree_step_even 25 11 32768 1073752543 531441 17414432554 rfl s_126 (checkTerras10BitTree_step_odd 25 10 65536 1073785311 1594323 26122445993 rfl s_127 s_128)) (checkTerras10BitTree_step_even 25 11 32768 1073768927 1594323 52244094824 rfl (checkTerras10BitTree_step_even 25 10 65536 1073768927 1594323 26122047412 rfl s_129 s_130) (checkTerras10BitTree_step_odd 25 10 65536 1073801695 4782969 78368533721 rfl (checkTerras10BitTree_step_even 25 9 131072 1073801695 14348907 117552800582 rfl s_131 s_132) s_133)))) (checkTerras10BitTree_step_odd 25 13 8192 1073748447 59049 7739718277 rfl (checkTerras10BitTree_step_even 25 12 16384 1073748447 177147 11609577416 rfl (checkTerras10BitTree_step_even 25 11 32768 1073748447 177147 5804788708 rfl s_134 s_135) (checkTerras10BitTree_step_odd 25 11 32768 1073764831 531441 17414631845 rfl (checkTerras10BitTree_step_even 25 10 65536 1073764831 1594323 26121947768 rfl s_136 s_137) s_138)) (checkTerras10BitTree_step_odd 25 12 16384 1073756639 59049 3869888663 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073756639 177147 5804832995 rfl s_139 s_140) s_141)))) (checkTerras10BitTree_step_odd 25 15 2048 1073743327 6561 3439858387 rfl (checkTerras10BitTree_step_odd 25 14 4096 1073743327 19683 5159787581 rfl (checkTerras10BitTree_step_even 25 13 8192 1073743327 59049 7739681372 rfl (checkTerras10BitTree_step_even 25 12 16384 1073743327 59049 3869840686 rfl s_142 (checkTerras10BitTree_step_odd 25 11 32768 1073759711 177147 5804849603 rfl s_143 s_144)) (checkTerras10BitTree_step_even 25 12 16384 1073751519 177147 11609610632 rfl (checkTerras10BitTree_step_even 25 11 32768 1073751519 177147 5804805316 rfl s_145 s_146) (checkTerras10BitTree_step_odd 25 11 32768 1073767903 531441 17414681669 rfl (checkTerras10BitTree_step_even 25 10 65536 1073767903 1594323 26122022504 rfl s_147 s_148) s_149))) (checkTerras10BitTree_step_even 25 13 8192 1073747423 19683 2579903632 rfl s_150 (checkTerras10BitTree_step_odd 25 12 16384 1073755615 59049 3869884973 rfl (checkTerras10BitTree_step_even 25 11 32768 1073755615 177147 5804827460 rfl s_151 s_152) s_153))) (checkTerras10BitTree_step_even_prune 25 14 4096 1073745375 6561 1719932474 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 1073749471 19683 2579908553 rfl (checkTerras10BitTree_step_even 25 12 16384 1073749471 59049 3869862830 rfl s_154 (checkTerras10BitTree_step_odd 25 11 32768 1073765855 177147 5804882819 rfl s_155 s_156)) s_157)))) (checkTerras10BitTree_step_odd 25 16 1024 1073742815 2187 2293237831 rfl (checkTerras10BitTree_step_odd 25 15 2048 1073742815 6561 3439856747 rfl (checkTerras10BitTree_step_odd 25 14 4096 1073742815 19683 5159785121 rfl (checkTerras10BitTree_step_even 25 13 8192 1073742815 59049 7739677682 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073742815 59049 3869838841 rfl (checkTerras10BitTree_step_even 25 11 32768 1073742815 177147 5804758262 rfl s_158 s_159) s_160) (checkTerras10BitTree_step_odd 25 12 16384 1073751007 177147 11609605097 rfl (checkTerras10BitTree_step_even 25 11 32768 1073751007 531441 17414407646 rfl s_161 (checkTerras10BitTree_step_odd 25 10 65536 1073783775 1594323 26122408631 rfl s_162 s_163)) (checkTerras10BitTree_step_even 25 11 32768 1073767391 177147 5804891122 rfl s_164 s_165))) (checkTerras10BitTree_step_even 25 13 8192 1073746911 19683 2579902402 rfl s_166 (checkTerras10BitTree_step_even 25 12 16384 1073755103 59049 3869883128 rfl s_167 (checkTerras10BitTree_step_even 25 11 32768 1073771487 177147 5804913266 rfl s_168 s_169)))) (checkTerras10BitTree_step_even_prune 25 14 4096 1073744863 6561 1719931654 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 1073748959 19683 2579907323 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073748959 59049 3869860985 rfl (checkTerras10BitTree_step_even 25 11 32768 1073748959 177147 5804791478 rfl s_170 s_171) s_172) s_173))) (checkTerras10BitTree_step_odd_prune 25 15 2048 1073743839 2187 1146620009 rfl rfl rfl (checkTerras10BitTree_step_even_prune 25 14 4096 1073743839 6561 1719930014 rfl rfl rfl (checkTerras10BitTree_step_odd 25 13 8192 1073747935 19683 2579904863 rfl (checkTerras10BitTree_step_odd 25 12 16384 1073747935 59049 3869857295 rfl (checkTerras10BitTree_step_odd 25 11 32768 1073747935 177147 5804785943 rfl s_174 s_175) s_176) s_177)))))))

end ValleyTwoPowThirtyOnePartTenZeroPNT

end
