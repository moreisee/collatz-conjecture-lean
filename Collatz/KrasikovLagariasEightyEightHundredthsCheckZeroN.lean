module

public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeZero
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeTwo

/-!
# Krasikov–Lagarias `γ = 22/25 = 0.880` Check Shard `ZeroN`

Kernel-verified `klMinCheckSub0` leaf-inequality shard covering `1` depth-3 subtrees
(`p222`; `33,445` leaves) of `klMinTree880_t0`.
-/

@[expose] public section

private theorem chk_klMinTree880_t0_b2_c1044 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 26 klMinTree880_t0_b2_c1044 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1045 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 755 klMinTree880_t0_b2_c1045 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1046 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1484 klMinTree880_t0_b2_c1046 = true := rfl

private theorem chk_klMinTree880_t0_b2_n1047 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 26 klMinTree880_t0_b2_n1047 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c1044 chk_klMinTree880_t0_b2_c1045 chk_klMinTree880_t0_b2_c1046

private theorem chk_klMinTree880_t0_b2_c1048 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 269 klMinTree880_t0_b2_c1048 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1049 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 998 klMinTree880_t0_b2_c1049 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1050 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1727 klMinTree880_t0_b2_c1050 = true := rfl

private theorem chk_klMinTree880_t0_b2_n1051 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 269 klMinTree880_t0_b2_n1051 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c1048 chk_klMinTree880_t0_b2_c1049 chk_klMinTree880_t0_b2_c1050

private theorem chk_klMinTree880_t0_b2_c1052 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 512 klMinTree880_t0_b2_c1052 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1053 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1241 klMinTree880_t0_b2_c1053 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1054 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1970 klMinTree880_t0_b2_c1054 = true := rfl

private theorem chk_klMinTree880_t0_b2_n1055 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 512 klMinTree880_t0_b2_n1055 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c1052 chk_klMinTree880_t0_b2_c1053 chk_klMinTree880_t0_b2_c1054

private theorem chk_klMinTree880_t0_b2_n1056 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 26 klMinTree880_t0_b2_n1056 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n1047 chk_klMinTree880_t0_b2_n1051 chk_klMinTree880_t0_b2_n1055

private theorem chk_klMinTree880_t0_b2_c1057 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 107 klMinTree880_t0_b2_c1057 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1058 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 836 klMinTree880_t0_b2_c1058 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1059 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1565 klMinTree880_t0_b2_c1059 = true := rfl

private theorem chk_klMinTree880_t0_b2_n1060 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 107 klMinTree880_t0_b2_n1060 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c1057 chk_klMinTree880_t0_b2_c1058 chk_klMinTree880_t0_b2_c1059

private theorem chk_klMinTree880_t0_b2_c1061 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 350 klMinTree880_t0_b2_c1061 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1062 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 2537 klMinTree880_t0_b2_c1062 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1063 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 4724 klMinTree880_t0_b2_c1063 = true := rfl

private theorem chk_klMinTree880_t0_b2_n1064 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 350 klMinTree880_t0_b2_n1064 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c1061 chk_klMinTree880_t0_b2_c1062 chk_klMinTree880_t0_b2_c1063

private theorem chk_klMinTree880_t0_b2_c1065 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1079 klMinTree880_t0_b2_c1065 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1066 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1808 klMinTree880_t0_b2_c1066 = true := rfl

private theorem chk_klMinTree880_t0_b2_n1067 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 350 klMinTree880_t0_b2_n1067 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n1064 chk_klMinTree880_t0_b2_c1065 chk_klMinTree880_t0_b2_c1066

private theorem chk_klMinTree880_t0_b2_c1068 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 593 klMinTree880_t0_b2_c1068 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1069 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1322 klMinTree880_t0_b2_c1069 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1070 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2051 klMinTree880_t0_b2_c1070 = true := rfl

private theorem chk_klMinTree880_t0_b2_n1071 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 593 klMinTree880_t0_b2_n1071 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c1068 chk_klMinTree880_t0_b2_c1069 chk_klMinTree880_t0_b2_c1070

private theorem chk_klMinTree880_t0_b2_n1072 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 107 klMinTree880_t0_b2_n1072 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n1060 chk_klMinTree880_t0_b2_n1067 chk_klMinTree880_t0_b2_n1071

private theorem chk_klMinTree880_t0_b2_c1073 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 188 klMinTree880_t0_b2_c1073 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1074 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 917 klMinTree880_t0_b2_c1074 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1075 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1646 klMinTree880_t0_b2_c1075 = true := rfl

private theorem chk_klMinTree880_t0_b2_n1076 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 188 klMinTree880_t0_b2_n1076 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c1073 chk_klMinTree880_t0_b2_c1074 chk_klMinTree880_t0_b2_c1075

private theorem chk_klMinTree880_t0_b2_c1077 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 431 klMinTree880_t0_b2_c1077 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1078 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 2618 klMinTree880_t0_b2_c1078 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1079 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 4805 klMinTree880_t0_b2_c1079 = true := rfl

private theorem chk_klMinTree880_t0_b2_n1080 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 431 klMinTree880_t0_b2_n1080 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c1077 chk_klMinTree880_t0_b2_c1078 chk_klMinTree880_t0_b2_c1079

private theorem chk_klMinTree880_t0_b2_c1081 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1160 klMinTree880_t0_b2_c1081 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1082 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1889 klMinTree880_t0_b2_c1082 = true := rfl

private theorem chk_klMinTree880_t0_b2_n1083 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 431 klMinTree880_t0_b2_n1083 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n1080 chk_klMinTree880_t0_b2_c1081 chk_klMinTree880_t0_b2_c1082

private theorem chk_klMinTree880_t0_b2_c1084 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 674 klMinTree880_t0_b2_c1084 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1085 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1403 klMinTree880_t0_b2_c1085 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1086 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2132 klMinTree880_t0_b2_c1086 = true := rfl

private theorem chk_klMinTree880_t0_b2_n1087 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 674 klMinTree880_t0_b2_n1087 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c1084 chk_klMinTree880_t0_b2_c1085 chk_klMinTree880_t0_b2_c1086

private theorem chk_klMinTree880_t0_b2_n1088 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 188 klMinTree880_t0_b2_n1088 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n1076 chk_klMinTree880_t0_b2_n1083 chk_klMinTree880_t0_b2_n1087

private theorem chk_klMinTree880_t0_b2_n1089 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 26 klMinTree880_t0_b2_n1089 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n1056 chk_klMinTree880_t0_b2_n1072 chk_klMinTree880_t0_b2_n1088

private theorem chk_klMinTree880_t0_b2_c1090 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 53 klMinTree880_t0_b2_c1090 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1091 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 782 klMinTree880_t0_b2_c1091 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1092 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1511 klMinTree880_t0_b2_c1092 = true := rfl

private theorem chk_klMinTree880_t0_b2_n1093 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 53 klMinTree880_t0_b2_n1093 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c1090 chk_klMinTree880_t0_b2_c1091 chk_klMinTree880_t0_b2_c1092

private theorem chk_klMinTree880_t0_b2_c1094 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 296 klMinTree880_t0_b2_c1094 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1095 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1025 klMinTree880_t0_b2_c1095 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1096 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 1754 klMinTree880_t0_b2_c1096 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1097 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 3941 klMinTree880_t0_b2_c1097 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1098 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 6128 klMinTree880_t0_b2_c1098 = true := rfl

private theorem chk_klMinTree880_t0_b2_n1099 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1754 klMinTree880_t0_b2_n1099 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c1096 chk_klMinTree880_t0_b2_c1097 chk_klMinTree880_t0_b2_c1098

private theorem chk_klMinTree880_t0_b2_n1100 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 296 klMinTree880_t0_b2_n1100 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c1094 chk_klMinTree880_t0_b2_c1095 chk_klMinTree880_t0_b2_n1099

private theorem chk_klMinTree880_t0_b2_c1101 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 539 klMinTree880_t0_b2_c1101 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1102 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1268 klMinTree880_t0_b2_c1102 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1103 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1997 klMinTree880_t0_b2_c1103 = true := rfl

private theorem chk_klMinTree880_t0_b2_n1104 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 539 klMinTree880_t0_b2_n1104 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c1101 chk_klMinTree880_t0_b2_c1102 chk_klMinTree880_t0_b2_c1103

private theorem chk_klMinTree880_t0_b2_n1105 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 53 klMinTree880_t0_b2_n1105 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n1093 chk_klMinTree880_t0_b2_n1100 chk_klMinTree880_t0_b2_n1104

private theorem chk_klMinTree880_t0_b2_c1106 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 134 klMinTree880_t0_b2_c1106 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1107 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 863 klMinTree880_t0_b2_c1107 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1108 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1592 klMinTree880_t0_b2_c1108 = true := rfl

private theorem chk_klMinTree880_t0_b2_n1109 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 134 klMinTree880_t0_b2_n1109 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c1106 chk_klMinTree880_t0_b2_c1107 chk_klMinTree880_t0_b2_c1108

private theorem chk_klMinTree880_t0_b2_c1110 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 377 klMinTree880_t0_b2_c1110 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1111 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1106 klMinTree880_t0_b2_c1111 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1112 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1835 klMinTree880_t0_b2_c1112 = true := rfl

private theorem chk_klMinTree880_t0_b2_n1113 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 377 klMinTree880_t0_b2_n1113 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c1110 chk_klMinTree880_t0_b2_c1111 chk_klMinTree880_t0_b2_c1112

private theorem chk_klMinTree880_t0_b2_c1114 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 620 klMinTree880_t0_b2_c1114 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1115 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1349 klMinTree880_t0_b2_c1115 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1116 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2078 klMinTree880_t0_b2_c1116 = true := rfl

private theorem chk_klMinTree880_t0_b2_n1117 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 620 klMinTree880_t0_b2_n1117 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c1114 chk_klMinTree880_t0_b2_c1115 chk_klMinTree880_t0_b2_c1116

private theorem chk_klMinTree880_t0_b2_n1118 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 134 klMinTree880_t0_b2_n1118 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n1109 chk_klMinTree880_t0_b2_n1113 chk_klMinTree880_t0_b2_n1117

private theorem chk_klMinTree880_t0_b2_c1119 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 215 klMinTree880_t0_b2_c1119 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1120 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 944 klMinTree880_t0_b2_c1120 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1121 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1673 klMinTree880_t0_b2_c1121 = true := rfl

private theorem chk_klMinTree880_t0_b2_n1122 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 215 klMinTree880_t0_b2_n1122 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c1119 chk_klMinTree880_t0_b2_c1120 chk_klMinTree880_t0_b2_c1121

private theorem chk_klMinTree880_t0_b2_c1123 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 458 klMinTree880_t0_b2_c1123 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1124 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 1187 klMinTree880_t0_b2_c1124 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1125 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 3374 klMinTree880_t0_b2_c1125 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1126 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 5561 klMinTree880_t0_b2_c1126 = true := rfl

private theorem chk_klMinTree880_t0_b2_n1127 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1187 klMinTree880_t0_b2_n1127 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c1124 chk_klMinTree880_t0_b2_c1125 chk_klMinTree880_t0_b2_c1126

private theorem chk_klMinTree880_t0_b2_c1128 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1916 klMinTree880_t0_b2_c1128 = true := rfl

private theorem chk_klMinTree880_t0_b2_n1129 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 458 klMinTree880_t0_b2_n1129 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c1123 chk_klMinTree880_t0_b2_n1127 chk_klMinTree880_t0_b2_c1128

private theorem chk_klMinTree880_t0_b2_c1130 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 701 klMinTree880_t0_b2_c1130 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1131 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1430 klMinTree880_t0_b2_c1131 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1132 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2159 klMinTree880_t0_b2_c1132 = true := rfl

private theorem chk_klMinTree880_t0_b2_n1133 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 701 klMinTree880_t0_b2_n1133 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c1130 chk_klMinTree880_t0_b2_c1131 chk_klMinTree880_t0_b2_c1132

private theorem chk_klMinTree880_t0_b2_n1134 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 215 klMinTree880_t0_b2_n1134 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n1122 chk_klMinTree880_t0_b2_n1129 chk_klMinTree880_t0_b2_n1133

private theorem chk_klMinTree880_t0_b2_n1135 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 53 klMinTree880_t0_b2_n1135 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n1105 chk_klMinTree880_t0_b2_n1118 chk_klMinTree880_t0_b2_n1134

private theorem chk_klMinTree880_t0_b2_c1136 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 80 klMinTree880_t0_b2_c1136 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1137 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 809 klMinTree880_t0_b2_c1137 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1138 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1538 klMinTree880_t0_b2_c1138 = true := rfl

private theorem chk_klMinTree880_t0_b2_n1139 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 80 klMinTree880_t0_b2_n1139 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c1136 chk_klMinTree880_t0_b2_c1137 chk_klMinTree880_t0_b2_c1138

private theorem chk_klMinTree880_t0_b2_c1140 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 323 klMinTree880_t0_b2_c1140 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1141 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1052 klMinTree880_t0_b2_c1141 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1142 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1781 klMinTree880_t0_b2_c1142 = true := rfl

private theorem chk_klMinTree880_t0_b2_n1143 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 323 klMinTree880_t0_b2_n1143 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c1140 chk_klMinTree880_t0_b2_c1141 chk_klMinTree880_t0_b2_c1142

private theorem chk_klMinTree880_t0_b2_c1144 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 566 klMinTree880_t0_b2_c1144 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1145 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 2753 klMinTree880_t0_b2_c1145 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1146 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 4940 klMinTree880_t0_b2_c1146 = true := rfl

private theorem chk_klMinTree880_t0_b2_n1147 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 566 klMinTree880_t0_b2_n1147 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c1144 chk_klMinTree880_t0_b2_c1145 chk_klMinTree880_t0_b2_c1146

private theorem chk_klMinTree880_t0_b2_c1148 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1295 klMinTree880_t0_b2_c1148 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1149 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2024 klMinTree880_t0_b2_c1149 = true := rfl

private theorem chk_klMinTree880_t0_b2_n1150 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 566 klMinTree880_t0_b2_n1150 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n1147 chk_klMinTree880_t0_b2_c1148 chk_klMinTree880_t0_b2_c1149

private theorem chk_klMinTree880_t0_b2_n1151 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 80 klMinTree880_t0_b2_n1151 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n1139 chk_klMinTree880_t0_b2_n1143 chk_klMinTree880_t0_b2_n1150

private theorem chk_klMinTree880_t0_b2_c1152 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 161 klMinTree880_t0_b2_c1152 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1153 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 890 klMinTree880_t0_b2_c1153 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1154 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1619 klMinTree880_t0_b2_c1154 = true := rfl

private theorem chk_klMinTree880_t0_b2_n1155 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 161 klMinTree880_t0_b2_n1155 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c1152 chk_klMinTree880_t0_b2_c1153 chk_klMinTree880_t0_b2_c1154

private theorem chk_klMinTree880_t0_b2_c1156 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 404 klMinTree880_t0_b2_c1156 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1157 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 2591 klMinTree880_t0_b2_c1157 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1158 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 4778 klMinTree880_t0_b2_c1158 = true := rfl

private theorem chk_klMinTree880_t0_b2_n1159 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 404 klMinTree880_t0_b2_n1159 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c1156 chk_klMinTree880_t0_b2_c1157 chk_klMinTree880_t0_b2_c1158

private theorem chk_klMinTree880_t0_b2_c1160 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1133 klMinTree880_t0_b2_c1160 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1161 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 1862 klMinTree880_t0_b2_c1161 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1162 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 4049 klMinTree880_t0_b2_c1162 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1163 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 6236 klMinTree880_t0_b2_c1163 = true := rfl

private theorem chk_klMinTree880_t0_b2_n1164 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1862 klMinTree880_t0_b2_n1164 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c1161 chk_klMinTree880_t0_b2_c1162 chk_klMinTree880_t0_b2_c1163

private theorem chk_klMinTree880_t0_b2_n1165 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 404 klMinTree880_t0_b2_n1165 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n1159 chk_klMinTree880_t0_b2_c1160 chk_klMinTree880_t0_b2_n1164

private theorem chk_klMinTree880_t0_b2_c1166 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 647 klMinTree880_t0_b2_c1166 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1167 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1376 klMinTree880_t0_b2_c1167 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1168 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2105 klMinTree880_t0_b2_c1168 = true := rfl

private theorem chk_klMinTree880_t0_b2_n1169 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 647 klMinTree880_t0_b2_n1169 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c1166 chk_klMinTree880_t0_b2_c1167 chk_klMinTree880_t0_b2_c1168

private theorem chk_klMinTree880_t0_b2_n1170 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 161 klMinTree880_t0_b2_n1170 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n1155 chk_klMinTree880_t0_b2_n1165 chk_klMinTree880_t0_b2_n1169

private theorem chk_klMinTree880_t0_b2_c1171 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 242 klMinTree880_t0_b2_c1171 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1172 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 971 klMinTree880_t0_b2_c1172 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1173 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 3158 klMinTree880_t0_b2_c1173 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1174 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 5345 klMinTree880_t0_b2_c1174 = true := rfl

private theorem chk_klMinTree880_t0_b2_n1175 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 971 klMinTree880_t0_b2_n1175 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c1172 chk_klMinTree880_t0_b2_c1173 chk_klMinTree880_t0_b2_c1174

private theorem chk_klMinTree880_t0_b2_c1176 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1700 klMinTree880_t0_b2_c1176 = true := rfl

private theorem chk_klMinTree880_t0_b2_n1177 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 242 klMinTree880_t0_b2_n1177 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c1171 chk_klMinTree880_t0_b2_n1175 chk_klMinTree880_t0_b2_c1176

private theorem chk_klMinTree880_t0_b2_c1178 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 485 klMinTree880_t0_b2_c1178 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1179 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1214 klMinTree880_t0_b2_c1179 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1180 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1943 klMinTree880_t0_b2_c1180 = true := rfl

private theorem chk_klMinTree880_t0_b2_n1181 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 485 klMinTree880_t0_b2_n1181 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c1178 chk_klMinTree880_t0_b2_c1179 chk_klMinTree880_t0_b2_c1180

private theorem chk_klMinTree880_t0_b2_c1182 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 728 klMinTree880_t0_b2_c1182 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1183 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1457 klMinTree880_t0_b2_c1183 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1184 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2186 klMinTree880_t0_b2_c1184 = true := rfl

private theorem chk_klMinTree880_t0_b2_n1185 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 728 klMinTree880_t0_b2_n1185 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c1182 chk_klMinTree880_t0_b2_c1183 chk_klMinTree880_t0_b2_c1184

private theorem chk_klMinTree880_t0_b2_n1186 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 242 klMinTree880_t0_b2_n1186 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n1177 chk_klMinTree880_t0_b2_n1181 chk_klMinTree880_t0_b2_n1185

private theorem chk_klMinTree880_t0_b2_n1187 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 80 klMinTree880_t0_b2_n1187 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n1151 chk_klMinTree880_t0_b2_n1170 chk_klMinTree880_t0_b2_n1186

private theorem chk_klMinTree880_t0_p222 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 26 klMinTree880_t0_p222 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n1089 chk_klMinTree880_t0_b2_n1135 chk_klMinTree880_t0_b2_n1187

/-- Verified `klMinCheckSub0` certificate shard `ZeroN` (`33,445` leaves). -/
theorem klMinTree880_checkZeroN :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 26 klMinTree880_t0_p222 = true :=
  chk_klMinTree880_t0_p222

end
