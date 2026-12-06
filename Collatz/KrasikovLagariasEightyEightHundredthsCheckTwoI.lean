module

public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeZero
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeTwo

/-!
# Krasikov–Lagarias `γ = 22/25 = 0.880` Check Shard `TwoI`

Kernel-verified `klMinCheckSub2` leaf-inequality shard covering `2` depth-3 subtrees
(`p122`, `p200`; `65,218` leaves) of `klMinTree880_t2`.
-/

@[expose] public section

private theorem chk_klMinTree880_t2_b1_c1041 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 25 klMinTree880_t2_b1_c1041 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1042 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 754 klMinTree880_t2_b1_c1042 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1043 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1483 klMinTree880_t2_b1_c1043 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1044 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 25 klMinTree880_t2_b1_n1044 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c1041 chk_klMinTree880_t2_b1_c1042 chk_klMinTree880_t2_b1_c1043

private theorem chk_klMinTree880_t2_b1_c1045 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 268 klMinTree880_t2_b1_c1045 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1046 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2455 klMinTree880_t2_b1_c1046 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1047 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4642 klMinTree880_t2_b1_c1047 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1048 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 268 klMinTree880_t2_b1_n1048 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c1045 chk_klMinTree880_t2_b1_c1046 chk_klMinTree880_t2_b1_c1047

private theorem chk_klMinTree880_t2_b1_c1049 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 997 klMinTree880_t2_b1_c1049 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1050 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1726 klMinTree880_t2_b1_c1050 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1051 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 268 klMinTree880_t2_b1_n1051 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n1048 chk_klMinTree880_t2_b1_c1049 chk_klMinTree880_t2_b1_c1050

private theorem chk_klMinTree880_t2_b1_c1052 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 511 klMinTree880_t2_b1_c1052 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1053 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1240 klMinTree880_t2_b1_c1053 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1054 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1969 klMinTree880_t2_b1_c1054 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1055 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 511 klMinTree880_t2_b1_n1055 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c1052 chk_klMinTree880_t2_b1_c1053 chk_klMinTree880_t2_b1_c1054

private theorem chk_klMinTree880_t2_b1_n1056 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 25 klMinTree880_t2_b1_n1056 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n1044 chk_klMinTree880_t2_b1_n1051 chk_klMinTree880_t2_b1_n1055

private theorem chk_klMinTree880_t2_b1_c1057 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 106 klMinTree880_t2_b1_c1057 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1058 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 835 klMinTree880_t2_b1_c1058 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1059 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1564 klMinTree880_t2_b1_c1059 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1060 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3751 klMinTree880_t2_b1_c1060 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1061 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5938 klMinTree880_t2_b1_c1061 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1062 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1564 klMinTree880_t2_b1_n1062 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c1059 chk_klMinTree880_t2_b1_c1060 chk_klMinTree880_t2_b1_c1061

private theorem chk_klMinTree880_t2_b1_n1063 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 106 klMinTree880_t2_b1_n1063 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c1057 chk_klMinTree880_t2_b1_c1058 chk_klMinTree880_t2_b1_n1062

private theorem chk_klMinTree880_t2_b1_c1064 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 349 klMinTree880_t2_b1_c1064 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1065 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1078 klMinTree880_t2_b1_c1065 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1066 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1807 klMinTree880_t2_b1_c1066 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1067 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 349 klMinTree880_t2_b1_n1067 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c1064 chk_klMinTree880_t2_b1_c1065 chk_klMinTree880_t2_b1_c1066

private theorem chk_klMinTree880_t2_b1_c1068 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 592 klMinTree880_t2_b1_c1068 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1069 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2779 klMinTree880_t2_b1_c1069 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1070 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4966 klMinTree880_t2_b1_c1070 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1071 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 592 klMinTree880_t2_b1_n1071 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c1068 chk_klMinTree880_t2_b1_c1069 chk_klMinTree880_t2_b1_c1070

private theorem chk_klMinTree880_t2_b1_c1072 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1321 klMinTree880_t2_b1_c1072 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1073 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2050 klMinTree880_t2_b1_c1073 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1074 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 592 klMinTree880_t2_b1_n1074 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n1071 chk_klMinTree880_t2_b1_c1072 chk_klMinTree880_t2_b1_c1073

private theorem chk_klMinTree880_t2_b1_n1075 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 106 klMinTree880_t2_b1_n1075 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n1063 chk_klMinTree880_t2_b1_n1067 chk_klMinTree880_t2_b1_n1074

private theorem chk_klMinTree880_t2_b1_c1076 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 187 klMinTree880_t2_b1_c1076 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1077 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2374 klMinTree880_t2_b1_c1077 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1078 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4561 klMinTree880_t2_b1_c1078 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1079 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 187 klMinTree880_t2_b1_n1079 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c1076 chk_klMinTree880_t2_b1_c1077 chk_klMinTree880_t2_b1_c1078

private theorem chk_klMinTree880_t2_b1_c1080 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 916 klMinTree880_t2_b1_c1080 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1081 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1645 klMinTree880_t2_b1_c1081 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1082 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 187 klMinTree880_t2_b1_n1082 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n1079 chk_klMinTree880_t2_b1_c1080 chk_klMinTree880_t2_b1_c1081

private theorem chk_klMinTree880_t2_b1_c1083 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 430 klMinTree880_t2_b1_c1083 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1084 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1159 klMinTree880_t2_b1_c1084 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1085 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1888 klMinTree880_t2_b1_c1085 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1086 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 430 klMinTree880_t2_b1_n1086 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c1083 chk_klMinTree880_t2_b1_c1084 chk_klMinTree880_t2_b1_c1085

private theorem chk_klMinTree880_t2_b1_c1087 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 673 klMinTree880_t2_b1_c1087 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1088 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1402 klMinTree880_t2_b1_c1088 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1089 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2131 klMinTree880_t2_b1_c1089 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1090 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 673 klMinTree880_t2_b1_n1090 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c1087 chk_klMinTree880_t2_b1_c1088 chk_klMinTree880_t2_b1_c1089

private theorem chk_klMinTree880_t2_b1_n1091 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 187 klMinTree880_t2_b1_n1091 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n1082 chk_klMinTree880_t2_b1_n1086 chk_klMinTree880_t2_b1_n1090

private theorem chk_klMinTree880_t2_b1_n1092 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 25 klMinTree880_t2_b1_n1092 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n1056 chk_klMinTree880_t2_b1_n1075 chk_klMinTree880_t2_b1_n1091

private theorem chk_klMinTree880_t2_b1_c1093 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 52 klMinTree880_t2_b1_c1093 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1094 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 781 klMinTree880_t2_b1_c1094 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1095 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1510 klMinTree880_t2_b1_c1095 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1096 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 52 klMinTree880_t2_b1_n1096 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c1093 chk_klMinTree880_t2_b1_c1094 chk_klMinTree880_t2_b1_c1095

private theorem chk_klMinTree880_t2_b1_c1097 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 295 klMinTree880_t2_b1_c1097 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1098 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2482 klMinTree880_t2_b1_c1098 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1099 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4669 klMinTree880_t2_b1_c1099 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1100 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 295 klMinTree880_t2_b1_n1100 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c1097 chk_klMinTree880_t2_b1_c1098 chk_klMinTree880_t2_b1_c1099

private theorem chk_klMinTree880_t2_b1_c1101 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1024 klMinTree880_t2_b1_c1101 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1102 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1753 klMinTree880_t2_b1_c1102 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1103 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 295 klMinTree880_t2_b1_n1103 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n1100 chk_klMinTree880_t2_b1_c1101 chk_klMinTree880_t2_b1_c1102

private theorem chk_klMinTree880_t2_b1_c1104 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 538 klMinTree880_t2_b1_c1104 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1105 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1267 klMinTree880_t2_b1_c1105 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1106 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1996 klMinTree880_t2_b1_c1106 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1107 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 538 klMinTree880_t2_b1_n1107 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c1104 chk_klMinTree880_t2_b1_c1105 chk_klMinTree880_t2_b1_c1106

private theorem chk_klMinTree880_t2_b1_n1108 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 52 klMinTree880_t2_b1_n1108 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n1096 chk_klMinTree880_t2_b1_n1103 chk_klMinTree880_t2_b1_n1107

private theorem chk_klMinTree880_t2_b1_c1109 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 133 klMinTree880_t2_b1_c1109 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1110 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 862 klMinTree880_t2_b1_c1110 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1111 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1591 klMinTree880_t2_b1_c1111 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1112 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 133 klMinTree880_t2_b1_n1112 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c1109 chk_klMinTree880_t2_b1_c1110 chk_klMinTree880_t2_b1_c1111

private theorem chk_klMinTree880_t2_b1_c1113 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 376 klMinTree880_t2_b1_c1113 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1114 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1105 klMinTree880_t2_b1_c1114 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1115 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1834 klMinTree880_t2_b1_c1115 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1116 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 376 klMinTree880_t2_b1_n1116 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c1113 chk_klMinTree880_t2_b1_c1114 chk_klMinTree880_t2_b1_c1115

private theorem chk_klMinTree880_t2_b1_c1117 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 619 klMinTree880_t2_b1_c1117 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1118 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1348 klMinTree880_t2_b1_c1118 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1119 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2077 klMinTree880_t2_b1_c1119 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1120 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 619 klMinTree880_t2_b1_n1120 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c1117 chk_klMinTree880_t2_b1_c1118 chk_klMinTree880_t2_b1_c1119

private theorem chk_klMinTree880_t2_b1_n1121 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 133 klMinTree880_t2_b1_n1121 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n1112 chk_klMinTree880_t2_b1_n1116 chk_klMinTree880_t2_b1_n1120

private theorem chk_klMinTree880_t2_b1_c1122 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 214 klMinTree880_t2_b1_c1122 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1123 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 943 klMinTree880_t2_b1_c1123 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1124 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1672 klMinTree880_t2_b1_c1124 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1125 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 214 klMinTree880_t2_b1_n1125 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c1122 chk_klMinTree880_t2_b1_c1123 chk_klMinTree880_t2_b1_c1124

private theorem chk_klMinTree880_t2_b1_c1126 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 457 klMinTree880_t2_b1_c1126 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1127 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1186 klMinTree880_t2_b1_c1127 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1128 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3373 klMinTree880_t2_b1_c1128 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1129 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5560 klMinTree880_t2_b1_c1129 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1130 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1186 klMinTree880_t2_b1_n1130 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c1127 chk_klMinTree880_t2_b1_c1128 chk_klMinTree880_t2_b1_c1129

private theorem chk_klMinTree880_t2_b1_c1131 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1915 klMinTree880_t2_b1_c1131 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1132 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 457 klMinTree880_t2_b1_n1132 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c1126 chk_klMinTree880_t2_b1_n1130 chk_klMinTree880_t2_b1_c1131

private theorem chk_klMinTree880_t2_b1_c1133 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 700 klMinTree880_t2_b1_c1133 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1134 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2887 klMinTree880_t2_b1_c1134 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1135 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5074 klMinTree880_t2_b1_c1135 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1136 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 700 klMinTree880_t2_b1_n1136 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c1133 chk_klMinTree880_t2_b1_c1134 chk_klMinTree880_t2_b1_c1135

private theorem chk_klMinTree880_t2_b1_c1137 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1429 klMinTree880_t2_b1_c1137 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1138 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2158 klMinTree880_t2_b1_c1138 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1139 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 700 klMinTree880_t2_b1_n1139 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n1136 chk_klMinTree880_t2_b1_c1137 chk_klMinTree880_t2_b1_c1138

private theorem chk_klMinTree880_t2_b1_n1140 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 214 klMinTree880_t2_b1_n1140 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n1125 chk_klMinTree880_t2_b1_n1132 chk_klMinTree880_t2_b1_n1139

private theorem chk_klMinTree880_t2_b1_n1141 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 52 klMinTree880_t2_b1_n1141 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n1108 chk_klMinTree880_t2_b1_n1121 chk_klMinTree880_t2_b1_n1140

private theorem chk_klMinTree880_t2_b1_c1142 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 79 klMinTree880_t2_b1_c1142 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1143 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 808 klMinTree880_t2_b1_c1143 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1144 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2995 klMinTree880_t2_b1_c1144 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1145 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5182 klMinTree880_t2_b1_c1145 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1146 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 808 klMinTree880_t2_b1_n1146 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c1143 chk_klMinTree880_t2_b1_c1144 chk_klMinTree880_t2_b1_c1145

private theorem chk_klMinTree880_t2_b1_c1147 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1537 klMinTree880_t2_b1_c1147 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1148 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 79 klMinTree880_t2_b1_n1148 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c1142 chk_klMinTree880_t2_b1_n1146 chk_klMinTree880_t2_b1_c1147

private theorem chk_klMinTree880_t2_b1_c1149 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 322 klMinTree880_t2_b1_c1149 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1150 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2509 klMinTree880_t2_b1_c1150 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1151 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4696 klMinTree880_t2_b1_c1151 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1152 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 322 klMinTree880_t2_b1_n1152 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c1149 chk_klMinTree880_t2_b1_c1150 chk_klMinTree880_t2_b1_c1151

private theorem chk_klMinTree880_t2_b1_c1153 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1051 klMinTree880_t2_b1_c1153 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1154 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1780 klMinTree880_t2_b1_c1154 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1155 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3967 klMinTree880_t2_b1_c1155 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1156 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 6154 klMinTree880_t2_b1_c1156 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1157 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1780 klMinTree880_t2_b1_n1157 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c1154 chk_klMinTree880_t2_b1_c1155 chk_klMinTree880_t2_b1_c1156

private theorem chk_klMinTree880_t2_b1_n1158 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 322 klMinTree880_t2_b1_n1158 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n1152 chk_klMinTree880_t2_b1_c1153 chk_klMinTree880_t2_b1_n1157

private theorem chk_klMinTree880_t2_b1_c1159 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 565 klMinTree880_t2_b1_c1159 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1160 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2752 klMinTree880_t2_b1_c1160 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1161 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4939 klMinTree880_t2_b1_c1161 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1162 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 565 klMinTree880_t2_b1_n1162 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c1159 chk_klMinTree880_t2_b1_c1160 chk_klMinTree880_t2_b1_c1161

private theorem chk_klMinTree880_t2_b1_c1163 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1294 klMinTree880_t2_b1_c1163 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1164 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2023 klMinTree880_t2_b1_c1164 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1165 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 565 klMinTree880_t2_b1_n1165 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n1162 chk_klMinTree880_t2_b1_c1163 chk_klMinTree880_t2_b1_c1164

private theorem chk_klMinTree880_t2_b1_n1166 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 79 klMinTree880_t2_b1_n1166 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n1148 chk_klMinTree880_t2_b1_n1158 chk_klMinTree880_t2_b1_n1165

private theorem chk_klMinTree880_t2_b1_c1167 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 160 klMinTree880_t2_b1_c1167 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1168 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 889 klMinTree880_t2_b1_c1168 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1169 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1618 klMinTree880_t2_b1_c1169 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1170 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 160 klMinTree880_t2_b1_n1170 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c1167 chk_klMinTree880_t2_b1_c1168 chk_klMinTree880_t2_b1_c1169

private theorem chk_klMinTree880_t2_b1_c1171 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 403 klMinTree880_t2_b1_c1171 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1172 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1132 klMinTree880_t2_b1_c1172 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1173 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1861 klMinTree880_t2_b1_c1173 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1174 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 403 klMinTree880_t2_b1_n1174 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c1171 chk_klMinTree880_t2_b1_c1172 chk_klMinTree880_t2_b1_c1173

private theorem chk_klMinTree880_t2_b1_c1175 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 646 klMinTree880_t2_b1_c1175 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1176 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1375 klMinTree880_t2_b1_c1176 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1177 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2104 klMinTree880_t2_b1_c1177 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1178 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 646 klMinTree880_t2_b1_n1178 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c1175 chk_klMinTree880_t2_b1_c1176 chk_klMinTree880_t2_b1_c1177

private theorem chk_klMinTree880_t2_b1_n1179 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 160 klMinTree880_t2_b1_n1179 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n1170 chk_klMinTree880_t2_b1_n1174 chk_klMinTree880_t2_b1_n1178

private theorem chk_klMinTree880_t2_b1_c1180 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 241 klMinTree880_t2_b1_c1180 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1181 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 970 klMinTree880_t2_b1_c1181 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1182 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1699 klMinTree880_t2_b1_c1182 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1183 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 241 klMinTree880_t2_b1_n1183 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c1180 chk_klMinTree880_t2_b1_c1181 chk_klMinTree880_t2_b1_c1182

private theorem chk_klMinTree880_t2_b1_c1184 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 484 klMinTree880_t2_b1_c1184 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1185 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1213 klMinTree880_t2_b1_c1185 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1186 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3400 klMinTree880_t2_b1_c1186 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1187 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5587 klMinTree880_t2_b1_c1187 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1188 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1213 klMinTree880_t2_b1_n1188 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c1185 chk_klMinTree880_t2_b1_c1186 chk_klMinTree880_t2_b1_c1187

private theorem chk_klMinTree880_t2_b1_c1189 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1942 klMinTree880_t2_b1_c1189 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1190 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 484 klMinTree880_t2_b1_n1190 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c1184 chk_klMinTree880_t2_b1_n1188 chk_klMinTree880_t2_b1_c1189

private theorem chk_klMinTree880_t2_b1_c1191 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 727 klMinTree880_t2_b1_c1191 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1192 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1456 klMinTree880_t2_b1_c1192 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1193 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2185 klMinTree880_t2_b1_c1193 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1194 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 727 klMinTree880_t2_b1_n1194 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c1191 chk_klMinTree880_t2_b1_c1192 chk_klMinTree880_t2_b1_c1193

private theorem chk_klMinTree880_t2_b1_n1195 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 241 klMinTree880_t2_b1_n1195 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n1183 chk_klMinTree880_t2_b1_n1190 chk_klMinTree880_t2_b1_n1194

private theorem chk_klMinTree880_t2_b1_n1196 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 79 klMinTree880_t2_b1_n1196 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n1166 chk_klMinTree880_t2_b1_n1179 chk_klMinTree880_t2_b1_n1195

private theorem chk_klMinTree880_t2_p122 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 25 klMinTree880_t2_p122 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n1092 chk_klMinTree880_t2_b1_n1141 chk_klMinTree880_t2_b1_n1196

private theorem chk_klMinTree880_t2_b2_c0 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2 klMinTree880_t2_b2_c0 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 731 klMinTree880_t2_b2_c1 = true := rfl

private theorem chk_klMinTree880_t2_b2_c2 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1460 klMinTree880_t2_b2_c2 = true := rfl

private theorem chk_klMinTree880_t2_b2_n3 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 2 klMinTree880_t2_b2_n3 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c0 chk_klMinTree880_t2_b2_c1 chk_klMinTree880_t2_b2_c2

private theorem chk_klMinTree880_t2_b2_c4 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 245 klMinTree880_t2_b2_c4 = true := rfl

private theorem chk_klMinTree880_t2_b2_c5 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 974 klMinTree880_t2_b2_c5 = true := rfl

private theorem chk_klMinTree880_t2_b2_c6 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1703 klMinTree880_t2_b2_c6 = true := rfl

private theorem chk_klMinTree880_t2_b2_n7 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 245 klMinTree880_t2_b2_n7 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c4 chk_klMinTree880_t2_b2_c5 chk_klMinTree880_t2_b2_c6

private theorem chk_klMinTree880_t2_b2_c8 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 488 klMinTree880_t2_b2_c8 = true := rfl

private theorem chk_klMinTree880_t2_b2_c9 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1217 klMinTree880_t2_b2_c9 = true := rfl

private theorem chk_klMinTree880_t2_b2_c10 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1946 klMinTree880_t2_b2_c10 = true := rfl

private theorem chk_klMinTree880_t2_b2_n11 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 488 klMinTree880_t2_b2_n11 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c8 chk_klMinTree880_t2_b2_c9 chk_klMinTree880_t2_b2_c10

private theorem chk_klMinTree880_t2_b2_n12 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 2 klMinTree880_t2_b2_n12 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n3 chk_klMinTree880_t2_b2_n7 chk_klMinTree880_t2_b2_n11

private theorem chk_klMinTree880_t2_b2_c13 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 83 klMinTree880_t2_b2_c13 = true := rfl

private theorem chk_klMinTree880_t2_b2_c14 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 812 klMinTree880_t2_b2_c14 = true := rfl

private theorem chk_klMinTree880_t2_b2_c15 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1541 klMinTree880_t2_b2_c15 = true := rfl

private theorem chk_klMinTree880_t2_b2_n16 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 83 klMinTree880_t2_b2_n16 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c13 chk_klMinTree880_t2_b2_c14 chk_klMinTree880_t2_b2_c15

private theorem chk_klMinTree880_t2_b2_c17 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 326 klMinTree880_t2_b2_c17 = true := rfl

private theorem chk_klMinTree880_t2_b2_c18 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1055 klMinTree880_t2_b2_c18 = true := rfl

private theorem chk_klMinTree880_t2_b2_c19 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1784 klMinTree880_t2_b2_c19 = true := rfl

private theorem chk_klMinTree880_t2_b2_n20 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 326 klMinTree880_t2_b2_n20 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c17 chk_klMinTree880_t2_b2_c18 chk_klMinTree880_t2_b2_c19

private theorem chk_klMinTree880_t2_b2_c21 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 569 klMinTree880_t2_b2_c21 = true := rfl

private theorem chk_klMinTree880_t2_b2_c22 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1298 klMinTree880_t2_b2_c22 = true := rfl

private theorem chk_klMinTree880_t2_b2_c23 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2027 klMinTree880_t2_b2_c23 = true := rfl

private theorem chk_klMinTree880_t2_b2_n24 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 569 klMinTree880_t2_b2_n24 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c21 chk_klMinTree880_t2_b2_c22 chk_klMinTree880_t2_b2_c23

private theorem chk_klMinTree880_t2_b2_n25 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 83 klMinTree880_t2_b2_n25 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n16 chk_klMinTree880_t2_b2_n20 chk_klMinTree880_t2_b2_n24

private theorem chk_klMinTree880_t2_b2_c26 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 164 klMinTree880_t2_b2_c26 = true := rfl

private theorem chk_klMinTree880_t2_b2_c27 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 893 klMinTree880_t2_b2_c27 = true := rfl

private theorem chk_klMinTree880_t2_b2_c28 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3080 klMinTree880_t2_b2_c28 = true := rfl

private theorem chk_klMinTree880_t2_b2_c29 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5267 klMinTree880_t2_b2_c29 = true := rfl

private theorem chk_klMinTree880_t2_b2_n30 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 893 klMinTree880_t2_b2_n30 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c27 chk_klMinTree880_t2_b2_c28 chk_klMinTree880_t2_b2_c29

private theorem chk_klMinTree880_t2_b2_c31 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1622 klMinTree880_t2_b2_c31 = true := rfl

private theorem chk_klMinTree880_t2_b2_n32 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 164 klMinTree880_t2_b2_n32 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c26 chk_klMinTree880_t2_b2_n30 chk_klMinTree880_t2_b2_c31

private theorem chk_klMinTree880_t2_b2_c33 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 407 klMinTree880_t2_b2_c33 = true := rfl

private theorem chk_klMinTree880_t2_b2_c34 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1136 klMinTree880_t2_b2_c34 = true := rfl

private theorem chk_klMinTree880_t2_b2_c35 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1865 klMinTree880_t2_b2_c35 = true := rfl

private theorem chk_klMinTree880_t2_b2_c36 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4052 klMinTree880_t2_b2_c36 = true := rfl

private theorem chk_klMinTree880_t2_b2_c37 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 6239 klMinTree880_t2_b2_c37 = true := rfl

private theorem chk_klMinTree880_t2_b2_n38 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1865 klMinTree880_t2_b2_n38 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c35 chk_klMinTree880_t2_b2_c36 chk_klMinTree880_t2_b2_c37

private theorem chk_klMinTree880_t2_b2_n39 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 407 klMinTree880_t2_b2_n39 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c33 chk_klMinTree880_t2_b2_c34 chk_klMinTree880_t2_b2_n38

private theorem chk_klMinTree880_t2_b2_c40 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 650 klMinTree880_t2_b2_c40 = true := rfl

private theorem chk_klMinTree880_t2_b2_c41 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1379 klMinTree880_t2_b2_c41 = true := rfl

private theorem chk_klMinTree880_t2_b2_c42 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2108 klMinTree880_t2_b2_c42 = true := rfl

private theorem chk_klMinTree880_t2_b2_n43 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 650 klMinTree880_t2_b2_n43 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c40 chk_klMinTree880_t2_b2_c41 chk_klMinTree880_t2_b2_c42

private theorem chk_klMinTree880_t2_b2_n44 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 164 klMinTree880_t2_b2_n44 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n32 chk_klMinTree880_t2_b2_n39 chk_klMinTree880_t2_b2_n43

private theorem chk_klMinTree880_t2_b2_n45 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 2 klMinTree880_t2_b2_n45 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n12 chk_klMinTree880_t2_b2_n25 chk_klMinTree880_t2_b2_n44

private theorem chk_klMinTree880_t2_b2_c46 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 29 klMinTree880_t2_b2_c46 = true := rfl

private theorem chk_klMinTree880_t2_b2_c47 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 758 klMinTree880_t2_b2_c47 = true := rfl

private theorem chk_klMinTree880_t2_b2_c48 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1487 klMinTree880_t2_b2_c48 = true := rfl

private theorem chk_klMinTree880_t2_b2_n49 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 29 klMinTree880_t2_b2_n49 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c46 chk_klMinTree880_t2_b2_c47 chk_klMinTree880_t2_b2_c48

private theorem chk_klMinTree880_t2_b2_c50 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 272 klMinTree880_t2_b2_c50 = true := rfl

private theorem chk_klMinTree880_t2_b2_c51 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1001 klMinTree880_t2_b2_c51 = true := rfl

private theorem chk_klMinTree880_t2_b2_c52 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1730 klMinTree880_t2_b2_c52 = true := rfl

private theorem chk_klMinTree880_t2_b2_n53 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 272 klMinTree880_t2_b2_n53 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c50 chk_klMinTree880_t2_b2_c51 chk_klMinTree880_t2_b2_c52

private theorem chk_klMinTree880_t2_b2_c54 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 515 klMinTree880_t2_b2_c54 = true := rfl

private theorem chk_klMinTree880_t2_b2_c55 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1244 klMinTree880_t2_b2_c55 = true := rfl

private theorem chk_klMinTree880_t2_b2_c56 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1973 klMinTree880_t2_b2_c56 = true := rfl

private theorem chk_klMinTree880_t2_b2_n57 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 515 klMinTree880_t2_b2_n57 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c54 chk_klMinTree880_t2_b2_c55 chk_klMinTree880_t2_b2_c56

private theorem chk_klMinTree880_t2_b2_n58 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 29 klMinTree880_t2_b2_n58 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n49 chk_klMinTree880_t2_b2_n53 chk_klMinTree880_t2_b2_n57

private theorem chk_klMinTree880_t2_b2_c59 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 110 klMinTree880_t2_b2_c59 = true := rfl

private theorem chk_klMinTree880_t2_b2_c60 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 839 klMinTree880_t2_b2_c60 = true := rfl

private theorem chk_klMinTree880_t2_b2_c61 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1568 klMinTree880_t2_b2_c61 = true := rfl

private theorem chk_klMinTree880_t2_b2_n62 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 110 klMinTree880_t2_b2_n62 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c59 chk_klMinTree880_t2_b2_c60 chk_klMinTree880_t2_b2_c61

private theorem chk_klMinTree880_t2_b2_c63 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 353 klMinTree880_t2_b2_c63 = true := rfl

private theorem chk_klMinTree880_t2_b2_c64 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1082 klMinTree880_t2_b2_c64 = true := rfl

private theorem chk_klMinTree880_t2_b2_c65 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1811 klMinTree880_t2_b2_c65 = true := rfl

private theorem chk_klMinTree880_t2_b2_n66 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 353 klMinTree880_t2_b2_n66 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c63 chk_klMinTree880_t2_b2_c64 chk_klMinTree880_t2_b2_c65

private theorem chk_klMinTree880_t2_b2_c67 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 596 klMinTree880_t2_b2_c67 = true := rfl

private theorem chk_klMinTree880_t2_b2_c68 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1325 klMinTree880_t2_b2_c68 = true := rfl

private theorem chk_klMinTree880_t2_b2_c69 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2054 klMinTree880_t2_b2_c69 = true := rfl

private theorem chk_klMinTree880_t2_b2_n70 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 596 klMinTree880_t2_b2_n70 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c67 chk_klMinTree880_t2_b2_c68 chk_klMinTree880_t2_b2_c69

private theorem chk_klMinTree880_t2_b2_n71 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 110 klMinTree880_t2_b2_n71 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n62 chk_klMinTree880_t2_b2_n66 chk_klMinTree880_t2_b2_n70

private theorem chk_klMinTree880_t2_b2_c72 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 191 klMinTree880_t2_b2_c72 = true := rfl

private theorem chk_klMinTree880_t2_b2_c73 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 920 klMinTree880_t2_b2_c73 = true := rfl

private theorem chk_klMinTree880_t2_b2_c74 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1649 klMinTree880_t2_b2_c74 = true := rfl

private theorem chk_klMinTree880_t2_b2_n75 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 191 klMinTree880_t2_b2_n75 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c72 chk_klMinTree880_t2_b2_c73 chk_klMinTree880_t2_b2_c74

private theorem chk_klMinTree880_t2_b2_c76 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 434 klMinTree880_t2_b2_c76 = true := rfl

private theorem chk_klMinTree880_t2_b2_c77 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1163 klMinTree880_t2_b2_c77 = true := rfl

private theorem chk_klMinTree880_t2_b2_c78 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1892 klMinTree880_t2_b2_c78 = true := rfl

private theorem chk_klMinTree880_t2_b2_n79 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 434 klMinTree880_t2_b2_n79 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c76 chk_klMinTree880_t2_b2_c77 chk_klMinTree880_t2_b2_c78

private theorem chk_klMinTree880_t2_b2_c80 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 677 klMinTree880_t2_b2_c80 = true := rfl

private theorem chk_klMinTree880_t2_b2_c81 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1406 klMinTree880_t2_b2_c81 = true := rfl

private theorem chk_klMinTree880_t2_b2_c82 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2135 klMinTree880_t2_b2_c82 = true := rfl

private theorem chk_klMinTree880_t2_b2_n83 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 677 klMinTree880_t2_b2_n83 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c80 chk_klMinTree880_t2_b2_c81 chk_klMinTree880_t2_b2_c82

private theorem chk_klMinTree880_t2_b2_n84 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 191 klMinTree880_t2_b2_n84 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n75 chk_klMinTree880_t2_b2_n79 chk_klMinTree880_t2_b2_n83

private theorem chk_klMinTree880_t2_b2_n85 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 29 klMinTree880_t2_b2_n85 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n58 chk_klMinTree880_t2_b2_n71 chk_klMinTree880_t2_b2_n84

private theorem chk_klMinTree880_t2_b2_c86 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 56 klMinTree880_t2_b2_c86 = true := rfl

private theorem chk_klMinTree880_t2_b2_c87 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 785 klMinTree880_t2_b2_c87 = true := rfl

private theorem chk_klMinTree880_t2_b2_c88 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1514 klMinTree880_t2_b2_c88 = true := rfl

private theorem chk_klMinTree880_t2_b2_n89 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 56 klMinTree880_t2_b2_n89 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c86 chk_klMinTree880_t2_b2_c87 chk_klMinTree880_t2_b2_c88

private theorem chk_klMinTree880_t2_b2_c90 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 299 klMinTree880_t2_b2_c90 = true := rfl

private theorem chk_klMinTree880_t2_b2_c91 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1028 klMinTree880_t2_b2_c91 = true := rfl

private theorem chk_klMinTree880_t2_b2_c92 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1757 klMinTree880_t2_b2_c92 = true := rfl

private theorem chk_klMinTree880_t2_b2_n93 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 299 klMinTree880_t2_b2_n93 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c90 chk_klMinTree880_t2_b2_c91 chk_klMinTree880_t2_b2_c92

private theorem chk_klMinTree880_t2_b2_c94 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 542 klMinTree880_t2_b2_c94 = true := rfl

private theorem chk_klMinTree880_t2_b2_c95 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1271 klMinTree880_t2_b2_c95 = true := rfl

private theorem chk_klMinTree880_t2_b2_c96 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2000 klMinTree880_t2_b2_c96 = true := rfl

private theorem chk_klMinTree880_t2_b2_n97 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 542 klMinTree880_t2_b2_n97 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c94 chk_klMinTree880_t2_b2_c95 chk_klMinTree880_t2_b2_c96

private theorem chk_klMinTree880_t2_b2_n98 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 56 klMinTree880_t2_b2_n98 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n89 chk_klMinTree880_t2_b2_n93 chk_klMinTree880_t2_b2_n97

private theorem chk_klMinTree880_t2_b2_c99 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 137 klMinTree880_t2_b2_c99 = true := rfl

private theorem chk_klMinTree880_t2_b2_c100 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 866 klMinTree880_t2_b2_c100 = true := rfl

private theorem chk_klMinTree880_t2_b2_c101 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1595 klMinTree880_t2_b2_c101 = true := rfl

private theorem chk_klMinTree880_t2_b2_n102 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 137 klMinTree880_t2_b2_n102 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c99 chk_klMinTree880_t2_b2_c100 chk_klMinTree880_t2_b2_c101

private theorem chk_klMinTree880_t2_b2_c103 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 380 klMinTree880_t2_b2_c103 = true := rfl

private theorem chk_klMinTree880_t2_b2_c104 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1109 klMinTree880_t2_b2_c104 = true := rfl

private theorem chk_klMinTree880_t2_b2_c105 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1838 klMinTree880_t2_b2_c105 = true := rfl

private theorem chk_klMinTree880_t2_b2_n106 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 380 klMinTree880_t2_b2_n106 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c103 chk_klMinTree880_t2_b2_c104 chk_klMinTree880_t2_b2_c105

private theorem chk_klMinTree880_t2_b2_c107 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 623 klMinTree880_t2_b2_c107 = true := rfl

private theorem chk_klMinTree880_t2_b2_c108 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1352 klMinTree880_t2_b2_c108 = true := rfl

private theorem chk_klMinTree880_t2_b2_c109 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2081 klMinTree880_t2_b2_c109 = true := rfl

private theorem chk_klMinTree880_t2_b2_n110 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 623 klMinTree880_t2_b2_n110 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c107 chk_klMinTree880_t2_b2_c108 chk_klMinTree880_t2_b2_c109

private theorem chk_klMinTree880_t2_b2_n111 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 137 klMinTree880_t2_b2_n111 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n102 chk_klMinTree880_t2_b2_n106 chk_klMinTree880_t2_b2_n110

private theorem chk_klMinTree880_t2_b2_c112 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 218 klMinTree880_t2_b2_c112 = true := rfl

private theorem chk_klMinTree880_t2_b2_c113 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 947 klMinTree880_t2_b2_c113 = true := rfl

private theorem chk_klMinTree880_t2_b2_c114 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1676 klMinTree880_t2_b2_c114 = true := rfl

private theorem chk_klMinTree880_t2_b2_n115 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 218 klMinTree880_t2_b2_n115 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c112 chk_klMinTree880_t2_b2_c113 chk_klMinTree880_t2_b2_c114

private theorem chk_klMinTree880_t2_b2_c116 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 461 klMinTree880_t2_b2_c116 = true := rfl

private theorem chk_klMinTree880_t2_b2_c117 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1190 klMinTree880_t2_b2_c117 = true := rfl

private theorem chk_klMinTree880_t2_b2_c118 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1919 klMinTree880_t2_b2_c118 = true := rfl

private theorem chk_klMinTree880_t2_b2_n119 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 461 klMinTree880_t2_b2_n119 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c116 chk_klMinTree880_t2_b2_c117 chk_klMinTree880_t2_b2_c118

private theorem chk_klMinTree880_t2_b2_c120 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 704 klMinTree880_t2_b2_c120 = true := rfl

private theorem chk_klMinTree880_t2_b2_c121 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1433 klMinTree880_t2_b2_c121 = true := rfl

private theorem chk_klMinTree880_t2_b2_c122 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2162 klMinTree880_t2_b2_c122 = true := rfl

private theorem chk_klMinTree880_t2_b2_n123 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 704 klMinTree880_t2_b2_n123 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c120 chk_klMinTree880_t2_b2_c121 chk_klMinTree880_t2_b2_c122

private theorem chk_klMinTree880_t2_b2_n124 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 218 klMinTree880_t2_b2_n124 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n115 chk_klMinTree880_t2_b2_n119 chk_klMinTree880_t2_b2_n123

private theorem chk_klMinTree880_t2_b2_n125 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 56 klMinTree880_t2_b2_n125 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n98 chk_klMinTree880_t2_b2_n111 chk_klMinTree880_t2_b2_n124

private theorem chk_klMinTree880_t2_p200 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 2 klMinTree880_t2_p200 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n45 chk_klMinTree880_t2_b2_n85 chk_klMinTree880_t2_b2_n125

/-- Verified `klMinCheckSub2` certificate shard `TwoI` (`65,218` leaves). -/
theorem klMinTree880_checkTwoI :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 25 klMinTree880_t2_p122 = true ∧
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 2 klMinTree880_t2_p200 = true :=
  ⟨chk_klMinTree880_t2_p122, chk_klMinTree880_t2_p200⟩

end
