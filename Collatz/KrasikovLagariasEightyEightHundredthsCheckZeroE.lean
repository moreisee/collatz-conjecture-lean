module

public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeZero
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeTwo

/-!
# Krasikov–Lagarias `γ = 22/25 = 0.880` Check Shard `ZeroE`

Kernel-verified `klMinCheckSub0` leaf-inequality shard covering `2` depth-3 subtrees
(`p022`, `p100`; `55,898` leaves) of `klMinTree880_t0`.
-/

@[expose] public section

private theorem chk_klMinTree880_t0_b0_c981 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 24 klMinTree880_t0_b0_c981 = true := rfl

private theorem chk_klMinTree880_t0_b0_c982 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 753 klMinTree880_t0_b0_c982 = true := rfl

private theorem chk_klMinTree880_t0_b0_c983 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1482 klMinTree880_t0_b0_c983 = true := rfl

private theorem chk_klMinTree880_t0_b0_n984 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 24 klMinTree880_t0_b0_n984 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c981 chk_klMinTree880_t0_b0_c982 chk_klMinTree880_t0_b0_c983

private theorem chk_klMinTree880_t0_b0_c985 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 267 klMinTree880_t0_b0_c985 = true := rfl

private theorem chk_klMinTree880_t0_b0_c986 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 996 klMinTree880_t0_b0_c986 = true := rfl

private theorem chk_klMinTree880_t0_b0_c987 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1725 klMinTree880_t0_b0_c987 = true := rfl

private theorem chk_klMinTree880_t0_b0_n988 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 267 klMinTree880_t0_b0_n988 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c985 chk_klMinTree880_t0_b0_c986 chk_klMinTree880_t0_b0_c987

private theorem chk_klMinTree880_t0_b0_c989 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 510 klMinTree880_t0_b0_c989 = true := rfl

private theorem chk_klMinTree880_t0_b0_c990 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1239 klMinTree880_t0_b0_c990 = true := rfl

private theorem chk_klMinTree880_t0_b0_c991 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1968 klMinTree880_t0_b0_c991 = true := rfl

private theorem chk_klMinTree880_t0_b0_n992 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 510 klMinTree880_t0_b0_n992 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c989 chk_klMinTree880_t0_b0_c990 chk_klMinTree880_t0_b0_c991

private theorem chk_klMinTree880_t0_b0_n993 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 24 klMinTree880_t0_b0_n993 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n984 chk_klMinTree880_t0_b0_n988 chk_klMinTree880_t0_b0_n992

private theorem chk_klMinTree880_t0_b0_c994 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 105 klMinTree880_t0_b0_c994 = true := rfl

private theorem chk_klMinTree880_t0_b0_c995 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 834 klMinTree880_t0_b0_c995 = true := rfl

private theorem chk_klMinTree880_t0_b0_c996 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1563 klMinTree880_t0_b0_c996 = true := rfl

private theorem chk_klMinTree880_t0_b0_n997 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 105 klMinTree880_t0_b0_n997 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c994 chk_klMinTree880_t0_b0_c995 chk_klMinTree880_t0_b0_c996

private theorem chk_klMinTree880_t0_b0_c998 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 348 klMinTree880_t0_b0_c998 = true := rfl

private theorem chk_klMinTree880_t0_b0_c999 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1077 klMinTree880_t0_b0_c999 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1000 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1806 klMinTree880_t0_b0_c1000 = true := rfl

private theorem chk_klMinTree880_t0_b0_n1001 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 348 klMinTree880_t0_b0_n1001 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c998 chk_klMinTree880_t0_b0_c999 chk_klMinTree880_t0_b0_c1000

private theorem chk_klMinTree880_t0_b0_c1002 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 591 klMinTree880_t0_b0_c1002 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1003 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1320 klMinTree880_t0_b0_c1003 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1004 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2049 klMinTree880_t0_b0_c1004 = true := rfl

private theorem chk_klMinTree880_t0_b0_n1005 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 591 klMinTree880_t0_b0_n1005 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c1002 chk_klMinTree880_t0_b0_c1003 chk_klMinTree880_t0_b0_c1004

private theorem chk_klMinTree880_t0_b0_n1006 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 105 klMinTree880_t0_b0_n1006 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n997 chk_klMinTree880_t0_b0_n1001 chk_klMinTree880_t0_b0_n1005

private theorem chk_klMinTree880_t0_b0_c1007 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 186 klMinTree880_t0_b0_c1007 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1008 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 915 klMinTree880_t0_b0_c1008 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1009 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1644 klMinTree880_t0_b0_c1009 = true := rfl

private theorem chk_klMinTree880_t0_b0_n1010 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 186 klMinTree880_t0_b0_n1010 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c1007 chk_klMinTree880_t0_b0_c1008 chk_klMinTree880_t0_b0_c1009

private theorem chk_klMinTree880_t0_b0_c1011 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 429 klMinTree880_t0_b0_c1011 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1012 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1158 klMinTree880_t0_b0_c1012 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1013 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1887 klMinTree880_t0_b0_c1013 = true := rfl

private theorem chk_klMinTree880_t0_b0_n1014 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 429 klMinTree880_t0_b0_n1014 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c1011 chk_klMinTree880_t0_b0_c1012 chk_klMinTree880_t0_b0_c1013

private theorem chk_klMinTree880_t0_b0_c1015 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 672 klMinTree880_t0_b0_c1015 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1016 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1401 klMinTree880_t0_b0_c1016 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1017 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2130 klMinTree880_t0_b0_c1017 = true := rfl

private theorem chk_klMinTree880_t0_b0_n1018 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 672 klMinTree880_t0_b0_n1018 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c1015 chk_klMinTree880_t0_b0_c1016 chk_klMinTree880_t0_b0_c1017

private theorem chk_klMinTree880_t0_b0_n1019 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 186 klMinTree880_t0_b0_n1019 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n1010 chk_klMinTree880_t0_b0_n1014 chk_klMinTree880_t0_b0_n1018

private theorem chk_klMinTree880_t0_b0_n1020 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 24 klMinTree880_t0_b0_n1020 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n993 chk_klMinTree880_t0_b0_n1006 chk_klMinTree880_t0_b0_n1019

private theorem chk_klMinTree880_t0_b0_c1021 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 51 klMinTree880_t0_b0_c1021 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1022 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 780 klMinTree880_t0_b0_c1022 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1023 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1509 klMinTree880_t0_b0_c1023 = true := rfl

private theorem chk_klMinTree880_t0_b0_n1024 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 51 klMinTree880_t0_b0_n1024 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c1021 chk_klMinTree880_t0_b0_c1022 chk_klMinTree880_t0_b0_c1023

private theorem chk_klMinTree880_t0_b0_c1025 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 294 klMinTree880_t0_b0_c1025 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1026 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1023 klMinTree880_t0_b0_c1026 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1027 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1752 klMinTree880_t0_b0_c1027 = true := rfl

private theorem chk_klMinTree880_t0_b0_n1028 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 294 klMinTree880_t0_b0_n1028 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c1025 chk_klMinTree880_t0_b0_c1026 chk_klMinTree880_t0_b0_c1027

private theorem chk_klMinTree880_t0_b0_c1029 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 537 klMinTree880_t0_b0_c1029 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1030 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1266 klMinTree880_t0_b0_c1030 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1031 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1995 klMinTree880_t0_b0_c1031 = true := rfl

private theorem chk_klMinTree880_t0_b0_n1032 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 537 klMinTree880_t0_b0_n1032 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c1029 chk_klMinTree880_t0_b0_c1030 chk_klMinTree880_t0_b0_c1031

private theorem chk_klMinTree880_t0_b0_n1033 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 51 klMinTree880_t0_b0_n1033 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n1024 chk_klMinTree880_t0_b0_n1028 chk_klMinTree880_t0_b0_n1032

private theorem chk_klMinTree880_t0_b0_c1034 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 132 klMinTree880_t0_b0_c1034 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1035 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 861 klMinTree880_t0_b0_c1035 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1036 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1590 klMinTree880_t0_b0_c1036 = true := rfl

private theorem chk_klMinTree880_t0_b0_n1037 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 132 klMinTree880_t0_b0_n1037 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c1034 chk_klMinTree880_t0_b0_c1035 chk_klMinTree880_t0_b0_c1036

private theorem chk_klMinTree880_t0_b0_c1038 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 375 klMinTree880_t0_b0_c1038 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1039 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1104 klMinTree880_t0_b0_c1039 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1040 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1833 klMinTree880_t0_b0_c1040 = true := rfl

private theorem chk_klMinTree880_t0_b0_n1041 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 375 klMinTree880_t0_b0_n1041 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c1038 chk_klMinTree880_t0_b0_c1039 chk_klMinTree880_t0_b0_c1040

private theorem chk_klMinTree880_t0_b0_c1042 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 618 klMinTree880_t0_b0_c1042 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1043 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1347 klMinTree880_t0_b0_c1043 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1044 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2076 klMinTree880_t0_b0_c1044 = true := rfl

private theorem chk_klMinTree880_t0_b0_n1045 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 618 klMinTree880_t0_b0_n1045 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c1042 chk_klMinTree880_t0_b0_c1043 chk_klMinTree880_t0_b0_c1044

private theorem chk_klMinTree880_t0_b0_n1046 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 132 klMinTree880_t0_b0_n1046 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n1037 chk_klMinTree880_t0_b0_n1041 chk_klMinTree880_t0_b0_n1045

private theorem chk_klMinTree880_t0_b0_c1047 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 213 klMinTree880_t0_b0_c1047 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1048 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 942 klMinTree880_t0_b0_c1048 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1049 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1671 klMinTree880_t0_b0_c1049 = true := rfl

private theorem chk_klMinTree880_t0_b0_n1050 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 213 klMinTree880_t0_b0_n1050 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c1047 chk_klMinTree880_t0_b0_c1048 chk_klMinTree880_t0_b0_c1049

private theorem chk_klMinTree880_t0_b0_c1051 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 456 klMinTree880_t0_b0_c1051 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1052 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1185 klMinTree880_t0_b0_c1052 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1053 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1914 klMinTree880_t0_b0_c1053 = true := rfl

private theorem chk_klMinTree880_t0_b0_n1054 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 456 klMinTree880_t0_b0_n1054 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c1051 chk_klMinTree880_t0_b0_c1052 chk_klMinTree880_t0_b0_c1053

private theorem chk_klMinTree880_t0_b0_c1055 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 699 klMinTree880_t0_b0_c1055 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1056 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1428 klMinTree880_t0_b0_c1056 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1057 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2157 klMinTree880_t0_b0_c1057 = true := rfl

private theorem chk_klMinTree880_t0_b0_n1058 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 699 klMinTree880_t0_b0_n1058 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c1055 chk_klMinTree880_t0_b0_c1056 chk_klMinTree880_t0_b0_c1057

private theorem chk_klMinTree880_t0_b0_n1059 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 213 klMinTree880_t0_b0_n1059 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n1050 chk_klMinTree880_t0_b0_n1054 chk_klMinTree880_t0_b0_n1058

private theorem chk_klMinTree880_t0_b0_n1060 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 51 klMinTree880_t0_b0_n1060 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n1033 chk_klMinTree880_t0_b0_n1046 chk_klMinTree880_t0_b0_n1059

private theorem chk_klMinTree880_t0_b0_c1061 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 78 klMinTree880_t0_b0_c1061 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1062 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 807 klMinTree880_t0_b0_c1062 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1063 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1536 klMinTree880_t0_b0_c1063 = true := rfl

private theorem chk_klMinTree880_t0_b0_n1064 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 78 klMinTree880_t0_b0_n1064 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c1061 chk_klMinTree880_t0_b0_c1062 chk_klMinTree880_t0_b0_c1063

private theorem chk_klMinTree880_t0_b0_c1065 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 321 klMinTree880_t0_b0_c1065 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1066 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1050 klMinTree880_t0_b0_c1066 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1067 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1779 klMinTree880_t0_b0_c1067 = true := rfl

private theorem chk_klMinTree880_t0_b0_n1068 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 321 klMinTree880_t0_b0_n1068 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c1065 chk_klMinTree880_t0_b0_c1066 chk_klMinTree880_t0_b0_c1067

private theorem chk_klMinTree880_t0_b0_c1069 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 564 klMinTree880_t0_b0_c1069 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1070 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1293 klMinTree880_t0_b0_c1070 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1071 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2022 klMinTree880_t0_b0_c1071 = true := rfl

private theorem chk_klMinTree880_t0_b0_n1072 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 564 klMinTree880_t0_b0_n1072 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c1069 chk_klMinTree880_t0_b0_c1070 chk_klMinTree880_t0_b0_c1071

private theorem chk_klMinTree880_t0_b0_n1073 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 78 klMinTree880_t0_b0_n1073 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n1064 chk_klMinTree880_t0_b0_n1068 chk_klMinTree880_t0_b0_n1072

private theorem chk_klMinTree880_t0_b0_c1074 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 159 klMinTree880_t0_b0_c1074 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1075 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 888 klMinTree880_t0_b0_c1075 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1076 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1617 klMinTree880_t0_b0_c1076 = true := rfl

private theorem chk_klMinTree880_t0_b0_n1077 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 159 klMinTree880_t0_b0_n1077 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c1074 chk_klMinTree880_t0_b0_c1075 chk_klMinTree880_t0_b0_c1076

private theorem chk_klMinTree880_t0_b0_c1078 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 402 klMinTree880_t0_b0_c1078 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1079 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1131 klMinTree880_t0_b0_c1079 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1080 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1860 klMinTree880_t0_b0_c1080 = true := rfl

private theorem chk_klMinTree880_t0_b0_n1081 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 402 klMinTree880_t0_b0_n1081 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c1078 chk_klMinTree880_t0_b0_c1079 chk_klMinTree880_t0_b0_c1080

private theorem chk_klMinTree880_t0_b0_c1082 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 645 klMinTree880_t0_b0_c1082 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1083 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1374 klMinTree880_t0_b0_c1083 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1084 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2103 klMinTree880_t0_b0_c1084 = true := rfl

private theorem chk_klMinTree880_t0_b0_n1085 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 645 klMinTree880_t0_b0_n1085 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c1082 chk_klMinTree880_t0_b0_c1083 chk_klMinTree880_t0_b0_c1084

private theorem chk_klMinTree880_t0_b0_n1086 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 159 klMinTree880_t0_b0_n1086 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n1077 chk_klMinTree880_t0_b0_n1081 chk_klMinTree880_t0_b0_n1085

private theorem chk_klMinTree880_t0_b0_c1087 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 240 klMinTree880_t0_b0_c1087 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1088 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 969 klMinTree880_t0_b0_c1088 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1089 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1698 klMinTree880_t0_b0_c1089 = true := rfl

private theorem chk_klMinTree880_t0_b0_n1090 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 240 klMinTree880_t0_b0_n1090 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c1087 chk_klMinTree880_t0_b0_c1088 chk_klMinTree880_t0_b0_c1089

private theorem chk_klMinTree880_t0_b0_c1091 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 483 klMinTree880_t0_b0_c1091 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1092 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1212 klMinTree880_t0_b0_c1092 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1093 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1941 klMinTree880_t0_b0_c1093 = true := rfl

private theorem chk_klMinTree880_t0_b0_n1094 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 483 klMinTree880_t0_b0_n1094 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c1091 chk_klMinTree880_t0_b0_c1092 chk_klMinTree880_t0_b0_c1093

private theorem chk_klMinTree880_t0_b0_c1095 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 726 klMinTree880_t0_b0_c1095 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1096 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1455 klMinTree880_t0_b0_c1096 = true := rfl

private theorem chk_klMinTree880_t0_b0_c1097 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2184 klMinTree880_t0_b0_c1097 = true := rfl

private theorem chk_klMinTree880_t0_b0_n1098 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 726 klMinTree880_t0_b0_n1098 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c1095 chk_klMinTree880_t0_b0_c1096 chk_klMinTree880_t0_b0_c1097

private theorem chk_klMinTree880_t0_b0_n1099 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 240 klMinTree880_t0_b0_n1099 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n1090 chk_klMinTree880_t0_b0_n1094 chk_klMinTree880_t0_b0_n1098

private theorem chk_klMinTree880_t0_b0_n1100 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 78 klMinTree880_t0_b0_n1100 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n1073 chk_klMinTree880_t0_b0_n1086 chk_klMinTree880_t0_b0_n1099

private theorem chk_klMinTree880_t0_p022 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 24 klMinTree880_t0_p022 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n1020 chk_klMinTree880_t0_b0_n1060 chk_klMinTree880_t0_b0_n1100

private theorem chk_klMinTree880_t0_b1_c0 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1 klMinTree880_t0_b1_c0 = true := rfl

private theorem chk_klMinTree880_t0_b1_c1 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 730 klMinTree880_t0_b1_c1 = true := rfl

private theorem chk_klMinTree880_t0_b1_c2 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1459 klMinTree880_t0_b1_c2 = true := rfl

private theorem chk_klMinTree880_t0_b1_n3 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 1 klMinTree880_t0_b1_n3 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c0 chk_klMinTree880_t0_b1_c1 chk_klMinTree880_t0_b1_c2

private theorem chk_klMinTree880_t0_b1_c4 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 244 klMinTree880_t0_b1_c4 = true := rfl

private theorem chk_klMinTree880_t0_b1_c5 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 973 klMinTree880_t0_b1_c5 = true := rfl

private theorem chk_klMinTree880_t0_b1_c6 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1702 klMinTree880_t0_b1_c6 = true := rfl

private theorem chk_klMinTree880_t0_b1_n7 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 244 klMinTree880_t0_b1_n7 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c4 chk_klMinTree880_t0_b1_c5 chk_klMinTree880_t0_b1_c6

private theorem chk_klMinTree880_t0_b1_c8 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 487 klMinTree880_t0_b1_c8 = true := rfl

private theorem chk_klMinTree880_t0_b1_c9 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1216 klMinTree880_t0_b1_c9 = true := rfl

private theorem chk_klMinTree880_t0_b1_c10 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1945 klMinTree880_t0_b1_c10 = true := rfl

private theorem chk_klMinTree880_t0_b1_n11 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 487 klMinTree880_t0_b1_n11 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c8 chk_klMinTree880_t0_b1_c9 chk_klMinTree880_t0_b1_c10

private theorem chk_klMinTree880_t0_b1_n12 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 1 klMinTree880_t0_b1_n12 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n3 chk_klMinTree880_t0_b1_n7 chk_klMinTree880_t0_b1_n11

private theorem chk_klMinTree880_t0_b1_c13 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 82 klMinTree880_t0_b1_c13 = true := rfl

private theorem chk_klMinTree880_t0_b1_c14 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 811 klMinTree880_t0_b1_c14 = true := rfl

private theorem chk_klMinTree880_t0_b1_c15 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1540 klMinTree880_t0_b1_c15 = true := rfl

private theorem chk_klMinTree880_t0_b1_n16 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 82 klMinTree880_t0_b1_n16 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c13 chk_klMinTree880_t0_b1_c14 chk_klMinTree880_t0_b1_c15

private theorem chk_klMinTree880_t0_b1_c17 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 325 klMinTree880_t0_b1_c17 = true := rfl

private theorem chk_klMinTree880_t0_b1_c18 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1054 klMinTree880_t0_b1_c18 = true := rfl

private theorem chk_klMinTree880_t0_b1_c19 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1783 klMinTree880_t0_b1_c19 = true := rfl

private theorem chk_klMinTree880_t0_b1_n20 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 325 klMinTree880_t0_b1_n20 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c17 chk_klMinTree880_t0_b1_c18 chk_klMinTree880_t0_b1_c19

private theorem chk_klMinTree880_t0_b1_c21 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 568 klMinTree880_t0_b1_c21 = true := rfl

private theorem chk_klMinTree880_t0_b1_c22 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1297 klMinTree880_t0_b1_c22 = true := rfl

private theorem chk_klMinTree880_t0_b1_c23 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2026 klMinTree880_t0_b1_c23 = true := rfl

private theorem chk_klMinTree880_t0_b1_n24 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 568 klMinTree880_t0_b1_n24 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c21 chk_klMinTree880_t0_b1_c22 chk_klMinTree880_t0_b1_c23

private theorem chk_klMinTree880_t0_b1_n25 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 82 klMinTree880_t0_b1_n25 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n16 chk_klMinTree880_t0_b1_n20 chk_klMinTree880_t0_b1_n24

private theorem chk_klMinTree880_t0_b1_c26 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 163 klMinTree880_t0_b1_c26 = true := rfl

private theorem chk_klMinTree880_t0_b1_c27 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 892 klMinTree880_t0_b1_c27 = true := rfl

private theorem chk_klMinTree880_t0_b1_c28 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1621 klMinTree880_t0_b1_c28 = true := rfl

private theorem chk_klMinTree880_t0_b1_n29 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 163 klMinTree880_t0_b1_n29 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c26 chk_klMinTree880_t0_b1_c27 chk_klMinTree880_t0_b1_c28

private theorem chk_klMinTree880_t0_b1_c30 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 406 klMinTree880_t0_b1_c30 = true := rfl

private theorem chk_klMinTree880_t0_b1_c31 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1135 klMinTree880_t0_b1_c31 = true := rfl

private theorem chk_klMinTree880_t0_b1_c32 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1864 klMinTree880_t0_b1_c32 = true := rfl

private theorem chk_klMinTree880_t0_b1_n33 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 406 klMinTree880_t0_b1_n33 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c30 chk_klMinTree880_t0_b1_c31 chk_klMinTree880_t0_b1_c32

private theorem chk_klMinTree880_t0_b1_c34 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 649 klMinTree880_t0_b1_c34 = true := rfl

private theorem chk_klMinTree880_t0_b1_c35 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1378 klMinTree880_t0_b1_c35 = true := rfl

private theorem chk_klMinTree880_t0_b1_c36 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2107 klMinTree880_t0_b1_c36 = true := rfl

private theorem chk_klMinTree880_t0_b1_n37 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 649 klMinTree880_t0_b1_n37 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c34 chk_klMinTree880_t0_b1_c35 chk_klMinTree880_t0_b1_c36

private theorem chk_klMinTree880_t0_b1_n38 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 163 klMinTree880_t0_b1_n38 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n29 chk_klMinTree880_t0_b1_n33 chk_klMinTree880_t0_b1_n37

private theorem chk_klMinTree880_t0_b1_n39 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 1 klMinTree880_t0_b1_n39 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n12 chk_klMinTree880_t0_b1_n25 chk_klMinTree880_t0_b1_n38

private theorem chk_klMinTree880_t0_b1_c40 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 28 klMinTree880_t0_b1_c40 = true := rfl

private theorem chk_klMinTree880_t0_b1_c41 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 757 klMinTree880_t0_b1_c41 = true := rfl

private theorem chk_klMinTree880_t0_b1_c42 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1486 klMinTree880_t0_b1_c42 = true := rfl

private theorem chk_klMinTree880_t0_b1_n43 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 28 klMinTree880_t0_b1_n43 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c40 chk_klMinTree880_t0_b1_c41 chk_klMinTree880_t0_b1_c42

private theorem chk_klMinTree880_t0_b1_c44 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 271 klMinTree880_t0_b1_c44 = true := rfl

private theorem chk_klMinTree880_t0_b1_c45 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1000 klMinTree880_t0_b1_c45 = true := rfl

private theorem chk_klMinTree880_t0_b1_c46 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1729 klMinTree880_t0_b1_c46 = true := rfl

private theorem chk_klMinTree880_t0_b1_n47 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 271 klMinTree880_t0_b1_n47 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c44 chk_klMinTree880_t0_b1_c45 chk_klMinTree880_t0_b1_c46

private theorem chk_klMinTree880_t0_b1_c48 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 514 klMinTree880_t0_b1_c48 = true := rfl

private theorem chk_klMinTree880_t0_b1_c49 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1243 klMinTree880_t0_b1_c49 = true := rfl

private theorem chk_klMinTree880_t0_b1_c50 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1972 klMinTree880_t0_b1_c50 = true := rfl

private theorem chk_klMinTree880_t0_b1_n51 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 514 klMinTree880_t0_b1_n51 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c48 chk_klMinTree880_t0_b1_c49 chk_klMinTree880_t0_b1_c50

private theorem chk_klMinTree880_t0_b1_n52 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 28 klMinTree880_t0_b1_n52 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n43 chk_klMinTree880_t0_b1_n47 chk_klMinTree880_t0_b1_n51

private theorem chk_klMinTree880_t0_b1_c53 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 109 klMinTree880_t0_b1_c53 = true := rfl

private theorem chk_klMinTree880_t0_b1_c54 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 838 klMinTree880_t0_b1_c54 = true := rfl

private theorem chk_klMinTree880_t0_b1_c55 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1567 klMinTree880_t0_b1_c55 = true := rfl

private theorem chk_klMinTree880_t0_b1_n56 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 109 klMinTree880_t0_b1_n56 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c53 chk_klMinTree880_t0_b1_c54 chk_klMinTree880_t0_b1_c55

private theorem chk_klMinTree880_t0_b1_c57 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 352 klMinTree880_t0_b1_c57 = true := rfl

private theorem chk_klMinTree880_t0_b1_c58 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1081 klMinTree880_t0_b1_c58 = true := rfl

private theorem chk_klMinTree880_t0_b1_c59 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1810 klMinTree880_t0_b1_c59 = true := rfl

private theorem chk_klMinTree880_t0_b1_n60 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 352 klMinTree880_t0_b1_n60 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c57 chk_klMinTree880_t0_b1_c58 chk_klMinTree880_t0_b1_c59

private theorem chk_klMinTree880_t0_b1_c61 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 595 klMinTree880_t0_b1_c61 = true := rfl

private theorem chk_klMinTree880_t0_b1_c62 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1324 klMinTree880_t0_b1_c62 = true := rfl

private theorem chk_klMinTree880_t0_b1_c63 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2053 klMinTree880_t0_b1_c63 = true := rfl

private theorem chk_klMinTree880_t0_b1_n64 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 595 klMinTree880_t0_b1_n64 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c61 chk_klMinTree880_t0_b1_c62 chk_klMinTree880_t0_b1_c63

private theorem chk_klMinTree880_t0_b1_n65 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 109 klMinTree880_t0_b1_n65 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n56 chk_klMinTree880_t0_b1_n60 chk_klMinTree880_t0_b1_n64

private theorem chk_klMinTree880_t0_b1_c66 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 190 klMinTree880_t0_b1_c66 = true := rfl

private theorem chk_klMinTree880_t0_b1_c67 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 919 klMinTree880_t0_b1_c67 = true := rfl

private theorem chk_klMinTree880_t0_b1_c68 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1648 klMinTree880_t0_b1_c68 = true := rfl

private theorem chk_klMinTree880_t0_b1_n69 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 190 klMinTree880_t0_b1_n69 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c66 chk_klMinTree880_t0_b1_c67 chk_klMinTree880_t0_b1_c68

private theorem chk_klMinTree880_t0_b1_c70 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 433 klMinTree880_t0_b1_c70 = true := rfl

private theorem chk_klMinTree880_t0_b1_c71 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1162 klMinTree880_t0_b1_c71 = true := rfl

private theorem chk_klMinTree880_t0_b1_c72 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1891 klMinTree880_t0_b1_c72 = true := rfl

private theorem chk_klMinTree880_t0_b1_n73 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 433 klMinTree880_t0_b1_n73 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c70 chk_klMinTree880_t0_b1_c71 chk_klMinTree880_t0_b1_c72

private theorem chk_klMinTree880_t0_b1_c74 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 676 klMinTree880_t0_b1_c74 = true := rfl

private theorem chk_klMinTree880_t0_b1_c75 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1405 klMinTree880_t0_b1_c75 = true := rfl

private theorem chk_klMinTree880_t0_b1_c76 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2134 klMinTree880_t0_b1_c76 = true := rfl

private theorem chk_klMinTree880_t0_b1_n77 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 676 klMinTree880_t0_b1_n77 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c74 chk_klMinTree880_t0_b1_c75 chk_klMinTree880_t0_b1_c76

private theorem chk_klMinTree880_t0_b1_n78 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 190 klMinTree880_t0_b1_n78 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n69 chk_klMinTree880_t0_b1_n73 chk_klMinTree880_t0_b1_n77

private theorem chk_klMinTree880_t0_b1_n79 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 28 klMinTree880_t0_b1_n79 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n52 chk_klMinTree880_t0_b1_n65 chk_klMinTree880_t0_b1_n78

private theorem chk_klMinTree880_t0_b1_c80 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 55 klMinTree880_t0_b1_c80 = true := rfl

private theorem chk_klMinTree880_t0_b1_c81 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 784 klMinTree880_t0_b1_c81 = true := rfl

private theorem chk_klMinTree880_t0_b1_c82 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1513 klMinTree880_t0_b1_c82 = true := rfl

private theorem chk_klMinTree880_t0_b1_n83 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 55 klMinTree880_t0_b1_n83 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c80 chk_klMinTree880_t0_b1_c81 chk_klMinTree880_t0_b1_c82

private theorem chk_klMinTree880_t0_b1_c84 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 298 klMinTree880_t0_b1_c84 = true := rfl

private theorem chk_klMinTree880_t0_b1_c85 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1027 klMinTree880_t0_b1_c85 = true := rfl

private theorem chk_klMinTree880_t0_b1_c86 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1756 klMinTree880_t0_b1_c86 = true := rfl

private theorem chk_klMinTree880_t0_b1_n87 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 298 klMinTree880_t0_b1_n87 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c84 chk_klMinTree880_t0_b1_c85 chk_klMinTree880_t0_b1_c86

private theorem chk_klMinTree880_t0_b1_c88 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 541 klMinTree880_t0_b1_c88 = true := rfl

private theorem chk_klMinTree880_t0_b1_c89 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1270 klMinTree880_t0_b1_c89 = true := rfl

private theorem chk_klMinTree880_t0_b1_c90 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1999 klMinTree880_t0_b1_c90 = true := rfl

private theorem chk_klMinTree880_t0_b1_n91 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 541 klMinTree880_t0_b1_n91 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c88 chk_klMinTree880_t0_b1_c89 chk_klMinTree880_t0_b1_c90

private theorem chk_klMinTree880_t0_b1_n92 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 55 klMinTree880_t0_b1_n92 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n83 chk_klMinTree880_t0_b1_n87 chk_klMinTree880_t0_b1_n91

private theorem chk_klMinTree880_t0_b1_c93 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 136 klMinTree880_t0_b1_c93 = true := rfl

private theorem chk_klMinTree880_t0_b1_c94 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 865 klMinTree880_t0_b1_c94 = true := rfl

private theorem chk_klMinTree880_t0_b1_c95 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1594 klMinTree880_t0_b1_c95 = true := rfl

private theorem chk_klMinTree880_t0_b1_n96 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 136 klMinTree880_t0_b1_n96 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c93 chk_klMinTree880_t0_b1_c94 chk_klMinTree880_t0_b1_c95

private theorem chk_klMinTree880_t0_b1_c97 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 379 klMinTree880_t0_b1_c97 = true := rfl

private theorem chk_klMinTree880_t0_b1_c98 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1108 klMinTree880_t0_b1_c98 = true := rfl

private theorem chk_klMinTree880_t0_b1_c99 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1837 klMinTree880_t0_b1_c99 = true := rfl

private theorem chk_klMinTree880_t0_b1_n100 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 379 klMinTree880_t0_b1_n100 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c97 chk_klMinTree880_t0_b1_c98 chk_klMinTree880_t0_b1_c99

private theorem chk_klMinTree880_t0_b1_c101 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 622 klMinTree880_t0_b1_c101 = true := rfl

private theorem chk_klMinTree880_t0_b1_c102 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1351 klMinTree880_t0_b1_c102 = true := rfl

private theorem chk_klMinTree880_t0_b1_c103 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2080 klMinTree880_t0_b1_c103 = true := rfl

private theorem chk_klMinTree880_t0_b1_n104 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 622 klMinTree880_t0_b1_n104 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c101 chk_klMinTree880_t0_b1_c102 chk_klMinTree880_t0_b1_c103

private theorem chk_klMinTree880_t0_b1_n105 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 136 klMinTree880_t0_b1_n105 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n96 chk_klMinTree880_t0_b1_n100 chk_klMinTree880_t0_b1_n104

private theorem chk_klMinTree880_t0_b1_c106 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 217 klMinTree880_t0_b1_c106 = true := rfl

private theorem chk_klMinTree880_t0_b1_c107 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 946 klMinTree880_t0_b1_c107 = true := rfl

private theorem chk_klMinTree880_t0_b1_c108 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1675 klMinTree880_t0_b1_c108 = true := rfl

private theorem chk_klMinTree880_t0_b1_n109 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 217 klMinTree880_t0_b1_n109 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c106 chk_klMinTree880_t0_b1_c107 chk_klMinTree880_t0_b1_c108

private theorem chk_klMinTree880_t0_b1_c110 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 460 klMinTree880_t0_b1_c110 = true := rfl

private theorem chk_klMinTree880_t0_b1_c111 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1189 klMinTree880_t0_b1_c111 = true := rfl

private theorem chk_klMinTree880_t0_b1_c112 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1918 klMinTree880_t0_b1_c112 = true := rfl

private theorem chk_klMinTree880_t0_b1_n113 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 460 klMinTree880_t0_b1_n113 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c110 chk_klMinTree880_t0_b1_c111 chk_klMinTree880_t0_b1_c112

private theorem chk_klMinTree880_t0_b1_c114 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 703 klMinTree880_t0_b1_c114 = true := rfl

private theorem chk_klMinTree880_t0_b1_c115 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1432 klMinTree880_t0_b1_c115 = true := rfl

private theorem chk_klMinTree880_t0_b1_c116 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2161 klMinTree880_t0_b1_c116 = true := rfl

private theorem chk_klMinTree880_t0_b1_n117 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 703 klMinTree880_t0_b1_n117 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c114 chk_klMinTree880_t0_b1_c115 chk_klMinTree880_t0_b1_c116

private theorem chk_klMinTree880_t0_b1_n118 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 217 klMinTree880_t0_b1_n118 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n109 chk_klMinTree880_t0_b1_n113 chk_klMinTree880_t0_b1_n117

private theorem chk_klMinTree880_t0_b1_n119 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 55 klMinTree880_t0_b1_n119 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n92 chk_klMinTree880_t0_b1_n105 chk_klMinTree880_t0_b1_n118

private theorem chk_klMinTree880_t0_p100 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 1 klMinTree880_t0_p100 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n39 chk_klMinTree880_t0_b1_n79 chk_klMinTree880_t0_b1_n119

/-- Verified `klMinCheckSub0` certificate shard `ZeroE` (`55,898` leaves). -/
theorem klMinTree880_checkZeroE :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 24 klMinTree880_t0_p022 = true ∧
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 1 klMinTree880_t0_p100 = true :=
  ⟨chk_klMinTree880_t0_p022, chk_klMinTree880_t0_p100⟩

end
