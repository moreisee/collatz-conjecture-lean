module

public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeZero
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeTwo

/-!
# Krasikov–Lagarias `γ = 22/25 = 0.880` Check Shard `TwoM`

Kernel-verified `klMinCheckSub2` leaf-inequality shard covering `2` depth-3 subtrees
(`p221`, `p222`; `72,938` leaves) of `klMinTree880_t2`.
-/

@[expose] public section

private theorem chk_klMinTree880_t2_b2_c942 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 17 klMinTree880_t2_b2_c942 = true := rfl

private theorem chk_klMinTree880_t2_b2_c943 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 746 klMinTree880_t2_b2_c943 = true := rfl

private theorem chk_klMinTree880_t2_b2_c944 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1475 klMinTree880_t2_b2_c944 = true := rfl

private theorem chk_klMinTree880_t2_b2_n945 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 17 klMinTree880_t2_b2_n945 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c942 chk_klMinTree880_t2_b2_c943 chk_klMinTree880_t2_b2_c944

private theorem chk_klMinTree880_t2_b2_c946 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 260 klMinTree880_t2_b2_c946 = true := rfl

private theorem chk_klMinTree880_t2_b2_c947 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 989 klMinTree880_t2_b2_c947 = true := rfl

private theorem chk_klMinTree880_t2_b2_c948 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1718 klMinTree880_t2_b2_c948 = true := rfl

private theorem chk_klMinTree880_t2_b2_n949 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 260 klMinTree880_t2_b2_n949 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c946 chk_klMinTree880_t2_b2_c947 chk_klMinTree880_t2_b2_c948

private theorem chk_klMinTree880_t2_b2_c950 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 503 klMinTree880_t2_b2_c950 = true := rfl

private theorem chk_klMinTree880_t2_b2_c951 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1232 klMinTree880_t2_b2_c951 = true := rfl

private theorem chk_klMinTree880_t2_b2_c952 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1961 klMinTree880_t2_b2_c952 = true := rfl

private theorem chk_klMinTree880_t2_b2_n953 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 503 klMinTree880_t2_b2_n953 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c950 chk_klMinTree880_t2_b2_c951 chk_klMinTree880_t2_b2_c952

private theorem chk_klMinTree880_t2_b2_n954 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 17 klMinTree880_t2_b2_n954 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n945 chk_klMinTree880_t2_b2_n949 chk_klMinTree880_t2_b2_n953

private theorem chk_klMinTree880_t2_b2_c955 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 98 klMinTree880_t2_b2_c955 = true := rfl

private theorem chk_klMinTree880_t2_b2_c956 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 827 klMinTree880_t2_b2_c956 = true := rfl

private theorem chk_klMinTree880_t2_b2_c957 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3014 klMinTree880_t2_b2_c957 = true := rfl

private theorem chk_klMinTree880_t2_b2_c958 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5201 klMinTree880_t2_b2_c958 = true := rfl

private theorem chk_klMinTree880_t2_b2_n959 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 827 klMinTree880_t2_b2_n959 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c956 chk_klMinTree880_t2_b2_c957 chk_klMinTree880_t2_b2_c958

private theorem chk_klMinTree880_t2_b2_c960 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1556 klMinTree880_t2_b2_c960 = true := rfl

private theorem chk_klMinTree880_t2_b2_c961 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3743 klMinTree880_t2_b2_c961 = true := rfl

private theorem chk_klMinTree880_t2_b2_c962 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5930 klMinTree880_t2_b2_c962 = true := rfl

private theorem chk_klMinTree880_t2_b2_n963 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1556 klMinTree880_t2_b2_n963 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c960 chk_klMinTree880_t2_b2_c961 chk_klMinTree880_t2_b2_c962

private theorem chk_klMinTree880_t2_b2_n964 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 98 klMinTree880_t2_b2_n964 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c955 chk_klMinTree880_t2_b2_n959 chk_klMinTree880_t2_b2_n963

private theorem chk_klMinTree880_t2_b2_c965 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 341 klMinTree880_t2_b2_c965 = true := rfl

private theorem chk_klMinTree880_t2_b2_c966 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1070 klMinTree880_t2_b2_c966 = true := rfl

private theorem chk_klMinTree880_t2_b2_c967 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3257 klMinTree880_t2_b2_c967 = true := rfl

private theorem chk_klMinTree880_t2_b2_c968 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5444 klMinTree880_t2_b2_c968 = true := rfl

private theorem chk_klMinTree880_t2_b2_n969 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1070 klMinTree880_t2_b2_n969 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c966 chk_klMinTree880_t2_b2_c967 chk_klMinTree880_t2_b2_c968

private theorem chk_klMinTree880_t2_b2_c970 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1799 klMinTree880_t2_b2_c970 = true := rfl

private theorem chk_klMinTree880_t2_b2_n971 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 341 klMinTree880_t2_b2_n971 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c965 chk_klMinTree880_t2_b2_n969 chk_klMinTree880_t2_b2_c970

private theorem chk_klMinTree880_t2_b2_c972 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 584 klMinTree880_t2_b2_c972 = true := rfl

private theorem chk_klMinTree880_t2_b2_c973 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2771 klMinTree880_t2_b2_c973 = true := rfl

private theorem chk_klMinTree880_t2_b2_c974 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4958 klMinTree880_t2_b2_c974 = true := rfl

private theorem chk_klMinTree880_t2_b2_n975 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 584 klMinTree880_t2_b2_n975 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c972 chk_klMinTree880_t2_b2_c973 chk_klMinTree880_t2_b2_c974

private theorem chk_klMinTree880_t2_b2_c976 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1313 klMinTree880_t2_b2_c976 = true := rfl

private theorem chk_klMinTree880_t2_b2_c977 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2042 klMinTree880_t2_b2_c977 = true := rfl

private theorem chk_klMinTree880_t2_b2_n978 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 584 klMinTree880_t2_b2_n978 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n975 chk_klMinTree880_t2_b2_c976 chk_klMinTree880_t2_b2_c977

private theorem chk_klMinTree880_t2_b2_n979 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 98 klMinTree880_t2_b2_n979 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n964 chk_klMinTree880_t2_b2_n971 chk_klMinTree880_t2_b2_n978

private theorem chk_klMinTree880_t2_b2_c980 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 179 klMinTree880_t2_b2_c980 = true := rfl

private theorem chk_klMinTree880_t2_b2_c981 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 908 klMinTree880_t2_b2_c981 = true := rfl

private theorem chk_klMinTree880_t2_b2_c982 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3095 klMinTree880_t2_b2_c982 = true := rfl

private theorem chk_klMinTree880_t2_b2_c983 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5282 klMinTree880_t2_b2_c983 = true := rfl

private theorem chk_klMinTree880_t2_b2_n984 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 908 klMinTree880_t2_b2_n984 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c981 chk_klMinTree880_t2_b2_c982 chk_klMinTree880_t2_b2_c983

private theorem chk_klMinTree880_t2_b2_c985 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1637 klMinTree880_t2_b2_c985 = true := rfl

private theorem chk_klMinTree880_t2_b2_c986 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3824 klMinTree880_t2_b2_c986 = true := rfl

private theorem chk_klMinTree880_t2_b2_c987 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 6011 klMinTree880_t2_b2_c987 = true := rfl

private theorem chk_klMinTree880_t2_b2_n988 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1637 klMinTree880_t2_b2_n988 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c985 chk_klMinTree880_t2_b2_c986 chk_klMinTree880_t2_b2_c987

private theorem chk_klMinTree880_t2_b2_n989 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 179 klMinTree880_t2_b2_n989 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c980 chk_klMinTree880_t2_b2_n984 chk_klMinTree880_t2_b2_n988

private theorem chk_klMinTree880_t2_b2_c990 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 422 klMinTree880_t2_b2_c990 = true := rfl

private theorem chk_klMinTree880_t2_b2_c991 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2609 klMinTree880_t2_b2_c991 = true := rfl

private theorem chk_klMinTree880_t2_b2_c992 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4796 klMinTree880_t2_b2_c992 = true := rfl

private theorem chk_klMinTree880_t2_b2_n993 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 422 klMinTree880_t2_b2_n993 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c990 chk_klMinTree880_t2_b2_c991 chk_klMinTree880_t2_b2_c992

private theorem chk_klMinTree880_t2_b2_c994 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1151 klMinTree880_t2_b2_c994 = true := rfl

private theorem chk_klMinTree880_t2_b2_c995 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1880 klMinTree880_t2_b2_c995 = true := rfl

private theorem chk_klMinTree880_t2_b2_n996 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 422 klMinTree880_t2_b2_n996 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n993 chk_klMinTree880_t2_b2_c994 chk_klMinTree880_t2_b2_c995

private theorem chk_klMinTree880_t2_b2_c997 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 665 klMinTree880_t2_b2_c997 = true := rfl

private theorem chk_klMinTree880_t2_b2_c998 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1394 klMinTree880_t2_b2_c998 = true := rfl

private theorem chk_klMinTree880_t2_b2_c999 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2123 klMinTree880_t2_b2_c999 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1000 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 665 klMinTree880_t2_b2_n1000 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c997 chk_klMinTree880_t2_b2_c998 chk_klMinTree880_t2_b2_c999

private theorem chk_klMinTree880_t2_b2_n1001 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 179 klMinTree880_t2_b2_n1001 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n989 chk_klMinTree880_t2_b2_n996 chk_klMinTree880_t2_b2_n1000

private theorem chk_klMinTree880_t2_b2_n1002 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 17 klMinTree880_t2_b2_n1002 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n954 chk_klMinTree880_t2_b2_n979 chk_klMinTree880_t2_b2_n1001

private theorem chk_klMinTree880_t2_b2_c1003 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 44 klMinTree880_t2_b2_c1003 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1004 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2231 klMinTree880_t2_b2_c1004 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1005 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4418 klMinTree880_t2_b2_c1005 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1006 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 44 klMinTree880_t2_b2_n1006 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1003 chk_klMinTree880_t2_b2_c1004 chk_klMinTree880_t2_b2_c1005

private theorem chk_klMinTree880_t2_b2_c1007 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 773 klMinTree880_t2_b2_c1007 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1008 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1502 klMinTree880_t2_b2_c1008 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1009 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 44 klMinTree880_t2_b2_n1009 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n1006 chk_klMinTree880_t2_b2_c1007 chk_klMinTree880_t2_b2_c1008

private theorem chk_klMinTree880_t2_b2_c1010 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 287 klMinTree880_t2_b2_c1010 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1011 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1016 klMinTree880_t2_b2_c1011 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1012 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1745 klMinTree880_t2_b2_c1012 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1013 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 287 klMinTree880_t2_b2_n1013 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1010 chk_klMinTree880_t2_b2_c1011 chk_klMinTree880_t2_b2_c1012

private theorem chk_klMinTree880_t2_b2_c1014 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 530 klMinTree880_t2_b2_c1014 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1015 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1259 klMinTree880_t2_b2_c1015 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1016 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1988 klMinTree880_t2_b2_c1016 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1017 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 530 klMinTree880_t2_b2_n1017 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1014 chk_klMinTree880_t2_b2_c1015 chk_klMinTree880_t2_b2_c1016

private theorem chk_klMinTree880_t2_b2_n1018 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 44 klMinTree880_t2_b2_n1018 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n1009 chk_klMinTree880_t2_b2_n1013 chk_klMinTree880_t2_b2_n1017

private theorem chk_klMinTree880_t2_b2_c1019 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 125 klMinTree880_t2_b2_c1019 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1020 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 854 klMinTree880_t2_b2_c1020 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1021 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1583 klMinTree880_t2_b2_c1021 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1022 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3770 klMinTree880_t2_b2_c1022 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1023 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5957 klMinTree880_t2_b2_c1023 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1024 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1583 klMinTree880_t2_b2_n1024 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1021 chk_klMinTree880_t2_b2_c1022 chk_klMinTree880_t2_b2_c1023

private theorem chk_klMinTree880_t2_b2_n1025 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 125 klMinTree880_t2_b2_n1025 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1019 chk_klMinTree880_t2_b2_c1020 chk_klMinTree880_t2_b2_n1024

private theorem chk_klMinTree880_t2_b2_c1026 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 368 klMinTree880_t2_b2_c1026 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1027 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1097 klMinTree880_t2_b2_c1027 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1028 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1826 klMinTree880_t2_b2_c1028 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1029 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 368 klMinTree880_t2_b2_n1029 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1026 chk_klMinTree880_t2_b2_c1027 chk_klMinTree880_t2_b2_c1028

private theorem chk_klMinTree880_t2_b2_c1030 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 611 klMinTree880_t2_b2_c1030 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1031 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2798 klMinTree880_t2_b2_c1031 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1032 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4985 klMinTree880_t2_b2_c1032 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1033 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 611 klMinTree880_t2_b2_n1033 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1030 chk_klMinTree880_t2_b2_c1031 chk_klMinTree880_t2_b2_c1032

private theorem chk_klMinTree880_t2_b2_c1034 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1340 klMinTree880_t2_b2_c1034 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1035 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2069 klMinTree880_t2_b2_c1035 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1036 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 611 klMinTree880_t2_b2_n1036 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n1033 chk_klMinTree880_t2_b2_c1034 chk_klMinTree880_t2_b2_c1035

private theorem chk_klMinTree880_t2_b2_n1037 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 125 klMinTree880_t2_b2_n1037 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n1025 chk_klMinTree880_t2_b2_n1029 chk_klMinTree880_t2_b2_n1036

private theorem chk_klMinTree880_t2_b2_c1038 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 206 klMinTree880_t2_b2_c1038 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1039 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 935 klMinTree880_t2_b2_c1039 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1040 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1664 klMinTree880_t2_b2_c1040 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1041 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 206 klMinTree880_t2_b2_n1041 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1038 chk_klMinTree880_t2_b2_c1039 chk_klMinTree880_t2_b2_c1040

private theorem chk_klMinTree880_t2_b2_c1042 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 449 klMinTree880_t2_b2_c1042 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1043 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2636 klMinTree880_t2_b2_c1043 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1044 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4823 klMinTree880_t2_b2_c1044 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1045 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 449 klMinTree880_t2_b2_n1045 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1042 chk_klMinTree880_t2_b2_c1043 chk_klMinTree880_t2_b2_c1044

private theorem chk_klMinTree880_t2_b2_c1046 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1178 klMinTree880_t2_b2_c1046 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1047 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1907 klMinTree880_t2_b2_c1047 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1048 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 449 klMinTree880_t2_b2_n1048 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n1045 chk_klMinTree880_t2_b2_c1046 chk_klMinTree880_t2_b2_c1047

private theorem chk_klMinTree880_t2_b2_c1049 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 692 klMinTree880_t2_b2_c1049 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1050 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2879 klMinTree880_t2_b2_c1050 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1051 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5066 klMinTree880_t2_b2_c1051 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1052 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 692 klMinTree880_t2_b2_n1052 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1049 chk_klMinTree880_t2_b2_c1050 chk_klMinTree880_t2_b2_c1051

private theorem chk_klMinTree880_t2_b2_c1053 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1421 klMinTree880_t2_b2_c1053 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1054 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2150 klMinTree880_t2_b2_c1054 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1055 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 692 klMinTree880_t2_b2_n1055 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n1052 chk_klMinTree880_t2_b2_c1053 chk_klMinTree880_t2_b2_c1054

private theorem chk_klMinTree880_t2_b2_n1056 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 206 klMinTree880_t2_b2_n1056 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n1041 chk_klMinTree880_t2_b2_n1048 chk_klMinTree880_t2_b2_n1055

private theorem chk_klMinTree880_t2_b2_n1057 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 44 klMinTree880_t2_b2_n1057 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n1018 chk_klMinTree880_t2_b2_n1037 chk_klMinTree880_t2_b2_n1056

private theorem chk_klMinTree880_t2_b2_c1058 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 71 klMinTree880_t2_b2_c1058 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1059 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 800 klMinTree880_t2_b2_c1059 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1060 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1529 klMinTree880_t2_b2_c1060 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1061 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 71 klMinTree880_t2_b2_n1061 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1058 chk_klMinTree880_t2_b2_c1059 chk_klMinTree880_t2_b2_c1060

private theorem chk_klMinTree880_t2_b2_c1062 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 314 klMinTree880_t2_b2_c1062 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1063 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1043 klMinTree880_t2_b2_c1063 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1064 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1772 klMinTree880_t2_b2_c1064 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1065 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 314 klMinTree880_t2_b2_n1065 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1062 chk_klMinTree880_t2_b2_c1063 chk_klMinTree880_t2_b2_c1064

private theorem chk_klMinTree880_t2_b2_c1066 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 557 klMinTree880_t2_b2_c1066 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1067 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2744 klMinTree880_t2_b2_c1067 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1068 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4931 klMinTree880_t2_b2_c1068 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1069 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 557 klMinTree880_t2_b2_n1069 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1066 chk_klMinTree880_t2_b2_c1067 chk_klMinTree880_t2_b2_c1068

private theorem chk_klMinTree880_t2_b2_c1070 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1286 klMinTree880_t2_b2_c1070 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1071 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3473 klMinTree880_t2_b2_c1071 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1072 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5660 klMinTree880_t2_b2_c1072 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1073 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1286 klMinTree880_t2_b2_n1073 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1070 chk_klMinTree880_t2_b2_c1071 chk_klMinTree880_t2_b2_c1072

private theorem chk_klMinTree880_t2_b2_c1074 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2015 klMinTree880_t2_b2_c1074 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1075 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 557 klMinTree880_t2_b2_n1075 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n1069 chk_klMinTree880_t2_b2_n1073 chk_klMinTree880_t2_b2_c1074

private theorem chk_klMinTree880_t2_b2_n1076 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 71 klMinTree880_t2_b2_n1076 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n1061 chk_klMinTree880_t2_b2_n1065 chk_klMinTree880_t2_b2_n1075

private theorem chk_klMinTree880_t2_b2_c1077 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 152 klMinTree880_t2_b2_c1077 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1078 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 881 klMinTree880_t2_b2_c1078 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1079 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1610 klMinTree880_t2_b2_c1079 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1080 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 152 klMinTree880_t2_b2_n1080 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1077 chk_klMinTree880_t2_b2_c1078 chk_klMinTree880_t2_b2_c1079

private theorem chk_klMinTree880_t2_b2_c1081 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 395 klMinTree880_t2_b2_c1081 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1082 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1124 klMinTree880_t2_b2_c1082 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1083 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1853 klMinTree880_t2_b2_c1083 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1084 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 395 klMinTree880_t2_b2_n1084 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1081 chk_klMinTree880_t2_b2_c1082 chk_klMinTree880_t2_b2_c1083

private theorem chk_klMinTree880_t2_b2_c1085 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 638 klMinTree880_t2_b2_c1085 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1086 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1367 klMinTree880_t2_b2_c1086 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1087 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2096 klMinTree880_t2_b2_c1087 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1088 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 638 klMinTree880_t2_b2_n1088 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1085 chk_klMinTree880_t2_b2_c1086 chk_klMinTree880_t2_b2_c1087

private theorem chk_klMinTree880_t2_b2_n1089 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 152 klMinTree880_t2_b2_n1089 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n1080 chk_klMinTree880_t2_b2_n1084 chk_klMinTree880_t2_b2_n1088

private theorem chk_klMinTree880_t2_b2_c1090 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 233 klMinTree880_t2_b2_c1090 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1091 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2420 klMinTree880_t2_b2_c1091 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1092 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4607 klMinTree880_t2_b2_c1092 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1093 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 233 klMinTree880_t2_b2_n1093 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1090 chk_klMinTree880_t2_b2_c1091 chk_klMinTree880_t2_b2_c1092

private theorem chk_klMinTree880_t2_b2_c1094 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 962 klMinTree880_t2_b2_c1094 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1095 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1691 klMinTree880_t2_b2_c1095 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1096 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 233 klMinTree880_t2_b2_n1096 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n1093 chk_klMinTree880_t2_b2_c1094 chk_klMinTree880_t2_b2_c1095

private theorem chk_klMinTree880_t2_b2_c1097 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 476 klMinTree880_t2_b2_c1097 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1098 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1205 klMinTree880_t2_b2_c1098 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1099 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1934 klMinTree880_t2_b2_c1099 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1100 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4121 klMinTree880_t2_b2_c1100 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1101 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 6308 klMinTree880_t2_b2_c1101 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1102 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1934 klMinTree880_t2_b2_n1102 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1099 chk_klMinTree880_t2_b2_c1100 chk_klMinTree880_t2_b2_c1101

private theorem chk_klMinTree880_t2_b2_n1103 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 476 klMinTree880_t2_b2_n1103 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1097 chk_klMinTree880_t2_b2_c1098 chk_klMinTree880_t2_b2_n1102

private theorem chk_klMinTree880_t2_b2_c1104 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 719 klMinTree880_t2_b2_c1104 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1105 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1448 klMinTree880_t2_b2_c1105 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1106 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2177 klMinTree880_t2_b2_c1106 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1107 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 719 klMinTree880_t2_b2_n1107 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1104 chk_klMinTree880_t2_b2_c1105 chk_klMinTree880_t2_b2_c1106

private theorem chk_klMinTree880_t2_b2_n1108 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 233 klMinTree880_t2_b2_n1108 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n1096 chk_klMinTree880_t2_b2_n1103 chk_klMinTree880_t2_b2_n1107

private theorem chk_klMinTree880_t2_b2_n1109 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 71 klMinTree880_t2_b2_n1109 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n1076 chk_klMinTree880_t2_b2_n1089 chk_klMinTree880_t2_b2_n1108

private theorem chk_klMinTree880_t2_p221 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 17 klMinTree880_t2_p221 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n1002 chk_klMinTree880_t2_b2_n1057 chk_klMinTree880_t2_b2_n1109

private theorem chk_klMinTree880_t2_b2_c1110 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 26 klMinTree880_t2_b2_c1110 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1111 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 755 klMinTree880_t2_b2_c1111 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1112 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1484 klMinTree880_t2_b2_c1112 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1113 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 26 klMinTree880_t2_b2_n1113 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1110 chk_klMinTree880_t2_b2_c1111 chk_klMinTree880_t2_b2_c1112

private theorem chk_klMinTree880_t2_b2_c1114 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 269 klMinTree880_t2_b2_c1114 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1115 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2456 klMinTree880_t2_b2_c1115 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1116 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4643 klMinTree880_t2_b2_c1116 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1117 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 269 klMinTree880_t2_b2_n1117 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1114 chk_klMinTree880_t2_b2_c1115 chk_klMinTree880_t2_b2_c1116

private theorem chk_klMinTree880_t2_b2_c1118 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 998 klMinTree880_t2_b2_c1118 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1119 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3185 klMinTree880_t2_b2_c1119 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1120 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5372 klMinTree880_t2_b2_c1120 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1121 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 998 klMinTree880_t2_b2_n1121 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1118 chk_klMinTree880_t2_b2_c1119 chk_klMinTree880_t2_b2_c1120

private theorem chk_klMinTree880_t2_b2_c1122 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1727 klMinTree880_t2_b2_c1122 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1123 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 269 klMinTree880_t2_b2_n1123 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n1117 chk_klMinTree880_t2_b2_n1121 chk_klMinTree880_t2_b2_c1122

private theorem chk_klMinTree880_t2_b2_c1124 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 512 klMinTree880_t2_b2_c1124 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1125 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1241 klMinTree880_t2_b2_c1125 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1126 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3428 klMinTree880_t2_b2_c1126 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1127 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5615 klMinTree880_t2_b2_c1127 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1128 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1241 klMinTree880_t2_b2_n1128 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1125 chk_klMinTree880_t2_b2_c1126 chk_klMinTree880_t2_b2_c1127

private theorem chk_klMinTree880_t2_b2_c1129 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1970 klMinTree880_t2_b2_c1129 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1130 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4157 klMinTree880_t2_b2_c1130 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1131 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 6344 klMinTree880_t2_b2_c1131 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1132 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1970 klMinTree880_t2_b2_n1132 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1129 chk_klMinTree880_t2_b2_c1130 chk_klMinTree880_t2_b2_c1131

private theorem chk_klMinTree880_t2_b2_n1133 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 512 klMinTree880_t2_b2_n1133 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1124 chk_klMinTree880_t2_b2_n1128 chk_klMinTree880_t2_b2_n1132

private theorem chk_klMinTree880_t2_b2_n1134 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 26 klMinTree880_t2_b2_n1134 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n1113 chk_klMinTree880_t2_b2_n1123 chk_klMinTree880_t2_b2_n1133

private theorem chk_klMinTree880_t2_b2_c1135 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 107 klMinTree880_t2_b2_c1135 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1136 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 836 klMinTree880_t2_b2_c1136 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1137 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1565 klMinTree880_t2_b2_c1137 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1138 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 107 klMinTree880_t2_b2_n1138 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1135 chk_klMinTree880_t2_b2_c1136 chk_klMinTree880_t2_b2_c1137

private theorem chk_klMinTree880_t2_b2_c1139 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 350 klMinTree880_t2_b2_c1139 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1140 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1079 klMinTree880_t2_b2_c1140 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1141 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1808 klMinTree880_t2_b2_c1141 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1142 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3995 klMinTree880_t2_b2_c1142 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1143 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 6182 klMinTree880_t2_b2_c1143 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1144 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1808 klMinTree880_t2_b2_n1144 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1141 chk_klMinTree880_t2_b2_c1142 chk_klMinTree880_t2_b2_c1143

private theorem chk_klMinTree880_t2_b2_n1145 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 350 klMinTree880_t2_b2_n1145 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1139 chk_klMinTree880_t2_b2_c1140 chk_klMinTree880_t2_b2_n1144

private theorem chk_klMinTree880_t2_b2_c1146 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 593 klMinTree880_t2_b2_c1146 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1147 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1322 klMinTree880_t2_b2_c1147 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1148 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2051 klMinTree880_t2_b2_c1148 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1149 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 593 klMinTree880_t2_b2_n1149 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1146 chk_klMinTree880_t2_b2_c1147 chk_klMinTree880_t2_b2_c1148

private theorem chk_klMinTree880_t2_b2_n1150 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 107 klMinTree880_t2_b2_n1150 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n1138 chk_klMinTree880_t2_b2_n1145 chk_klMinTree880_t2_b2_n1149

private theorem chk_klMinTree880_t2_b2_c1151 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 188 klMinTree880_t2_b2_c1151 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1152 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 917 klMinTree880_t2_b2_c1152 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1153 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1646 klMinTree880_t2_b2_c1153 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1154 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 188 klMinTree880_t2_b2_n1154 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1151 chk_klMinTree880_t2_b2_c1152 chk_klMinTree880_t2_b2_c1153

private theorem chk_klMinTree880_t2_b2_c1155 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 431 klMinTree880_t2_b2_c1155 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1156 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2618 klMinTree880_t2_b2_c1156 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1157 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4805 klMinTree880_t2_b2_c1157 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1158 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 431 klMinTree880_t2_b2_n1158 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1155 chk_klMinTree880_t2_b2_c1156 chk_klMinTree880_t2_b2_c1157

private theorem chk_klMinTree880_t2_b2_c1159 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1160 klMinTree880_t2_b2_c1159 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1160 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3347 klMinTree880_t2_b2_c1160 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1161 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5534 klMinTree880_t2_b2_c1161 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1162 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1160 klMinTree880_t2_b2_n1162 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1159 chk_klMinTree880_t2_b2_c1160 chk_klMinTree880_t2_b2_c1161

private theorem chk_klMinTree880_t2_b2_c1163 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1889 klMinTree880_t2_b2_c1163 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1164 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4076 klMinTree880_t2_b2_c1164 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1165 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 6263 klMinTree880_t2_b2_c1165 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1166 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1889 klMinTree880_t2_b2_n1166 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1163 chk_klMinTree880_t2_b2_c1164 chk_klMinTree880_t2_b2_c1165

private theorem chk_klMinTree880_t2_b2_n1167 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 431 klMinTree880_t2_b2_n1167 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n1158 chk_klMinTree880_t2_b2_n1162 chk_klMinTree880_t2_b2_n1166

private theorem chk_klMinTree880_t2_b2_c1168 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 674 klMinTree880_t2_b2_c1168 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1169 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1403 klMinTree880_t2_b2_c1169 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1170 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2132 klMinTree880_t2_b2_c1170 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1171 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 674 klMinTree880_t2_b2_n1171 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1168 chk_klMinTree880_t2_b2_c1169 chk_klMinTree880_t2_b2_c1170

private theorem chk_klMinTree880_t2_b2_n1172 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 188 klMinTree880_t2_b2_n1172 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n1154 chk_klMinTree880_t2_b2_n1167 chk_klMinTree880_t2_b2_n1171

private theorem chk_klMinTree880_t2_b2_n1173 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 26 klMinTree880_t2_b2_n1173 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n1134 chk_klMinTree880_t2_b2_n1150 chk_klMinTree880_t2_b2_n1172

private theorem chk_klMinTree880_t2_b2_c1174 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 53 klMinTree880_t2_b2_c1174 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1175 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 782 klMinTree880_t2_b2_c1175 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1176 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2969 klMinTree880_t2_b2_c1176 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1177 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5156 klMinTree880_t2_b2_c1177 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1178 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 782 klMinTree880_t2_b2_n1178 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1175 chk_klMinTree880_t2_b2_c1176 chk_klMinTree880_t2_b2_c1177

private theorem chk_klMinTree880_t2_b2_c1179 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1511 klMinTree880_t2_b2_c1179 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1180 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 53 klMinTree880_t2_b2_n1180 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1174 chk_klMinTree880_t2_b2_n1178 chk_klMinTree880_t2_b2_c1179

private theorem chk_klMinTree880_t2_b2_c1181 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 296 klMinTree880_t2_b2_c1181 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1182 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1025 klMinTree880_t2_b2_c1182 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1183 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1754 klMinTree880_t2_b2_c1183 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1184 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 296 klMinTree880_t2_b2_n1184 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1181 chk_klMinTree880_t2_b2_c1182 chk_klMinTree880_t2_b2_c1183

private theorem chk_klMinTree880_t2_b2_c1185 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 539 klMinTree880_t2_b2_c1185 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1186 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1268 klMinTree880_t2_b2_c1186 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1187 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1997 klMinTree880_t2_b2_c1187 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1188 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4184 klMinTree880_t2_b2_c1188 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1189 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 6371 klMinTree880_t2_b2_c1189 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1190 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1997 klMinTree880_t2_b2_n1190 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1187 chk_klMinTree880_t2_b2_c1188 chk_klMinTree880_t2_b2_c1189

private theorem chk_klMinTree880_t2_b2_n1191 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 539 klMinTree880_t2_b2_n1191 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1185 chk_klMinTree880_t2_b2_c1186 chk_klMinTree880_t2_b2_n1190

private theorem chk_klMinTree880_t2_b2_n1192 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 53 klMinTree880_t2_b2_n1192 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n1180 chk_klMinTree880_t2_b2_n1184 chk_klMinTree880_t2_b2_n1191

private theorem chk_klMinTree880_t2_b2_c1193 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 134 klMinTree880_t2_b2_c1193 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1194 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 863 klMinTree880_t2_b2_c1194 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1195 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1592 klMinTree880_t2_b2_c1195 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1196 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3779 klMinTree880_t2_b2_c1196 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1197 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5966 klMinTree880_t2_b2_c1197 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1198 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1592 klMinTree880_t2_b2_n1198 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1195 chk_klMinTree880_t2_b2_c1196 chk_klMinTree880_t2_b2_c1197

private theorem chk_klMinTree880_t2_b2_n1199 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 134 klMinTree880_t2_b2_n1199 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1193 chk_klMinTree880_t2_b2_c1194 chk_klMinTree880_t2_b2_n1198

private theorem chk_klMinTree880_t2_b2_c1200 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 377 klMinTree880_t2_b2_c1200 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1201 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1106 klMinTree880_t2_b2_c1201 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1202 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1835 klMinTree880_t2_b2_c1202 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1203 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 377 klMinTree880_t2_b2_n1203 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1200 chk_klMinTree880_t2_b2_c1201 chk_klMinTree880_t2_b2_c1202

private theorem chk_klMinTree880_t2_b2_c1204 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 620 klMinTree880_t2_b2_c1204 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1205 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1349 klMinTree880_t2_b2_c1205 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1206 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2078 klMinTree880_t2_b2_c1206 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1207 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4265 klMinTree880_t2_b2_c1207 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1208 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 6452 klMinTree880_t2_b2_c1208 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1209 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2078 klMinTree880_t2_b2_n1209 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1206 chk_klMinTree880_t2_b2_c1207 chk_klMinTree880_t2_b2_c1208

private theorem chk_klMinTree880_t2_b2_n1210 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 620 klMinTree880_t2_b2_n1210 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1204 chk_klMinTree880_t2_b2_c1205 chk_klMinTree880_t2_b2_n1209

private theorem chk_klMinTree880_t2_b2_n1211 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 134 klMinTree880_t2_b2_n1211 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n1199 chk_klMinTree880_t2_b2_n1203 chk_klMinTree880_t2_b2_n1210

private theorem chk_klMinTree880_t2_b2_c1212 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 215 klMinTree880_t2_b2_c1212 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1213 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 944 klMinTree880_t2_b2_c1213 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1214 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1673 klMinTree880_t2_b2_c1214 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1215 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 215 klMinTree880_t2_b2_n1215 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1212 chk_klMinTree880_t2_b2_c1213 chk_klMinTree880_t2_b2_c1214

private theorem chk_klMinTree880_t2_b2_c1216 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 458 klMinTree880_t2_b2_c1216 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1217 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1187 klMinTree880_t2_b2_c1217 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1218 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1916 klMinTree880_t2_b2_c1218 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1219 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 458 klMinTree880_t2_b2_n1219 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1216 chk_klMinTree880_t2_b2_c1217 chk_klMinTree880_t2_b2_c1218

private theorem chk_klMinTree880_t2_b2_c1220 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 701 klMinTree880_t2_b2_c1220 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1221 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1430 klMinTree880_t2_b2_c1221 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1222 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2159 klMinTree880_t2_b2_c1222 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1223 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 701 klMinTree880_t2_b2_n1223 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1220 chk_klMinTree880_t2_b2_c1221 chk_klMinTree880_t2_b2_c1222

private theorem chk_klMinTree880_t2_b2_n1224 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 215 klMinTree880_t2_b2_n1224 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n1215 chk_klMinTree880_t2_b2_n1219 chk_klMinTree880_t2_b2_n1223

private theorem chk_klMinTree880_t2_b2_n1225 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 53 klMinTree880_t2_b2_n1225 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n1192 chk_klMinTree880_t2_b2_n1211 chk_klMinTree880_t2_b2_n1224

private theorem chk_klMinTree880_t2_b2_c1226 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 80 klMinTree880_t2_b2_c1226 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1227 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 809 klMinTree880_t2_b2_c1227 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1228 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1538 klMinTree880_t2_b2_c1228 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1229 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 80 klMinTree880_t2_b2_n1229 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1226 chk_klMinTree880_t2_b2_c1227 chk_klMinTree880_t2_b2_c1228

private theorem chk_klMinTree880_t2_b2_c1230 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 323 klMinTree880_t2_b2_c1230 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1231 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1052 klMinTree880_t2_b2_c1231 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1232 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1781 klMinTree880_t2_b2_c1232 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1233 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 323 klMinTree880_t2_b2_n1233 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1230 chk_klMinTree880_t2_b2_c1231 chk_klMinTree880_t2_b2_c1232

private theorem chk_klMinTree880_t2_b2_c1234 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 566 klMinTree880_t2_b2_c1234 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1235 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1295 klMinTree880_t2_b2_c1235 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1236 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3482 klMinTree880_t2_b2_c1236 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1237 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5669 klMinTree880_t2_b2_c1237 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1238 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1295 klMinTree880_t2_b2_n1238 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1235 chk_klMinTree880_t2_b2_c1236 chk_klMinTree880_t2_b2_c1237

private theorem chk_klMinTree880_t2_b2_c1239 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2024 klMinTree880_t2_b2_c1239 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1240 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 566 klMinTree880_t2_b2_n1240 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1234 chk_klMinTree880_t2_b2_n1238 chk_klMinTree880_t2_b2_c1239

private theorem chk_klMinTree880_t2_b2_n1241 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 80 klMinTree880_t2_b2_n1241 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n1229 chk_klMinTree880_t2_b2_n1233 chk_klMinTree880_t2_b2_n1240

private theorem chk_klMinTree880_t2_b2_c1242 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 161 klMinTree880_t2_b2_c1242 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1243 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 890 klMinTree880_t2_b2_c1243 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1244 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1619 klMinTree880_t2_b2_c1244 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1245 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 161 klMinTree880_t2_b2_n1245 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1242 chk_klMinTree880_t2_b2_c1243 chk_klMinTree880_t2_b2_c1244

private theorem chk_klMinTree880_t2_b2_c1246 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 404 klMinTree880_t2_b2_c1246 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1247 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2591 klMinTree880_t2_b2_c1247 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1248 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4778 klMinTree880_t2_b2_c1248 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1249 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 404 klMinTree880_t2_b2_n1249 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1246 chk_klMinTree880_t2_b2_c1247 chk_klMinTree880_t2_b2_c1248

private theorem chk_klMinTree880_t2_b2_c1250 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1133 klMinTree880_t2_b2_c1250 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1251 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1862 klMinTree880_t2_b2_c1251 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1252 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4049 klMinTree880_t2_b2_c1252 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1253 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 6236 klMinTree880_t2_b2_c1253 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1254 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1862 klMinTree880_t2_b2_n1254 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1251 chk_klMinTree880_t2_b2_c1252 chk_klMinTree880_t2_b2_c1253

private theorem chk_klMinTree880_t2_b2_n1255 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 404 klMinTree880_t2_b2_n1255 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n1249 chk_klMinTree880_t2_b2_c1250 chk_klMinTree880_t2_b2_n1254

private theorem chk_klMinTree880_t2_b2_c1256 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 647 klMinTree880_t2_b2_c1256 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1257 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2834 klMinTree880_t2_b2_c1257 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1258 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5021 klMinTree880_t2_b2_c1258 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1259 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 647 klMinTree880_t2_b2_n1259 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1256 chk_klMinTree880_t2_b2_c1257 chk_klMinTree880_t2_b2_c1258

private theorem chk_klMinTree880_t2_b2_c1260 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1376 klMinTree880_t2_b2_c1260 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1261 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3563 klMinTree880_t2_b2_c1261 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1262 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5750 klMinTree880_t2_b2_c1262 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1263 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1376 klMinTree880_t2_b2_n1263 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1260 chk_klMinTree880_t2_b2_c1261 chk_klMinTree880_t2_b2_c1262

private theorem chk_klMinTree880_t2_b2_c1264 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2105 klMinTree880_t2_b2_c1264 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1265 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 647 klMinTree880_t2_b2_n1265 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n1259 chk_klMinTree880_t2_b2_n1263 chk_klMinTree880_t2_b2_c1264

private theorem chk_klMinTree880_t2_b2_n1266 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 161 klMinTree880_t2_b2_n1266 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n1245 chk_klMinTree880_t2_b2_n1255 chk_klMinTree880_t2_b2_n1265

private theorem chk_klMinTree880_t2_b2_c1267 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 242 klMinTree880_t2_b2_c1267 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1268 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2429 klMinTree880_t2_b2_c1268 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1269 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4616 klMinTree880_t2_b2_c1269 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1270 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 242 klMinTree880_t2_b2_n1270 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1267 chk_klMinTree880_t2_b2_c1268 chk_klMinTree880_t2_b2_c1269

private theorem chk_klMinTree880_t2_b2_c1271 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 971 klMinTree880_t2_b2_c1271 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1272 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1700 klMinTree880_t2_b2_c1272 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1273 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3887 klMinTree880_t2_b2_c1273 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1274 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 6074 klMinTree880_t2_b2_c1274 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1275 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1700 klMinTree880_t2_b2_n1275 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1272 chk_klMinTree880_t2_b2_c1273 chk_klMinTree880_t2_b2_c1274

private theorem chk_klMinTree880_t2_b2_n1276 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 242 klMinTree880_t2_b2_n1276 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n1270 chk_klMinTree880_t2_b2_c1271 chk_klMinTree880_t2_b2_n1275

private theorem chk_klMinTree880_t2_b2_c1277 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 485 klMinTree880_t2_b2_c1277 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1278 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1214 klMinTree880_t2_b2_c1278 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1279 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1943 klMinTree880_t2_b2_c1279 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1280 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 485 klMinTree880_t2_b2_n1280 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1277 chk_klMinTree880_t2_b2_c1278 chk_klMinTree880_t2_b2_c1279

private theorem chk_klMinTree880_t2_b2_c1281 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 728 klMinTree880_t2_b2_c1281 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1282 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1457 klMinTree880_t2_b2_c1282 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1283 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3644 klMinTree880_t2_b2_c1283 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1284 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5831 klMinTree880_t2_b2_c1284 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1285 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1457 klMinTree880_t2_b2_n1285 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1282 chk_klMinTree880_t2_b2_c1283 chk_klMinTree880_t2_b2_c1284

private theorem chk_klMinTree880_t2_b2_c1286 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2186 klMinTree880_t2_b2_c1286 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1287 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4373 klMinTree880_t2_b2_c1287 = true := rfl

private theorem chk_klMinTree880_t2_b2_c1288 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 6560 klMinTree880_t2_b2_c1288 = true := rfl

private theorem chk_klMinTree880_t2_b2_n1289 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2186 klMinTree880_t2_b2_n1289 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1286 chk_klMinTree880_t2_b2_c1287 chk_klMinTree880_t2_b2_c1288

private theorem chk_klMinTree880_t2_b2_n1290 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 728 klMinTree880_t2_b2_n1290 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c1281 chk_klMinTree880_t2_b2_n1285 chk_klMinTree880_t2_b2_n1289

private theorem chk_klMinTree880_t2_b2_n1291 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 242 klMinTree880_t2_b2_n1291 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n1276 chk_klMinTree880_t2_b2_n1280 chk_klMinTree880_t2_b2_n1290

private theorem chk_klMinTree880_t2_b2_n1292 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 80 klMinTree880_t2_b2_n1292 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n1241 chk_klMinTree880_t2_b2_n1266 chk_klMinTree880_t2_b2_n1291

private theorem chk_klMinTree880_t2_p222 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 26 klMinTree880_t2_p222 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n1173 chk_klMinTree880_t2_b2_n1225 chk_klMinTree880_t2_b2_n1292

/-- Verified `klMinCheckSub2` certificate shard `TwoM` (`72,938` leaves). -/
theorem klMinTree880_checkTwoM :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 17 klMinTree880_t2_p221 = true ∧
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 26 klMinTree880_t2_p222 = true :=
  ⟨chk_klMinTree880_t2_p221, chk_klMinTree880_t2_p222⟩

end
