module

public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeZero
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeTwo

/-!
# Krasikov–Lagarias `γ = 22/25 = 0.880` Check Shard `TwoE`

Kernel-verified `klMinCheckSub2` leaf-inequality shard covering `2` depth-3 subtrees
(`p100`, `p101`; `60,048` leaves) of `klMinTree880_t2`.
-/

@[expose] public section

private theorem chk_klMinTree880_t2_b1_c0 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1 klMinTree880_t2_b1_c0 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 730 klMinTree880_t2_b1_c1 = true := rfl

private theorem chk_klMinTree880_t2_b1_c2 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1459 klMinTree880_t2_b1_c2 = true := rfl

private theorem chk_klMinTree880_t2_b1_n3 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 1 klMinTree880_t2_b1_n3 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c0 chk_klMinTree880_t2_b1_c1 chk_klMinTree880_t2_b1_c2

private theorem chk_klMinTree880_t2_b1_c4 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 244 klMinTree880_t2_b1_c4 = true := rfl

private theorem chk_klMinTree880_t2_b1_c5 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 973 klMinTree880_t2_b1_c5 = true := rfl

private theorem chk_klMinTree880_t2_b1_c6 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1702 klMinTree880_t2_b1_c6 = true := rfl

private theorem chk_klMinTree880_t2_b1_n7 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 244 klMinTree880_t2_b1_n7 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c4 chk_klMinTree880_t2_b1_c5 chk_klMinTree880_t2_b1_c6

private theorem chk_klMinTree880_t2_b1_c8 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 487 klMinTree880_t2_b1_c8 = true := rfl

private theorem chk_klMinTree880_t2_b1_c9 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1216 klMinTree880_t2_b1_c9 = true := rfl

private theorem chk_klMinTree880_t2_b1_c10 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1945 klMinTree880_t2_b1_c10 = true := rfl

private theorem chk_klMinTree880_t2_b1_n11 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 487 klMinTree880_t2_b1_n11 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c8 chk_klMinTree880_t2_b1_c9 chk_klMinTree880_t2_b1_c10

private theorem chk_klMinTree880_t2_b1_n12 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 1 klMinTree880_t2_b1_n12 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n3 chk_klMinTree880_t2_b1_n7 chk_klMinTree880_t2_b1_n11

private theorem chk_klMinTree880_t2_b1_c13 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 82 klMinTree880_t2_b1_c13 = true := rfl

private theorem chk_klMinTree880_t2_b1_c14 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 811 klMinTree880_t2_b1_c14 = true := rfl

private theorem chk_klMinTree880_t2_b1_c15 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1540 klMinTree880_t2_b1_c15 = true := rfl

private theorem chk_klMinTree880_t2_b1_n16 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 82 klMinTree880_t2_b1_n16 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c13 chk_klMinTree880_t2_b1_c14 chk_klMinTree880_t2_b1_c15

private theorem chk_klMinTree880_t2_b1_c17 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 325 klMinTree880_t2_b1_c17 = true := rfl

private theorem chk_klMinTree880_t2_b1_c18 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1054 klMinTree880_t2_b1_c18 = true := rfl

private theorem chk_klMinTree880_t2_b1_c19 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1783 klMinTree880_t2_b1_c19 = true := rfl

private theorem chk_klMinTree880_t2_b1_n20 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 325 klMinTree880_t2_b1_n20 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c17 chk_klMinTree880_t2_b1_c18 chk_klMinTree880_t2_b1_c19

private theorem chk_klMinTree880_t2_b1_c21 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 568 klMinTree880_t2_b1_c21 = true := rfl

private theorem chk_klMinTree880_t2_b1_c22 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1297 klMinTree880_t2_b1_c22 = true := rfl

private theorem chk_klMinTree880_t2_b1_c23 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2026 klMinTree880_t2_b1_c23 = true := rfl

private theorem chk_klMinTree880_t2_b1_c24 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4213 klMinTree880_t2_b1_c24 = true := rfl

private theorem chk_klMinTree880_t2_b1_c25 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 6400 klMinTree880_t2_b1_c25 = true := rfl

private theorem chk_klMinTree880_t2_b1_n26 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2026 klMinTree880_t2_b1_n26 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c23 chk_klMinTree880_t2_b1_c24 chk_klMinTree880_t2_b1_c25

private theorem chk_klMinTree880_t2_b1_n27 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 568 klMinTree880_t2_b1_n27 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c21 chk_klMinTree880_t2_b1_c22 chk_klMinTree880_t2_b1_n26

private theorem chk_klMinTree880_t2_b1_n28 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 82 klMinTree880_t2_b1_n28 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n16 chk_klMinTree880_t2_b1_n20 chk_klMinTree880_t2_b1_n27

private theorem chk_klMinTree880_t2_b1_c29 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 163 klMinTree880_t2_b1_c29 = true := rfl

private theorem chk_klMinTree880_t2_b1_c30 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 892 klMinTree880_t2_b1_c30 = true := rfl

private theorem chk_klMinTree880_t2_b1_c31 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1621 klMinTree880_t2_b1_c31 = true := rfl

private theorem chk_klMinTree880_t2_b1_n32 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 163 klMinTree880_t2_b1_n32 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c29 chk_klMinTree880_t2_b1_c30 chk_klMinTree880_t2_b1_c31

private theorem chk_klMinTree880_t2_b1_c33 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 406 klMinTree880_t2_b1_c33 = true := rfl

private theorem chk_klMinTree880_t2_b1_c34 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1135 klMinTree880_t2_b1_c34 = true := rfl

private theorem chk_klMinTree880_t2_b1_c35 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1864 klMinTree880_t2_b1_c35 = true := rfl

private theorem chk_klMinTree880_t2_b1_n36 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 406 klMinTree880_t2_b1_n36 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c33 chk_klMinTree880_t2_b1_c34 chk_klMinTree880_t2_b1_c35

private theorem chk_klMinTree880_t2_b1_c37 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 649 klMinTree880_t2_b1_c37 = true := rfl

private theorem chk_klMinTree880_t2_b1_c38 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1378 klMinTree880_t2_b1_c38 = true := rfl

private theorem chk_klMinTree880_t2_b1_c39 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2107 klMinTree880_t2_b1_c39 = true := rfl

private theorem chk_klMinTree880_t2_b1_n40 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 649 klMinTree880_t2_b1_n40 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c37 chk_klMinTree880_t2_b1_c38 chk_klMinTree880_t2_b1_c39

private theorem chk_klMinTree880_t2_b1_n41 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 163 klMinTree880_t2_b1_n41 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n32 chk_klMinTree880_t2_b1_n36 chk_klMinTree880_t2_b1_n40

private theorem chk_klMinTree880_t2_b1_n42 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 1 klMinTree880_t2_b1_n42 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n12 chk_klMinTree880_t2_b1_n28 chk_klMinTree880_t2_b1_n41

private theorem chk_klMinTree880_t2_b1_c43 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 28 klMinTree880_t2_b1_c43 = true := rfl

private theorem chk_klMinTree880_t2_b1_c44 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 757 klMinTree880_t2_b1_c44 = true := rfl

private theorem chk_klMinTree880_t2_b1_c45 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1486 klMinTree880_t2_b1_c45 = true := rfl

private theorem chk_klMinTree880_t2_b1_n46 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 28 klMinTree880_t2_b1_n46 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c43 chk_klMinTree880_t2_b1_c44 chk_klMinTree880_t2_b1_c45

private theorem chk_klMinTree880_t2_b1_c47 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 271 klMinTree880_t2_b1_c47 = true := rfl

private theorem chk_klMinTree880_t2_b1_c48 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1000 klMinTree880_t2_b1_c48 = true := rfl

private theorem chk_klMinTree880_t2_b1_c49 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1729 klMinTree880_t2_b1_c49 = true := rfl

private theorem chk_klMinTree880_t2_b1_n50 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 271 klMinTree880_t2_b1_n50 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c47 chk_klMinTree880_t2_b1_c48 chk_klMinTree880_t2_b1_c49

private theorem chk_klMinTree880_t2_b1_c51 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 514 klMinTree880_t2_b1_c51 = true := rfl

private theorem chk_klMinTree880_t2_b1_c52 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1243 klMinTree880_t2_b1_c52 = true := rfl

private theorem chk_klMinTree880_t2_b1_c53 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1972 klMinTree880_t2_b1_c53 = true := rfl

private theorem chk_klMinTree880_t2_b1_n54 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 514 klMinTree880_t2_b1_n54 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c51 chk_klMinTree880_t2_b1_c52 chk_klMinTree880_t2_b1_c53

private theorem chk_klMinTree880_t2_b1_n55 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 28 klMinTree880_t2_b1_n55 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n46 chk_klMinTree880_t2_b1_n50 chk_klMinTree880_t2_b1_n54

private theorem chk_klMinTree880_t2_b1_c56 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 109 klMinTree880_t2_b1_c56 = true := rfl

private theorem chk_klMinTree880_t2_b1_c57 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 838 klMinTree880_t2_b1_c57 = true := rfl

private theorem chk_klMinTree880_t2_b1_c58 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1567 klMinTree880_t2_b1_c58 = true := rfl

private theorem chk_klMinTree880_t2_b1_n59 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 109 klMinTree880_t2_b1_n59 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c56 chk_klMinTree880_t2_b1_c57 chk_klMinTree880_t2_b1_c58

private theorem chk_klMinTree880_t2_b1_c60 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 352 klMinTree880_t2_b1_c60 = true := rfl

private theorem chk_klMinTree880_t2_b1_c61 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1081 klMinTree880_t2_b1_c61 = true := rfl

private theorem chk_klMinTree880_t2_b1_c62 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1810 klMinTree880_t2_b1_c62 = true := rfl

private theorem chk_klMinTree880_t2_b1_n63 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 352 klMinTree880_t2_b1_n63 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c60 chk_klMinTree880_t2_b1_c61 chk_klMinTree880_t2_b1_c62

private theorem chk_klMinTree880_t2_b1_c64 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 595 klMinTree880_t2_b1_c64 = true := rfl

private theorem chk_klMinTree880_t2_b1_c65 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1324 klMinTree880_t2_b1_c65 = true := rfl

private theorem chk_klMinTree880_t2_b1_c66 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2053 klMinTree880_t2_b1_c66 = true := rfl

private theorem chk_klMinTree880_t2_b1_n67 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 595 klMinTree880_t2_b1_n67 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c64 chk_klMinTree880_t2_b1_c65 chk_klMinTree880_t2_b1_c66

private theorem chk_klMinTree880_t2_b1_n68 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 109 klMinTree880_t2_b1_n68 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n59 chk_klMinTree880_t2_b1_n63 chk_klMinTree880_t2_b1_n67

private theorem chk_klMinTree880_t2_b1_c69 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 190 klMinTree880_t2_b1_c69 = true := rfl

private theorem chk_klMinTree880_t2_b1_c70 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 919 klMinTree880_t2_b1_c70 = true := rfl

private theorem chk_klMinTree880_t2_b1_c71 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1648 klMinTree880_t2_b1_c71 = true := rfl

private theorem chk_klMinTree880_t2_b1_n72 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 190 klMinTree880_t2_b1_n72 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c69 chk_klMinTree880_t2_b1_c70 chk_klMinTree880_t2_b1_c71

private theorem chk_klMinTree880_t2_b1_c73 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 433 klMinTree880_t2_b1_c73 = true := rfl

private theorem chk_klMinTree880_t2_b1_c74 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1162 klMinTree880_t2_b1_c74 = true := rfl

private theorem chk_klMinTree880_t2_b1_c75 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1891 klMinTree880_t2_b1_c75 = true := rfl

private theorem chk_klMinTree880_t2_b1_n76 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 433 klMinTree880_t2_b1_n76 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c73 chk_klMinTree880_t2_b1_c74 chk_klMinTree880_t2_b1_c75

private theorem chk_klMinTree880_t2_b1_c77 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 676 klMinTree880_t2_b1_c77 = true := rfl

private theorem chk_klMinTree880_t2_b1_c78 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1405 klMinTree880_t2_b1_c78 = true := rfl

private theorem chk_klMinTree880_t2_b1_c79 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2134 klMinTree880_t2_b1_c79 = true := rfl

private theorem chk_klMinTree880_t2_b1_n80 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 676 klMinTree880_t2_b1_n80 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c77 chk_klMinTree880_t2_b1_c78 chk_klMinTree880_t2_b1_c79

private theorem chk_klMinTree880_t2_b1_n81 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 190 klMinTree880_t2_b1_n81 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n72 chk_klMinTree880_t2_b1_n76 chk_klMinTree880_t2_b1_n80

private theorem chk_klMinTree880_t2_b1_n82 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 28 klMinTree880_t2_b1_n82 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n55 chk_klMinTree880_t2_b1_n68 chk_klMinTree880_t2_b1_n81

private theorem chk_klMinTree880_t2_b1_c83 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 55 klMinTree880_t2_b1_c83 = true := rfl

private theorem chk_klMinTree880_t2_b1_c84 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 784 klMinTree880_t2_b1_c84 = true := rfl

private theorem chk_klMinTree880_t2_b1_c85 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1513 klMinTree880_t2_b1_c85 = true := rfl

private theorem chk_klMinTree880_t2_b1_n86 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 55 klMinTree880_t2_b1_n86 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c83 chk_klMinTree880_t2_b1_c84 chk_klMinTree880_t2_b1_c85

private theorem chk_klMinTree880_t2_b1_c87 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 298 klMinTree880_t2_b1_c87 = true := rfl

private theorem chk_klMinTree880_t2_b1_c88 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1027 klMinTree880_t2_b1_c88 = true := rfl

private theorem chk_klMinTree880_t2_b1_c89 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1756 klMinTree880_t2_b1_c89 = true := rfl

private theorem chk_klMinTree880_t2_b1_n90 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 298 klMinTree880_t2_b1_n90 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c87 chk_klMinTree880_t2_b1_c88 chk_klMinTree880_t2_b1_c89

private theorem chk_klMinTree880_t2_b1_c91 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 541 klMinTree880_t2_b1_c91 = true := rfl

private theorem chk_klMinTree880_t2_b1_c92 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1270 klMinTree880_t2_b1_c92 = true := rfl

private theorem chk_klMinTree880_t2_b1_c93 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1999 klMinTree880_t2_b1_c93 = true := rfl

private theorem chk_klMinTree880_t2_b1_n94 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 541 klMinTree880_t2_b1_n94 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c91 chk_klMinTree880_t2_b1_c92 chk_klMinTree880_t2_b1_c93

private theorem chk_klMinTree880_t2_b1_n95 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 55 klMinTree880_t2_b1_n95 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n86 chk_klMinTree880_t2_b1_n90 chk_klMinTree880_t2_b1_n94

private theorem chk_klMinTree880_t2_b1_c96 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 136 klMinTree880_t2_b1_c96 = true := rfl

private theorem chk_klMinTree880_t2_b1_c97 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 865 klMinTree880_t2_b1_c97 = true := rfl

private theorem chk_klMinTree880_t2_b1_c98 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1594 klMinTree880_t2_b1_c98 = true := rfl

private theorem chk_klMinTree880_t2_b1_n99 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 136 klMinTree880_t2_b1_n99 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c96 chk_klMinTree880_t2_b1_c97 chk_klMinTree880_t2_b1_c98

private theorem chk_klMinTree880_t2_b1_c100 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 379 klMinTree880_t2_b1_c100 = true := rfl

private theorem chk_klMinTree880_t2_b1_c101 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1108 klMinTree880_t2_b1_c101 = true := rfl

private theorem chk_klMinTree880_t2_b1_c102 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1837 klMinTree880_t2_b1_c102 = true := rfl

private theorem chk_klMinTree880_t2_b1_n103 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 379 klMinTree880_t2_b1_n103 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c100 chk_klMinTree880_t2_b1_c101 chk_klMinTree880_t2_b1_c102

private theorem chk_klMinTree880_t2_b1_c104 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 622 klMinTree880_t2_b1_c104 = true := rfl

private theorem chk_klMinTree880_t2_b1_c105 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1351 klMinTree880_t2_b1_c105 = true := rfl

private theorem chk_klMinTree880_t2_b1_c106 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2080 klMinTree880_t2_b1_c106 = true := rfl

private theorem chk_klMinTree880_t2_b1_n107 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 622 klMinTree880_t2_b1_n107 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c104 chk_klMinTree880_t2_b1_c105 chk_klMinTree880_t2_b1_c106

private theorem chk_klMinTree880_t2_b1_n108 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 136 klMinTree880_t2_b1_n108 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n99 chk_klMinTree880_t2_b1_n103 chk_klMinTree880_t2_b1_n107

private theorem chk_klMinTree880_t2_b1_c109 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 217 klMinTree880_t2_b1_c109 = true := rfl

private theorem chk_klMinTree880_t2_b1_c110 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2404 klMinTree880_t2_b1_c110 = true := rfl

private theorem chk_klMinTree880_t2_b1_c111 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4591 klMinTree880_t2_b1_c111 = true := rfl

private theorem chk_klMinTree880_t2_b1_n112 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 217 klMinTree880_t2_b1_n112 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c109 chk_klMinTree880_t2_b1_c110 chk_klMinTree880_t2_b1_c111

private theorem chk_klMinTree880_t2_b1_c113 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 946 klMinTree880_t2_b1_c113 = true := rfl

private theorem chk_klMinTree880_t2_b1_c114 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1675 klMinTree880_t2_b1_c114 = true := rfl

private theorem chk_klMinTree880_t2_b1_n115 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 217 klMinTree880_t2_b1_n115 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n112 chk_klMinTree880_t2_b1_c113 chk_klMinTree880_t2_b1_c114

private theorem chk_klMinTree880_t2_b1_c116 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 460 klMinTree880_t2_b1_c116 = true := rfl

private theorem chk_klMinTree880_t2_b1_c117 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1189 klMinTree880_t2_b1_c117 = true := rfl

private theorem chk_klMinTree880_t2_b1_c118 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1918 klMinTree880_t2_b1_c118 = true := rfl

private theorem chk_klMinTree880_t2_b1_n119 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 460 klMinTree880_t2_b1_n119 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c116 chk_klMinTree880_t2_b1_c117 chk_klMinTree880_t2_b1_c118

private theorem chk_klMinTree880_t2_b1_c120 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 703 klMinTree880_t2_b1_c120 = true := rfl

private theorem chk_klMinTree880_t2_b1_c121 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1432 klMinTree880_t2_b1_c121 = true := rfl

private theorem chk_klMinTree880_t2_b1_c122 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2161 klMinTree880_t2_b1_c122 = true := rfl

private theorem chk_klMinTree880_t2_b1_n123 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 703 klMinTree880_t2_b1_n123 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c120 chk_klMinTree880_t2_b1_c121 chk_klMinTree880_t2_b1_c122

private theorem chk_klMinTree880_t2_b1_n124 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 217 klMinTree880_t2_b1_n124 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n115 chk_klMinTree880_t2_b1_n119 chk_klMinTree880_t2_b1_n123

private theorem chk_klMinTree880_t2_b1_n125 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 55 klMinTree880_t2_b1_n125 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n95 chk_klMinTree880_t2_b1_n108 chk_klMinTree880_t2_b1_n124

private theorem chk_klMinTree880_t2_p100 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 1 klMinTree880_t2_p100 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n42 chk_klMinTree880_t2_b1_n82 chk_klMinTree880_t2_b1_n125

private theorem chk_klMinTree880_t2_b1_c126 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 10 klMinTree880_t2_b1_c126 = true := rfl

private theorem chk_klMinTree880_t2_b1_c127 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 739 klMinTree880_t2_b1_c127 = true := rfl

private theorem chk_klMinTree880_t2_b1_c128 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1468 klMinTree880_t2_b1_c128 = true := rfl

private theorem chk_klMinTree880_t2_b1_n129 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 10 klMinTree880_t2_b1_n129 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c126 chk_klMinTree880_t2_b1_c127 chk_klMinTree880_t2_b1_c128

private theorem chk_klMinTree880_t2_b1_c130 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 253 klMinTree880_t2_b1_c130 = true := rfl

private theorem chk_klMinTree880_t2_b1_c131 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 982 klMinTree880_t2_b1_c131 = true := rfl

private theorem chk_klMinTree880_t2_b1_c132 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1711 klMinTree880_t2_b1_c132 = true := rfl

private theorem chk_klMinTree880_t2_b1_n133 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 253 klMinTree880_t2_b1_n133 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c130 chk_klMinTree880_t2_b1_c131 chk_klMinTree880_t2_b1_c132

private theorem chk_klMinTree880_t2_b1_c134 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 496 klMinTree880_t2_b1_c134 = true := rfl

private theorem chk_klMinTree880_t2_b1_c135 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1225 klMinTree880_t2_b1_c135 = true := rfl

private theorem chk_klMinTree880_t2_b1_c136 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1954 klMinTree880_t2_b1_c136 = true := rfl

private theorem chk_klMinTree880_t2_b1_n137 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 496 klMinTree880_t2_b1_n137 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c134 chk_klMinTree880_t2_b1_c135 chk_klMinTree880_t2_b1_c136

private theorem chk_klMinTree880_t2_b1_n138 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 10 klMinTree880_t2_b1_n138 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n129 chk_klMinTree880_t2_b1_n133 chk_klMinTree880_t2_b1_n137

private theorem chk_klMinTree880_t2_b1_c139 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 91 klMinTree880_t2_b1_c139 = true := rfl

private theorem chk_klMinTree880_t2_b1_c140 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 820 klMinTree880_t2_b1_c140 = true := rfl

private theorem chk_klMinTree880_t2_b1_c141 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1549 klMinTree880_t2_b1_c141 = true := rfl

private theorem chk_klMinTree880_t2_b1_n142 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 91 klMinTree880_t2_b1_n142 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c139 chk_klMinTree880_t2_b1_c140 chk_klMinTree880_t2_b1_c141

private theorem chk_klMinTree880_t2_b1_c143 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 334 klMinTree880_t2_b1_c143 = true := rfl

private theorem chk_klMinTree880_t2_b1_c144 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1063 klMinTree880_t2_b1_c144 = true := rfl

private theorem chk_klMinTree880_t2_b1_c145 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1792 klMinTree880_t2_b1_c145 = true := rfl

private theorem chk_klMinTree880_t2_b1_n146 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 334 klMinTree880_t2_b1_n146 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c143 chk_klMinTree880_t2_b1_c144 chk_klMinTree880_t2_b1_c145

private theorem chk_klMinTree880_t2_b1_c147 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 577 klMinTree880_t2_b1_c147 = true := rfl

private theorem chk_klMinTree880_t2_b1_c148 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1306 klMinTree880_t2_b1_c148 = true := rfl

private theorem chk_klMinTree880_t2_b1_c149 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2035 klMinTree880_t2_b1_c149 = true := rfl

private theorem chk_klMinTree880_t2_b1_n150 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 577 klMinTree880_t2_b1_n150 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c147 chk_klMinTree880_t2_b1_c148 chk_klMinTree880_t2_b1_c149

private theorem chk_klMinTree880_t2_b1_n151 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 91 klMinTree880_t2_b1_n151 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n142 chk_klMinTree880_t2_b1_n146 chk_klMinTree880_t2_b1_n150

private theorem chk_klMinTree880_t2_b1_c152 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 172 klMinTree880_t2_b1_c152 = true := rfl

private theorem chk_klMinTree880_t2_b1_c153 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 901 klMinTree880_t2_b1_c153 = true := rfl

private theorem chk_klMinTree880_t2_b1_c154 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1630 klMinTree880_t2_b1_c154 = true := rfl

private theorem chk_klMinTree880_t2_b1_n155 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 172 klMinTree880_t2_b1_n155 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c152 chk_klMinTree880_t2_b1_c153 chk_klMinTree880_t2_b1_c154

private theorem chk_klMinTree880_t2_b1_c156 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 415 klMinTree880_t2_b1_c156 = true := rfl

private theorem chk_klMinTree880_t2_b1_c157 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1144 klMinTree880_t2_b1_c157 = true := rfl

private theorem chk_klMinTree880_t2_b1_c158 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1873 klMinTree880_t2_b1_c158 = true := rfl

private theorem chk_klMinTree880_t2_b1_n159 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 415 klMinTree880_t2_b1_n159 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c156 chk_klMinTree880_t2_b1_c157 chk_klMinTree880_t2_b1_c158

private theorem chk_klMinTree880_t2_b1_c160 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 658 klMinTree880_t2_b1_c160 = true := rfl

private theorem chk_klMinTree880_t2_b1_c161 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1387 klMinTree880_t2_b1_c161 = true := rfl

private theorem chk_klMinTree880_t2_b1_c162 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2116 klMinTree880_t2_b1_c162 = true := rfl

private theorem chk_klMinTree880_t2_b1_n163 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 658 klMinTree880_t2_b1_n163 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c160 chk_klMinTree880_t2_b1_c161 chk_klMinTree880_t2_b1_c162

private theorem chk_klMinTree880_t2_b1_n164 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 172 klMinTree880_t2_b1_n164 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n155 chk_klMinTree880_t2_b1_n159 chk_klMinTree880_t2_b1_n163

private theorem chk_klMinTree880_t2_b1_n165 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 10 klMinTree880_t2_b1_n165 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n138 chk_klMinTree880_t2_b1_n151 chk_klMinTree880_t2_b1_n164

private theorem chk_klMinTree880_t2_b1_c166 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 37 klMinTree880_t2_b1_c166 = true := rfl

private theorem chk_klMinTree880_t2_b1_c167 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 766 klMinTree880_t2_b1_c167 = true := rfl

private theorem chk_klMinTree880_t2_b1_c168 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1495 klMinTree880_t2_b1_c168 = true := rfl

private theorem chk_klMinTree880_t2_b1_n169 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 37 klMinTree880_t2_b1_n169 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c166 chk_klMinTree880_t2_b1_c167 chk_klMinTree880_t2_b1_c168

private theorem chk_klMinTree880_t2_b1_c170 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 280 klMinTree880_t2_b1_c170 = true := rfl

private theorem chk_klMinTree880_t2_b1_c171 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1009 klMinTree880_t2_b1_c171 = true := rfl

private theorem chk_klMinTree880_t2_b1_c172 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1738 klMinTree880_t2_b1_c172 = true := rfl

private theorem chk_klMinTree880_t2_b1_n173 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 280 klMinTree880_t2_b1_n173 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c170 chk_klMinTree880_t2_b1_c171 chk_klMinTree880_t2_b1_c172

private theorem chk_klMinTree880_t2_b1_c174 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 523 klMinTree880_t2_b1_c174 = true := rfl

private theorem chk_klMinTree880_t2_b1_c175 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1252 klMinTree880_t2_b1_c175 = true := rfl

private theorem chk_klMinTree880_t2_b1_c176 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1981 klMinTree880_t2_b1_c176 = true := rfl

private theorem chk_klMinTree880_t2_b1_n177 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 523 klMinTree880_t2_b1_n177 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c174 chk_klMinTree880_t2_b1_c175 chk_klMinTree880_t2_b1_c176

private theorem chk_klMinTree880_t2_b1_n178 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 37 klMinTree880_t2_b1_n178 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n169 chk_klMinTree880_t2_b1_n173 chk_klMinTree880_t2_b1_n177

private theorem chk_klMinTree880_t2_b1_c179 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 118 klMinTree880_t2_b1_c179 = true := rfl

private theorem chk_klMinTree880_t2_b1_c180 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 847 klMinTree880_t2_b1_c180 = true := rfl

private theorem chk_klMinTree880_t2_b1_c181 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1576 klMinTree880_t2_b1_c181 = true := rfl

private theorem chk_klMinTree880_t2_b1_n182 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 118 klMinTree880_t2_b1_n182 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c179 chk_klMinTree880_t2_b1_c180 chk_klMinTree880_t2_b1_c181

private theorem chk_klMinTree880_t2_b1_c183 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 361 klMinTree880_t2_b1_c183 = true := rfl

private theorem chk_klMinTree880_t2_b1_c184 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1090 klMinTree880_t2_b1_c184 = true := rfl

private theorem chk_klMinTree880_t2_b1_c185 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1819 klMinTree880_t2_b1_c185 = true := rfl

private theorem chk_klMinTree880_t2_b1_n186 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 361 klMinTree880_t2_b1_n186 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c183 chk_klMinTree880_t2_b1_c184 chk_klMinTree880_t2_b1_c185

private theorem chk_klMinTree880_t2_b1_c187 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 604 klMinTree880_t2_b1_c187 = true := rfl

private theorem chk_klMinTree880_t2_b1_c188 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1333 klMinTree880_t2_b1_c188 = true := rfl

private theorem chk_klMinTree880_t2_b1_c189 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2062 klMinTree880_t2_b1_c189 = true := rfl

private theorem chk_klMinTree880_t2_b1_n190 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 604 klMinTree880_t2_b1_n190 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c187 chk_klMinTree880_t2_b1_c188 chk_klMinTree880_t2_b1_c189

private theorem chk_klMinTree880_t2_b1_n191 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 118 klMinTree880_t2_b1_n191 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n182 chk_klMinTree880_t2_b1_n186 chk_klMinTree880_t2_b1_n190

private theorem chk_klMinTree880_t2_b1_c192 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 199 klMinTree880_t2_b1_c192 = true := rfl

private theorem chk_klMinTree880_t2_b1_c193 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 928 klMinTree880_t2_b1_c193 = true := rfl

private theorem chk_klMinTree880_t2_b1_c194 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1657 klMinTree880_t2_b1_c194 = true := rfl

private theorem chk_klMinTree880_t2_b1_n195 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 199 klMinTree880_t2_b1_n195 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c192 chk_klMinTree880_t2_b1_c193 chk_klMinTree880_t2_b1_c194

private theorem chk_klMinTree880_t2_b1_c196 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 442 klMinTree880_t2_b1_c196 = true := rfl

private theorem chk_klMinTree880_t2_b1_c197 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2629 klMinTree880_t2_b1_c197 = true := rfl

private theorem chk_klMinTree880_t2_b1_c198 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4816 klMinTree880_t2_b1_c198 = true := rfl

private theorem chk_klMinTree880_t2_b1_n199 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 442 klMinTree880_t2_b1_n199 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c196 chk_klMinTree880_t2_b1_c197 chk_klMinTree880_t2_b1_c198

private theorem chk_klMinTree880_t2_b1_c200 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1171 klMinTree880_t2_b1_c200 = true := rfl

private theorem chk_klMinTree880_t2_b1_c201 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1900 klMinTree880_t2_b1_c201 = true := rfl

private theorem chk_klMinTree880_t2_b1_n202 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 442 klMinTree880_t2_b1_n202 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n199 chk_klMinTree880_t2_b1_c200 chk_klMinTree880_t2_b1_c201

private theorem chk_klMinTree880_t2_b1_c203 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 685 klMinTree880_t2_b1_c203 = true := rfl

private theorem chk_klMinTree880_t2_b1_c204 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1414 klMinTree880_t2_b1_c204 = true := rfl

private theorem chk_klMinTree880_t2_b1_c205 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2143 klMinTree880_t2_b1_c205 = true := rfl

private theorem chk_klMinTree880_t2_b1_n206 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 685 klMinTree880_t2_b1_n206 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c203 chk_klMinTree880_t2_b1_c204 chk_klMinTree880_t2_b1_c205

private theorem chk_klMinTree880_t2_b1_n207 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 199 klMinTree880_t2_b1_n207 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n195 chk_klMinTree880_t2_b1_n202 chk_klMinTree880_t2_b1_n206

private theorem chk_klMinTree880_t2_b1_n208 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 37 klMinTree880_t2_b1_n208 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n178 chk_klMinTree880_t2_b1_n191 chk_klMinTree880_t2_b1_n207

private theorem chk_klMinTree880_t2_b1_c209 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 64 klMinTree880_t2_b1_c209 = true := rfl

private theorem chk_klMinTree880_t2_b1_c210 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 793 klMinTree880_t2_b1_c210 = true := rfl

private theorem chk_klMinTree880_t2_b1_c211 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1522 klMinTree880_t2_b1_c211 = true := rfl

private theorem chk_klMinTree880_t2_b1_n212 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 64 klMinTree880_t2_b1_n212 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c209 chk_klMinTree880_t2_b1_c210 chk_klMinTree880_t2_b1_c211

private theorem chk_klMinTree880_t2_b1_c213 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 307 klMinTree880_t2_b1_c213 = true := rfl

private theorem chk_klMinTree880_t2_b1_c214 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1036 klMinTree880_t2_b1_c214 = true := rfl

private theorem chk_klMinTree880_t2_b1_c215 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1765 klMinTree880_t2_b1_c215 = true := rfl

private theorem chk_klMinTree880_t2_b1_n216 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 307 klMinTree880_t2_b1_n216 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c213 chk_klMinTree880_t2_b1_c214 chk_klMinTree880_t2_b1_c215

private theorem chk_klMinTree880_t2_b1_c217 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 550 klMinTree880_t2_b1_c217 = true := rfl

private theorem chk_klMinTree880_t2_b1_c218 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1279 klMinTree880_t2_b1_c218 = true := rfl

private theorem chk_klMinTree880_t2_b1_c219 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2008 klMinTree880_t2_b1_c219 = true := rfl

private theorem chk_klMinTree880_t2_b1_n220 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 550 klMinTree880_t2_b1_n220 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c217 chk_klMinTree880_t2_b1_c218 chk_klMinTree880_t2_b1_c219

private theorem chk_klMinTree880_t2_b1_n221 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 64 klMinTree880_t2_b1_n221 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n212 chk_klMinTree880_t2_b1_n216 chk_klMinTree880_t2_b1_n220

private theorem chk_klMinTree880_t2_b1_c222 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 145 klMinTree880_t2_b1_c222 = true := rfl

private theorem chk_klMinTree880_t2_b1_c223 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 874 klMinTree880_t2_b1_c223 = true := rfl

private theorem chk_klMinTree880_t2_b1_c224 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1603 klMinTree880_t2_b1_c224 = true := rfl

private theorem chk_klMinTree880_t2_b1_n225 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 145 klMinTree880_t2_b1_n225 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c222 chk_klMinTree880_t2_b1_c223 chk_klMinTree880_t2_b1_c224

private theorem chk_klMinTree880_t2_b1_c226 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 388 klMinTree880_t2_b1_c226 = true := rfl

private theorem chk_klMinTree880_t2_b1_c227 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1117 klMinTree880_t2_b1_c227 = true := rfl

private theorem chk_klMinTree880_t2_b1_c228 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1846 klMinTree880_t2_b1_c228 = true := rfl

private theorem chk_klMinTree880_t2_b1_n229 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 388 klMinTree880_t2_b1_n229 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c226 chk_klMinTree880_t2_b1_c227 chk_klMinTree880_t2_b1_c228

private theorem chk_klMinTree880_t2_b1_c230 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 631 klMinTree880_t2_b1_c230 = true := rfl

private theorem chk_klMinTree880_t2_b1_c231 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1360 klMinTree880_t2_b1_c231 = true := rfl

private theorem chk_klMinTree880_t2_b1_c232 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2089 klMinTree880_t2_b1_c232 = true := rfl

private theorem chk_klMinTree880_t2_b1_n233 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 631 klMinTree880_t2_b1_n233 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c230 chk_klMinTree880_t2_b1_c231 chk_klMinTree880_t2_b1_c232

private theorem chk_klMinTree880_t2_b1_n234 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 145 klMinTree880_t2_b1_n234 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n225 chk_klMinTree880_t2_b1_n229 chk_klMinTree880_t2_b1_n233

private theorem chk_klMinTree880_t2_b1_c235 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 226 klMinTree880_t2_b1_c235 = true := rfl

private theorem chk_klMinTree880_t2_b1_c236 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 955 klMinTree880_t2_b1_c236 = true := rfl

private theorem chk_klMinTree880_t2_b1_c237 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1684 klMinTree880_t2_b1_c237 = true := rfl

private theorem chk_klMinTree880_t2_b1_n238 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 226 klMinTree880_t2_b1_n238 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c235 chk_klMinTree880_t2_b1_c236 chk_klMinTree880_t2_b1_c237

private theorem chk_klMinTree880_t2_b1_c239 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 469 klMinTree880_t2_b1_c239 = true := rfl

private theorem chk_klMinTree880_t2_b1_c240 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1198 klMinTree880_t2_b1_c240 = true := rfl

private theorem chk_klMinTree880_t2_b1_c241 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3385 klMinTree880_t2_b1_c241 = true := rfl

private theorem chk_klMinTree880_t2_b1_c242 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5572 klMinTree880_t2_b1_c242 = true := rfl

private theorem chk_klMinTree880_t2_b1_n243 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1198 klMinTree880_t2_b1_n243 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c240 chk_klMinTree880_t2_b1_c241 chk_klMinTree880_t2_b1_c242

private theorem chk_klMinTree880_t2_b1_c244 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1927 klMinTree880_t2_b1_c244 = true := rfl

private theorem chk_klMinTree880_t2_b1_n245 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 469 klMinTree880_t2_b1_n245 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c239 chk_klMinTree880_t2_b1_n243 chk_klMinTree880_t2_b1_c244

private theorem chk_klMinTree880_t2_b1_c246 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 712 klMinTree880_t2_b1_c246 = true := rfl

private theorem chk_klMinTree880_t2_b1_c247 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1441 klMinTree880_t2_b1_c247 = true := rfl

private theorem chk_klMinTree880_t2_b1_c248 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2170 klMinTree880_t2_b1_c248 = true := rfl

private theorem chk_klMinTree880_t2_b1_n249 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 712 klMinTree880_t2_b1_n249 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c246 chk_klMinTree880_t2_b1_c247 chk_klMinTree880_t2_b1_c248

private theorem chk_klMinTree880_t2_b1_n250 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 226 klMinTree880_t2_b1_n250 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n238 chk_klMinTree880_t2_b1_n245 chk_klMinTree880_t2_b1_n249

private theorem chk_klMinTree880_t2_b1_n251 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 64 klMinTree880_t2_b1_n251 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n221 chk_klMinTree880_t2_b1_n234 chk_klMinTree880_t2_b1_n250

private theorem chk_klMinTree880_t2_p101 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 10 klMinTree880_t2_p101 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n165 chk_klMinTree880_t2_b1_n208 chk_klMinTree880_t2_b1_n251

/-- Verified `klMinCheckSub2` certificate shard `TwoE` (`60,048` leaves). -/
theorem klMinTree880_checkTwoE :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 1 klMinTree880_t2_p100 = true ∧
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 10 klMinTree880_t2_p101 = true :=
  ⟨chk_klMinTree880_t2_p100, chk_klMinTree880_t2_p101⟩

end
