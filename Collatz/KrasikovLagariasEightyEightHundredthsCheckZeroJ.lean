module

public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeZero
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeTwo

/-!
# Krasikov–Lagarias `γ = 22/25 = 0.880` Check Shard `ZeroJ`

Kernel-verified `klMinCheckSub0` leaf-inequality shard covering `2` depth-3 subtrees
(`p200`, `p201`; `63,862` leaves) of `klMinTree880_t0`.
-/

@[expose] public section

private theorem chk_klMinTree880_t0_b2_c0 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2 klMinTree880_t0_b2_c0 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 731 klMinTree880_t0_b2_c1 = true := rfl

private theorem chk_klMinTree880_t0_b2_c2 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1460 klMinTree880_t0_b2_c2 = true := rfl

private theorem chk_klMinTree880_t0_b2_n3 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 2 klMinTree880_t0_b2_n3 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c0 chk_klMinTree880_t0_b2_c1 chk_klMinTree880_t0_b2_c2

private theorem chk_klMinTree880_t0_b2_c4 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 245 klMinTree880_t0_b2_c4 = true := rfl

private theorem chk_klMinTree880_t0_b2_c5 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 974 klMinTree880_t0_b2_c5 = true := rfl

private theorem chk_klMinTree880_t0_b2_c6 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1703 klMinTree880_t0_b2_c6 = true := rfl

private theorem chk_klMinTree880_t0_b2_n7 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 245 klMinTree880_t0_b2_n7 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c4 chk_klMinTree880_t0_b2_c5 chk_klMinTree880_t0_b2_c6

private theorem chk_klMinTree880_t0_b2_c8 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 488 klMinTree880_t0_b2_c8 = true := rfl

private theorem chk_klMinTree880_t0_b2_c9 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1217 klMinTree880_t0_b2_c9 = true := rfl

private theorem chk_klMinTree880_t0_b2_c10 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1946 klMinTree880_t0_b2_c10 = true := rfl

private theorem chk_klMinTree880_t0_b2_n11 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 488 klMinTree880_t0_b2_n11 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c8 chk_klMinTree880_t0_b2_c9 chk_klMinTree880_t0_b2_c10

private theorem chk_klMinTree880_t0_b2_n12 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 2 klMinTree880_t0_b2_n12 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n3 chk_klMinTree880_t0_b2_n7 chk_klMinTree880_t0_b2_n11

private theorem chk_klMinTree880_t0_b2_c13 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 83 klMinTree880_t0_b2_c13 = true := rfl

private theorem chk_klMinTree880_t0_b2_c14 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 812 klMinTree880_t0_b2_c14 = true := rfl

private theorem chk_klMinTree880_t0_b2_c15 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 1541 klMinTree880_t0_b2_c15 = true := rfl

private theorem chk_klMinTree880_t0_b2_c16 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 3728 klMinTree880_t0_b2_c16 = true := rfl

private theorem chk_klMinTree880_t0_b2_c17 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 5915 klMinTree880_t0_b2_c17 = true := rfl

private theorem chk_klMinTree880_t0_b2_n18 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1541 klMinTree880_t0_b2_n18 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c15 chk_klMinTree880_t0_b2_c16 chk_klMinTree880_t0_b2_c17

private theorem chk_klMinTree880_t0_b2_n19 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 83 klMinTree880_t0_b2_n19 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c13 chk_klMinTree880_t0_b2_c14 chk_klMinTree880_t0_b2_n18

private theorem chk_klMinTree880_t0_b2_c20 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 326 klMinTree880_t0_b2_c20 = true := rfl

private theorem chk_klMinTree880_t0_b2_c21 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1055 klMinTree880_t0_b2_c21 = true := rfl

private theorem chk_klMinTree880_t0_b2_c22 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1784 klMinTree880_t0_b2_c22 = true := rfl

private theorem chk_klMinTree880_t0_b2_n23 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 326 klMinTree880_t0_b2_n23 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c20 chk_klMinTree880_t0_b2_c21 chk_klMinTree880_t0_b2_c22

private theorem chk_klMinTree880_t0_b2_c24 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 569 klMinTree880_t0_b2_c24 = true := rfl

private theorem chk_klMinTree880_t0_b2_c25 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1298 klMinTree880_t0_b2_c25 = true := rfl

private theorem chk_klMinTree880_t0_b2_c26 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2027 klMinTree880_t0_b2_c26 = true := rfl

private theorem chk_klMinTree880_t0_b2_n27 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 569 klMinTree880_t0_b2_n27 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c24 chk_klMinTree880_t0_b2_c25 chk_klMinTree880_t0_b2_c26

private theorem chk_klMinTree880_t0_b2_n28 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 83 klMinTree880_t0_b2_n28 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n19 chk_klMinTree880_t0_b2_n23 chk_klMinTree880_t0_b2_n27

private theorem chk_klMinTree880_t0_b2_c29 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 164 klMinTree880_t0_b2_c29 = true := rfl

private theorem chk_klMinTree880_t0_b2_c30 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 893 klMinTree880_t0_b2_c30 = true := rfl

private theorem chk_klMinTree880_t0_b2_c31 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1622 klMinTree880_t0_b2_c31 = true := rfl

private theorem chk_klMinTree880_t0_b2_n32 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 164 klMinTree880_t0_b2_n32 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c29 chk_klMinTree880_t0_b2_c30 chk_klMinTree880_t0_b2_c31

private theorem chk_klMinTree880_t0_b2_c33 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 407 klMinTree880_t0_b2_c33 = true := rfl

private theorem chk_klMinTree880_t0_b2_c34 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1136 klMinTree880_t0_b2_c34 = true := rfl

private theorem chk_klMinTree880_t0_b2_c35 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1865 klMinTree880_t0_b2_c35 = true := rfl

private theorem chk_klMinTree880_t0_b2_n36 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 407 klMinTree880_t0_b2_n36 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c33 chk_klMinTree880_t0_b2_c34 chk_klMinTree880_t0_b2_c35

private theorem chk_klMinTree880_t0_b2_c37 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 650 klMinTree880_t0_b2_c37 = true := rfl

private theorem chk_klMinTree880_t0_b2_c38 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1379 klMinTree880_t0_b2_c38 = true := rfl

private theorem chk_klMinTree880_t0_b2_c39 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2108 klMinTree880_t0_b2_c39 = true := rfl

private theorem chk_klMinTree880_t0_b2_n40 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 650 klMinTree880_t0_b2_n40 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c37 chk_klMinTree880_t0_b2_c38 chk_klMinTree880_t0_b2_c39

private theorem chk_klMinTree880_t0_b2_n41 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 164 klMinTree880_t0_b2_n41 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n32 chk_klMinTree880_t0_b2_n36 chk_klMinTree880_t0_b2_n40

private theorem chk_klMinTree880_t0_b2_n42 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 2 klMinTree880_t0_b2_n42 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n12 chk_klMinTree880_t0_b2_n28 chk_klMinTree880_t0_b2_n41

private theorem chk_klMinTree880_t0_b2_c43 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 29 klMinTree880_t0_b2_c43 = true := rfl

private theorem chk_klMinTree880_t0_b2_c44 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 758 klMinTree880_t0_b2_c44 = true := rfl

private theorem chk_klMinTree880_t0_b2_c45 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1487 klMinTree880_t0_b2_c45 = true := rfl

private theorem chk_klMinTree880_t0_b2_n46 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 29 klMinTree880_t0_b2_n46 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c43 chk_klMinTree880_t0_b2_c44 chk_klMinTree880_t0_b2_c45

private theorem chk_klMinTree880_t0_b2_c47 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 272 klMinTree880_t0_b2_c47 = true := rfl

private theorem chk_klMinTree880_t0_b2_c48 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1001 klMinTree880_t0_b2_c48 = true := rfl

private theorem chk_klMinTree880_t0_b2_c49 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1730 klMinTree880_t0_b2_c49 = true := rfl

private theorem chk_klMinTree880_t0_b2_n50 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 272 klMinTree880_t0_b2_n50 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c47 chk_klMinTree880_t0_b2_c48 chk_klMinTree880_t0_b2_c49

private theorem chk_klMinTree880_t0_b2_c51 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 515 klMinTree880_t0_b2_c51 = true := rfl

private theorem chk_klMinTree880_t0_b2_c52 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1244 klMinTree880_t0_b2_c52 = true := rfl

private theorem chk_klMinTree880_t0_b2_c53 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1973 klMinTree880_t0_b2_c53 = true := rfl

private theorem chk_klMinTree880_t0_b2_n54 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 515 klMinTree880_t0_b2_n54 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c51 chk_klMinTree880_t0_b2_c52 chk_klMinTree880_t0_b2_c53

private theorem chk_klMinTree880_t0_b2_n55 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 29 klMinTree880_t0_b2_n55 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n46 chk_klMinTree880_t0_b2_n50 chk_klMinTree880_t0_b2_n54

private theorem chk_klMinTree880_t0_b2_c56 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 110 klMinTree880_t0_b2_c56 = true := rfl

private theorem chk_klMinTree880_t0_b2_c57 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 839 klMinTree880_t0_b2_c57 = true := rfl

private theorem chk_klMinTree880_t0_b2_c58 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1568 klMinTree880_t0_b2_c58 = true := rfl

private theorem chk_klMinTree880_t0_b2_n59 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 110 klMinTree880_t0_b2_n59 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c56 chk_klMinTree880_t0_b2_c57 chk_klMinTree880_t0_b2_c58

private theorem chk_klMinTree880_t0_b2_c60 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 353 klMinTree880_t0_b2_c60 = true := rfl

private theorem chk_klMinTree880_t0_b2_c61 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1082 klMinTree880_t0_b2_c61 = true := rfl

private theorem chk_klMinTree880_t0_b2_c62 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 1811 klMinTree880_t0_b2_c62 = true := rfl

private theorem chk_klMinTree880_t0_b2_c63 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 3998 klMinTree880_t0_b2_c63 = true := rfl

private theorem chk_klMinTree880_t0_b2_c64 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 6185 klMinTree880_t0_b2_c64 = true := rfl

private theorem chk_klMinTree880_t0_b2_n65 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1811 klMinTree880_t0_b2_n65 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c62 chk_klMinTree880_t0_b2_c63 chk_klMinTree880_t0_b2_c64

private theorem chk_klMinTree880_t0_b2_n66 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 353 klMinTree880_t0_b2_n66 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c60 chk_klMinTree880_t0_b2_c61 chk_klMinTree880_t0_b2_n65

private theorem chk_klMinTree880_t0_b2_c67 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 596 klMinTree880_t0_b2_c67 = true := rfl

private theorem chk_klMinTree880_t0_b2_c68 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1325 klMinTree880_t0_b2_c68 = true := rfl

private theorem chk_klMinTree880_t0_b2_c69 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2054 klMinTree880_t0_b2_c69 = true := rfl

private theorem chk_klMinTree880_t0_b2_n70 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 596 klMinTree880_t0_b2_n70 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c67 chk_klMinTree880_t0_b2_c68 chk_klMinTree880_t0_b2_c69

private theorem chk_klMinTree880_t0_b2_n71 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 110 klMinTree880_t0_b2_n71 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n59 chk_klMinTree880_t0_b2_n66 chk_klMinTree880_t0_b2_n70

private theorem chk_klMinTree880_t0_b2_c72 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 191 klMinTree880_t0_b2_c72 = true := rfl

private theorem chk_klMinTree880_t0_b2_c73 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 920 klMinTree880_t0_b2_c73 = true := rfl

private theorem chk_klMinTree880_t0_b2_c74 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1649 klMinTree880_t0_b2_c74 = true := rfl

private theorem chk_klMinTree880_t0_b2_n75 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 191 klMinTree880_t0_b2_n75 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c72 chk_klMinTree880_t0_b2_c73 chk_klMinTree880_t0_b2_c74

private theorem chk_klMinTree880_t0_b2_c76 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 434 klMinTree880_t0_b2_c76 = true := rfl

private theorem chk_klMinTree880_t0_b2_c77 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1163 klMinTree880_t0_b2_c77 = true := rfl

private theorem chk_klMinTree880_t0_b2_c78 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1892 klMinTree880_t0_b2_c78 = true := rfl

private theorem chk_klMinTree880_t0_b2_n79 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 434 klMinTree880_t0_b2_n79 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c76 chk_klMinTree880_t0_b2_c77 chk_klMinTree880_t0_b2_c78

private theorem chk_klMinTree880_t0_b2_c80 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 677 klMinTree880_t0_b2_c80 = true := rfl

private theorem chk_klMinTree880_t0_b2_c81 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 2864 klMinTree880_t0_b2_c81 = true := rfl

private theorem chk_klMinTree880_t0_b2_c82 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 5051 klMinTree880_t0_b2_c82 = true := rfl

private theorem chk_klMinTree880_t0_b2_n83 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 677 klMinTree880_t0_b2_n83 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c80 chk_klMinTree880_t0_b2_c81 chk_klMinTree880_t0_b2_c82

private theorem chk_klMinTree880_t0_b2_c84 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1406 klMinTree880_t0_b2_c84 = true := rfl

private theorem chk_klMinTree880_t0_b2_c85 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2135 klMinTree880_t0_b2_c85 = true := rfl

private theorem chk_klMinTree880_t0_b2_n86 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 677 klMinTree880_t0_b2_n86 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n83 chk_klMinTree880_t0_b2_c84 chk_klMinTree880_t0_b2_c85

private theorem chk_klMinTree880_t0_b2_n87 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 191 klMinTree880_t0_b2_n87 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n75 chk_klMinTree880_t0_b2_n79 chk_klMinTree880_t0_b2_n86

private theorem chk_klMinTree880_t0_b2_n88 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 29 klMinTree880_t0_b2_n88 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n55 chk_klMinTree880_t0_b2_n71 chk_klMinTree880_t0_b2_n87

private theorem chk_klMinTree880_t0_b2_c89 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 56 klMinTree880_t0_b2_c89 = true := rfl

private theorem chk_klMinTree880_t0_b2_c90 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 785 klMinTree880_t0_b2_c90 = true := rfl

private theorem chk_klMinTree880_t0_b2_c91 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 1514 klMinTree880_t0_b2_c91 = true := rfl

private theorem chk_klMinTree880_t0_b2_c92 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 3701 klMinTree880_t0_b2_c92 = true := rfl

private theorem chk_klMinTree880_t0_b2_c93 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 5888 klMinTree880_t0_b2_c93 = true := rfl

private theorem chk_klMinTree880_t0_b2_n94 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1514 klMinTree880_t0_b2_n94 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c91 chk_klMinTree880_t0_b2_c92 chk_klMinTree880_t0_b2_c93

private theorem chk_klMinTree880_t0_b2_n95 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 56 klMinTree880_t0_b2_n95 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c89 chk_klMinTree880_t0_b2_c90 chk_klMinTree880_t0_b2_n94

private theorem chk_klMinTree880_t0_b2_c96 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 299 klMinTree880_t0_b2_c96 = true := rfl

private theorem chk_klMinTree880_t0_b2_c97 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1028 klMinTree880_t0_b2_c97 = true := rfl

private theorem chk_klMinTree880_t0_b2_c98 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 1757 klMinTree880_t0_b2_c98 = true := rfl

private theorem chk_klMinTree880_t0_b2_c99 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 3944 klMinTree880_t0_b2_c99 = true := rfl

private theorem chk_klMinTree880_t0_b2_c100 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 6131 klMinTree880_t0_b2_c100 = true := rfl

private theorem chk_klMinTree880_t0_b2_n101 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1757 klMinTree880_t0_b2_n101 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c98 chk_klMinTree880_t0_b2_c99 chk_klMinTree880_t0_b2_c100

private theorem chk_klMinTree880_t0_b2_n102 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 299 klMinTree880_t0_b2_n102 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c96 chk_klMinTree880_t0_b2_c97 chk_klMinTree880_t0_b2_n101

private theorem chk_klMinTree880_t0_b2_c103 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 542 klMinTree880_t0_b2_c103 = true := rfl

private theorem chk_klMinTree880_t0_b2_c104 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1271 klMinTree880_t0_b2_c104 = true := rfl

private theorem chk_klMinTree880_t0_b2_c105 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2000 klMinTree880_t0_b2_c105 = true := rfl

private theorem chk_klMinTree880_t0_b2_n106 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 542 klMinTree880_t0_b2_n106 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c103 chk_klMinTree880_t0_b2_c104 chk_klMinTree880_t0_b2_c105

private theorem chk_klMinTree880_t0_b2_n107 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 56 klMinTree880_t0_b2_n107 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n95 chk_klMinTree880_t0_b2_n102 chk_klMinTree880_t0_b2_n106

private theorem chk_klMinTree880_t0_b2_c108 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 137 klMinTree880_t0_b2_c108 = true := rfl

private theorem chk_klMinTree880_t0_b2_c109 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 866 klMinTree880_t0_b2_c109 = true := rfl

private theorem chk_klMinTree880_t0_b2_c110 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 3053 klMinTree880_t0_b2_c110 = true := rfl

private theorem chk_klMinTree880_t0_b2_c111 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 5240 klMinTree880_t0_b2_c111 = true := rfl

private theorem chk_klMinTree880_t0_b2_n112 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 866 klMinTree880_t0_b2_n112 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c109 chk_klMinTree880_t0_b2_c110 chk_klMinTree880_t0_b2_c111

private theorem chk_klMinTree880_t0_b2_c113 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1595 klMinTree880_t0_b2_c113 = true := rfl

private theorem chk_klMinTree880_t0_b2_n114 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 137 klMinTree880_t0_b2_n114 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c108 chk_klMinTree880_t0_b2_n112 chk_klMinTree880_t0_b2_c113

private theorem chk_klMinTree880_t0_b2_c115 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 380 klMinTree880_t0_b2_c115 = true := rfl

private theorem chk_klMinTree880_t0_b2_c116 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 2567 klMinTree880_t0_b2_c116 = true := rfl

private theorem chk_klMinTree880_t0_b2_c117 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 4754 klMinTree880_t0_b2_c117 = true := rfl

private theorem chk_klMinTree880_t0_b2_n118 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 380 klMinTree880_t0_b2_n118 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c115 chk_klMinTree880_t0_b2_c116 chk_klMinTree880_t0_b2_c117

private theorem chk_klMinTree880_t0_b2_c119 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1109 klMinTree880_t0_b2_c119 = true := rfl

private theorem chk_klMinTree880_t0_b2_c120 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 1838 klMinTree880_t0_b2_c120 = true := rfl

private theorem chk_klMinTree880_t0_b2_c121 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 4025 klMinTree880_t0_b2_c121 = true := rfl

private theorem chk_klMinTree880_t0_b2_c122 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 6212 klMinTree880_t0_b2_c122 = true := rfl

private theorem chk_klMinTree880_t0_b2_n123 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1838 klMinTree880_t0_b2_n123 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c120 chk_klMinTree880_t0_b2_c121 chk_klMinTree880_t0_b2_c122

private theorem chk_klMinTree880_t0_b2_n124 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 380 klMinTree880_t0_b2_n124 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n118 chk_klMinTree880_t0_b2_c119 chk_klMinTree880_t0_b2_n123

private theorem chk_klMinTree880_t0_b2_c125 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 623 klMinTree880_t0_b2_c125 = true := rfl

private theorem chk_klMinTree880_t0_b2_c126 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1352 klMinTree880_t0_b2_c126 = true := rfl

private theorem chk_klMinTree880_t0_b2_c127 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2081 klMinTree880_t0_b2_c127 = true := rfl

private theorem chk_klMinTree880_t0_b2_n128 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 623 klMinTree880_t0_b2_n128 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c125 chk_klMinTree880_t0_b2_c126 chk_klMinTree880_t0_b2_c127

private theorem chk_klMinTree880_t0_b2_n129 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 137 klMinTree880_t0_b2_n129 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n114 chk_klMinTree880_t0_b2_n124 chk_klMinTree880_t0_b2_n128

private theorem chk_klMinTree880_t0_b2_c130 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 218 klMinTree880_t0_b2_c130 = true := rfl

private theorem chk_klMinTree880_t0_b2_c131 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 947 klMinTree880_t0_b2_c131 = true := rfl

private theorem chk_klMinTree880_t0_b2_c132 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1676 klMinTree880_t0_b2_c132 = true := rfl

private theorem chk_klMinTree880_t0_b2_n133 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 218 klMinTree880_t0_b2_n133 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c130 chk_klMinTree880_t0_b2_c131 chk_klMinTree880_t0_b2_c132

private theorem chk_klMinTree880_t0_b2_c134 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 461 klMinTree880_t0_b2_c134 = true := rfl

private theorem chk_klMinTree880_t0_b2_c135 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1190 klMinTree880_t0_b2_c135 = true := rfl

private theorem chk_klMinTree880_t0_b2_c136 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1919 klMinTree880_t0_b2_c136 = true := rfl

private theorem chk_klMinTree880_t0_b2_n137 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 461 klMinTree880_t0_b2_n137 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c134 chk_klMinTree880_t0_b2_c135 chk_klMinTree880_t0_b2_c136

private theorem chk_klMinTree880_t0_b2_c138 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 704 klMinTree880_t0_b2_c138 = true := rfl

private theorem chk_klMinTree880_t0_b2_c139 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1433 klMinTree880_t0_b2_c139 = true := rfl

private theorem chk_klMinTree880_t0_b2_c140 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2162 klMinTree880_t0_b2_c140 = true := rfl

private theorem chk_klMinTree880_t0_b2_n141 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 704 klMinTree880_t0_b2_n141 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c138 chk_klMinTree880_t0_b2_c139 chk_klMinTree880_t0_b2_c140

private theorem chk_klMinTree880_t0_b2_n142 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 218 klMinTree880_t0_b2_n142 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n133 chk_klMinTree880_t0_b2_n137 chk_klMinTree880_t0_b2_n141

private theorem chk_klMinTree880_t0_b2_n143 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 56 klMinTree880_t0_b2_n143 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n107 chk_klMinTree880_t0_b2_n129 chk_klMinTree880_t0_b2_n142

private theorem chk_klMinTree880_t0_p200 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 2 klMinTree880_t0_p200 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n42 chk_klMinTree880_t0_b2_n88 chk_klMinTree880_t0_b2_n143

private theorem chk_klMinTree880_t0_b2_c144 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 11 klMinTree880_t0_b2_c144 = true := rfl

private theorem chk_klMinTree880_t0_b2_c145 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 740 klMinTree880_t0_b2_c145 = true := rfl

private theorem chk_klMinTree880_t0_b2_c146 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1469 klMinTree880_t0_b2_c146 = true := rfl

private theorem chk_klMinTree880_t0_b2_n147 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 11 klMinTree880_t0_b2_n147 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c144 chk_klMinTree880_t0_b2_c145 chk_klMinTree880_t0_b2_c146

private theorem chk_klMinTree880_t0_b2_c148 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 254 klMinTree880_t0_b2_c148 = true := rfl

private theorem chk_klMinTree880_t0_b2_c149 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 983 klMinTree880_t0_b2_c149 = true := rfl

private theorem chk_klMinTree880_t0_b2_c150 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1712 klMinTree880_t0_b2_c150 = true := rfl

private theorem chk_klMinTree880_t0_b2_n151 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 254 klMinTree880_t0_b2_n151 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c148 chk_klMinTree880_t0_b2_c149 chk_klMinTree880_t0_b2_c150

private theorem chk_klMinTree880_t0_b2_c152 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 497 klMinTree880_t0_b2_c152 = true := rfl

private theorem chk_klMinTree880_t0_b2_c153 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1226 klMinTree880_t0_b2_c153 = true := rfl

private theorem chk_klMinTree880_t0_b2_c154 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1955 klMinTree880_t0_b2_c154 = true := rfl

private theorem chk_klMinTree880_t0_b2_n155 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 497 klMinTree880_t0_b2_n155 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c152 chk_klMinTree880_t0_b2_c153 chk_klMinTree880_t0_b2_c154

private theorem chk_klMinTree880_t0_b2_n156 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 11 klMinTree880_t0_b2_n156 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n147 chk_klMinTree880_t0_b2_n151 chk_klMinTree880_t0_b2_n155

private theorem chk_klMinTree880_t0_b2_c157 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 92 klMinTree880_t0_b2_c157 = true := rfl

private theorem chk_klMinTree880_t0_b2_c158 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 821 klMinTree880_t0_b2_c158 = true := rfl

private theorem chk_klMinTree880_t0_b2_c159 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1550 klMinTree880_t0_b2_c159 = true := rfl

private theorem chk_klMinTree880_t0_b2_n160 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 92 klMinTree880_t0_b2_n160 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c157 chk_klMinTree880_t0_b2_c158 chk_klMinTree880_t0_b2_c159

private theorem chk_klMinTree880_t0_b2_c161 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 335 klMinTree880_t0_b2_c161 = true := rfl

private theorem chk_klMinTree880_t0_b2_c162 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1064 klMinTree880_t0_b2_c162 = true := rfl

private theorem chk_klMinTree880_t0_b2_c163 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 1793 klMinTree880_t0_b2_c163 = true := rfl

private theorem chk_klMinTree880_t0_b2_c164 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 3980 klMinTree880_t0_b2_c164 = true := rfl

private theorem chk_klMinTree880_t0_b2_c165 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 6167 klMinTree880_t0_b2_c165 = true := rfl

private theorem chk_klMinTree880_t0_b2_n166 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1793 klMinTree880_t0_b2_n166 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c163 chk_klMinTree880_t0_b2_c164 chk_klMinTree880_t0_b2_c165

private theorem chk_klMinTree880_t0_b2_n167 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 335 klMinTree880_t0_b2_n167 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c161 chk_klMinTree880_t0_b2_c162 chk_klMinTree880_t0_b2_n166

private theorem chk_klMinTree880_t0_b2_c168 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 578 klMinTree880_t0_b2_c168 = true := rfl

private theorem chk_klMinTree880_t0_b2_c169 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1307 klMinTree880_t0_b2_c169 = true := rfl

private theorem chk_klMinTree880_t0_b2_c170 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2036 klMinTree880_t0_b2_c170 = true := rfl

private theorem chk_klMinTree880_t0_b2_n171 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 578 klMinTree880_t0_b2_n171 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c168 chk_klMinTree880_t0_b2_c169 chk_klMinTree880_t0_b2_c170

private theorem chk_klMinTree880_t0_b2_n172 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 92 klMinTree880_t0_b2_n172 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n160 chk_klMinTree880_t0_b2_n167 chk_klMinTree880_t0_b2_n171

private theorem chk_klMinTree880_t0_b2_c173 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 173 klMinTree880_t0_b2_c173 = true := rfl

private theorem chk_klMinTree880_t0_b2_c174 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 902 klMinTree880_t0_b2_c174 = true := rfl

private theorem chk_klMinTree880_t0_b2_c175 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1631 klMinTree880_t0_b2_c175 = true := rfl

private theorem chk_klMinTree880_t0_b2_n176 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 173 klMinTree880_t0_b2_n176 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c173 chk_klMinTree880_t0_b2_c174 chk_klMinTree880_t0_b2_c175

private theorem chk_klMinTree880_t0_b2_c177 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 416 klMinTree880_t0_b2_c177 = true := rfl

private theorem chk_klMinTree880_t0_b2_c178 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1145 klMinTree880_t0_b2_c178 = true := rfl

private theorem chk_klMinTree880_t0_b2_c179 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1874 klMinTree880_t0_b2_c179 = true := rfl

private theorem chk_klMinTree880_t0_b2_n180 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 416 klMinTree880_t0_b2_n180 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c177 chk_klMinTree880_t0_b2_c178 chk_klMinTree880_t0_b2_c179

private theorem chk_klMinTree880_t0_b2_c181 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 659 klMinTree880_t0_b2_c181 = true := rfl

private theorem chk_klMinTree880_t0_b2_c182 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1388 klMinTree880_t0_b2_c182 = true := rfl

private theorem chk_klMinTree880_t0_b2_c183 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2117 klMinTree880_t0_b2_c183 = true := rfl

private theorem chk_klMinTree880_t0_b2_n184 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 659 klMinTree880_t0_b2_n184 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c181 chk_klMinTree880_t0_b2_c182 chk_klMinTree880_t0_b2_c183

private theorem chk_klMinTree880_t0_b2_n185 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 173 klMinTree880_t0_b2_n185 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n176 chk_klMinTree880_t0_b2_n180 chk_klMinTree880_t0_b2_n184

private theorem chk_klMinTree880_t0_b2_n186 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 11 klMinTree880_t0_b2_n186 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n156 chk_klMinTree880_t0_b2_n172 chk_klMinTree880_t0_b2_n185

private theorem chk_klMinTree880_t0_b2_c187 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 38 klMinTree880_t0_b2_c187 = true := rfl

private theorem chk_klMinTree880_t0_b2_c188 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 767 klMinTree880_t0_b2_c188 = true := rfl

private theorem chk_klMinTree880_t0_b2_c189 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1496 klMinTree880_t0_b2_c189 = true := rfl

private theorem chk_klMinTree880_t0_b2_n190 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 38 klMinTree880_t0_b2_n190 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c187 chk_klMinTree880_t0_b2_c188 chk_klMinTree880_t0_b2_c189

private theorem chk_klMinTree880_t0_b2_c191 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 281 klMinTree880_t0_b2_c191 = true := rfl

private theorem chk_klMinTree880_t0_b2_c192 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1010 klMinTree880_t0_b2_c192 = true := rfl

private theorem chk_klMinTree880_t0_b2_c193 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1739 klMinTree880_t0_b2_c193 = true := rfl

private theorem chk_klMinTree880_t0_b2_n194 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 281 klMinTree880_t0_b2_n194 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c191 chk_klMinTree880_t0_b2_c192 chk_klMinTree880_t0_b2_c193

private theorem chk_klMinTree880_t0_b2_c195 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 524 klMinTree880_t0_b2_c195 = true := rfl

private theorem chk_klMinTree880_t0_b2_c196 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1253 klMinTree880_t0_b2_c196 = true := rfl

private theorem chk_klMinTree880_t0_b2_c197 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1982 klMinTree880_t0_b2_c197 = true := rfl

private theorem chk_klMinTree880_t0_b2_n198 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 524 klMinTree880_t0_b2_n198 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c195 chk_klMinTree880_t0_b2_c196 chk_klMinTree880_t0_b2_c197

private theorem chk_klMinTree880_t0_b2_n199 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 38 klMinTree880_t0_b2_n199 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n190 chk_klMinTree880_t0_b2_n194 chk_klMinTree880_t0_b2_n198

private theorem chk_klMinTree880_t0_b2_c200 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 119 klMinTree880_t0_b2_c200 = true := rfl

private theorem chk_klMinTree880_t0_b2_c201 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 848 klMinTree880_t0_b2_c201 = true := rfl

private theorem chk_klMinTree880_t0_b2_c202 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1577 klMinTree880_t0_b2_c202 = true := rfl

private theorem chk_klMinTree880_t0_b2_n203 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 119 klMinTree880_t0_b2_n203 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c200 chk_klMinTree880_t0_b2_c201 chk_klMinTree880_t0_b2_c202

private theorem chk_klMinTree880_t0_b2_c204 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 362 klMinTree880_t0_b2_c204 = true := rfl

private theorem chk_klMinTree880_t0_b2_c205 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1091 klMinTree880_t0_b2_c205 = true := rfl

private theorem chk_klMinTree880_t0_b2_c206 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1820 klMinTree880_t0_b2_c206 = true := rfl

private theorem chk_klMinTree880_t0_b2_n207 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 362 klMinTree880_t0_b2_n207 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c204 chk_klMinTree880_t0_b2_c205 chk_klMinTree880_t0_b2_c206

private theorem chk_klMinTree880_t0_b2_c208 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 605 klMinTree880_t0_b2_c208 = true := rfl

private theorem chk_klMinTree880_t0_b2_c209 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 2792 klMinTree880_t0_b2_c209 = true := rfl

private theorem chk_klMinTree880_t0_b2_c210 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 4979 klMinTree880_t0_b2_c210 = true := rfl

private theorem chk_klMinTree880_t0_b2_n211 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 605 klMinTree880_t0_b2_n211 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c208 chk_klMinTree880_t0_b2_c209 chk_klMinTree880_t0_b2_c210

private theorem chk_klMinTree880_t0_b2_c212 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1334 klMinTree880_t0_b2_c212 = true := rfl

private theorem chk_klMinTree880_t0_b2_c213 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2063 klMinTree880_t0_b2_c213 = true := rfl

private theorem chk_klMinTree880_t0_b2_n214 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 605 klMinTree880_t0_b2_n214 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n211 chk_klMinTree880_t0_b2_c212 chk_klMinTree880_t0_b2_c213

private theorem chk_klMinTree880_t0_b2_n215 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 119 klMinTree880_t0_b2_n215 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n203 chk_klMinTree880_t0_b2_n207 chk_klMinTree880_t0_b2_n214

private theorem chk_klMinTree880_t0_b2_c216 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 200 klMinTree880_t0_b2_c216 = true := rfl

private theorem chk_klMinTree880_t0_b2_c217 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 929 klMinTree880_t0_b2_c217 = true := rfl

private theorem chk_klMinTree880_t0_b2_c218 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1658 klMinTree880_t0_b2_c218 = true := rfl

private theorem chk_klMinTree880_t0_b2_n219 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 200 klMinTree880_t0_b2_n219 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c216 chk_klMinTree880_t0_b2_c217 chk_klMinTree880_t0_b2_c218

private theorem chk_klMinTree880_t0_b2_c220 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 443 klMinTree880_t0_b2_c220 = true := rfl

private theorem chk_klMinTree880_t0_b2_c221 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1172 klMinTree880_t0_b2_c221 = true := rfl

private theorem chk_klMinTree880_t0_b2_c222 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1901 klMinTree880_t0_b2_c222 = true := rfl

private theorem chk_klMinTree880_t0_b2_n223 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 443 klMinTree880_t0_b2_n223 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c220 chk_klMinTree880_t0_b2_c221 chk_klMinTree880_t0_b2_c222

private theorem chk_klMinTree880_t0_b2_c224 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 686 klMinTree880_t0_b2_c224 = true := rfl

private theorem chk_klMinTree880_t0_b2_c225 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1415 klMinTree880_t0_b2_c225 = true := rfl

private theorem chk_klMinTree880_t0_b2_c226 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2144 klMinTree880_t0_b2_c226 = true := rfl

private theorem chk_klMinTree880_t0_b2_n227 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 686 klMinTree880_t0_b2_n227 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c224 chk_klMinTree880_t0_b2_c225 chk_klMinTree880_t0_b2_c226

private theorem chk_klMinTree880_t0_b2_n228 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 200 klMinTree880_t0_b2_n228 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n219 chk_klMinTree880_t0_b2_n223 chk_klMinTree880_t0_b2_n227

private theorem chk_klMinTree880_t0_b2_n229 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 38 klMinTree880_t0_b2_n229 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n199 chk_klMinTree880_t0_b2_n215 chk_klMinTree880_t0_b2_n228

private theorem chk_klMinTree880_t0_b2_c230 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 65 klMinTree880_t0_b2_c230 = true := rfl

private theorem chk_klMinTree880_t0_b2_c231 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 794 klMinTree880_t0_b2_c231 = true := rfl

private theorem chk_klMinTree880_t0_b2_c232 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1523 klMinTree880_t0_b2_c232 = true := rfl

private theorem chk_klMinTree880_t0_b2_n233 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 65 klMinTree880_t0_b2_n233 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c230 chk_klMinTree880_t0_b2_c231 chk_klMinTree880_t0_b2_c232

private theorem chk_klMinTree880_t0_b2_c234 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 308 klMinTree880_t0_b2_c234 = true := rfl

private theorem chk_klMinTree880_t0_b2_c235 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1037 klMinTree880_t0_b2_c235 = true := rfl

private theorem chk_klMinTree880_t0_b2_c236 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1766 klMinTree880_t0_b2_c236 = true := rfl

private theorem chk_klMinTree880_t0_b2_n237 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 308 klMinTree880_t0_b2_n237 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c234 chk_klMinTree880_t0_b2_c235 chk_klMinTree880_t0_b2_c236

private theorem chk_klMinTree880_t0_b2_c238 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 551 klMinTree880_t0_b2_c238 = true := rfl

private theorem chk_klMinTree880_t0_b2_c239 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1280 klMinTree880_t0_b2_c239 = true := rfl

private theorem chk_klMinTree880_t0_b2_c240 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2009 klMinTree880_t0_b2_c240 = true := rfl

private theorem chk_klMinTree880_t0_b2_n241 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 551 klMinTree880_t0_b2_n241 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c238 chk_klMinTree880_t0_b2_c239 chk_klMinTree880_t0_b2_c240

private theorem chk_klMinTree880_t0_b2_n242 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 65 klMinTree880_t0_b2_n242 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n233 chk_klMinTree880_t0_b2_n237 chk_klMinTree880_t0_b2_n241

private theorem chk_klMinTree880_t0_b2_c243 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 146 klMinTree880_t0_b2_c243 = true := rfl

private theorem chk_klMinTree880_t0_b2_c244 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 875 klMinTree880_t0_b2_c244 = true := rfl

private theorem chk_klMinTree880_t0_b2_c245 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1604 klMinTree880_t0_b2_c245 = true := rfl

private theorem chk_klMinTree880_t0_b2_n246 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 146 klMinTree880_t0_b2_n246 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c243 chk_klMinTree880_t0_b2_c244 chk_klMinTree880_t0_b2_c245

private theorem chk_klMinTree880_t0_b2_c247 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 389 klMinTree880_t0_b2_c247 = true := rfl

private theorem chk_klMinTree880_t0_b2_c248 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1118 klMinTree880_t0_b2_c248 = true := rfl

private theorem chk_klMinTree880_t0_b2_c249 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1847 klMinTree880_t0_b2_c249 = true := rfl

private theorem chk_klMinTree880_t0_b2_n250 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 389 klMinTree880_t0_b2_n250 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c247 chk_klMinTree880_t0_b2_c248 chk_klMinTree880_t0_b2_c249

private theorem chk_klMinTree880_t0_b2_c251 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 632 klMinTree880_t0_b2_c251 = true := rfl

private theorem chk_klMinTree880_t0_b2_c252 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1361 klMinTree880_t0_b2_c252 = true := rfl

private theorem chk_klMinTree880_t0_b2_c253 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2090 klMinTree880_t0_b2_c253 = true := rfl

private theorem chk_klMinTree880_t0_b2_n254 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 632 klMinTree880_t0_b2_n254 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c251 chk_klMinTree880_t0_b2_c252 chk_klMinTree880_t0_b2_c253

private theorem chk_klMinTree880_t0_b2_n255 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 146 klMinTree880_t0_b2_n255 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n246 chk_klMinTree880_t0_b2_n250 chk_klMinTree880_t0_b2_n254

private theorem chk_klMinTree880_t0_b2_c256 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 227 klMinTree880_t0_b2_c256 = true := rfl

private theorem chk_klMinTree880_t0_b2_c257 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 956 klMinTree880_t0_b2_c257 = true := rfl

private theorem chk_klMinTree880_t0_b2_c258 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1685 klMinTree880_t0_b2_c258 = true := rfl

private theorem chk_klMinTree880_t0_b2_n259 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 227 klMinTree880_t0_b2_n259 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c256 chk_klMinTree880_t0_b2_c257 chk_klMinTree880_t0_b2_c258

private theorem chk_klMinTree880_t0_b2_c260 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 470 klMinTree880_t0_b2_c260 = true := rfl

private theorem chk_klMinTree880_t0_b2_c261 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 1199 klMinTree880_t0_b2_c261 = true := rfl

private theorem chk_klMinTree880_t0_b2_c262 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 3386 klMinTree880_t0_b2_c262 = true := rfl

private theorem chk_klMinTree880_t0_b2_c263 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 5573 klMinTree880_t0_b2_c263 = true := rfl

private theorem chk_klMinTree880_t0_b2_n264 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1199 klMinTree880_t0_b2_n264 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c261 chk_klMinTree880_t0_b2_c262 chk_klMinTree880_t0_b2_c263

private theorem chk_klMinTree880_t0_b2_c265 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1928 klMinTree880_t0_b2_c265 = true := rfl

private theorem chk_klMinTree880_t0_b2_n266 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 470 klMinTree880_t0_b2_n266 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c260 chk_klMinTree880_t0_b2_n264 chk_klMinTree880_t0_b2_c265

private theorem chk_klMinTree880_t0_b2_c267 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 713 klMinTree880_t0_b2_c267 = true := rfl

private theorem chk_klMinTree880_t0_b2_c268 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1442 klMinTree880_t0_b2_c268 = true := rfl

private theorem chk_klMinTree880_t0_b2_c269 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2171 klMinTree880_t0_b2_c269 = true := rfl

private theorem chk_klMinTree880_t0_b2_n270 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 713 klMinTree880_t0_b2_n270 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c267 chk_klMinTree880_t0_b2_c268 chk_klMinTree880_t0_b2_c269

private theorem chk_klMinTree880_t0_b2_n271 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 227 klMinTree880_t0_b2_n271 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n259 chk_klMinTree880_t0_b2_n266 chk_klMinTree880_t0_b2_n270

private theorem chk_klMinTree880_t0_b2_n272 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 65 klMinTree880_t0_b2_n272 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n242 chk_klMinTree880_t0_b2_n255 chk_klMinTree880_t0_b2_n271

private theorem chk_klMinTree880_t0_p201 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 11 klMinTree880_t0_p201 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n186 chk_klMinTree880_t0_b2_n229 chk_klMinTree880_t0_b2_n272

/-- Verified `klMinCheckSub0` certificate shard `ZeroJ` (`63,862` leaves). -/
theorem klMinTree880_checkZeroJ :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 2 klMinTree880_t0_p200 = true ∧
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 11 klMinTree880_t0_p201 = true :=
  ⟨chk_klMinTree880_t0_p200, chk_klMinTree880_t0_p201⟩

end
