module

public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeZero
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeTwo

/-!
# Krasikov–Lagarias `γ = 22/25 = 0.880` Check Shard `TwoA`

Kernel-verified `klMinCheckSub2` leaf-inequality shard covering `2` depth-3 subtrees
(`p000`, `p001`; `57,162` leaves) of `klMinTree880_t2`.
-/

@[expose] public section

private theorem chk_klMinTree880_t2_b0_c0 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 0 klMinTree880_t2_b0_c0 = true := rfl

private theorem chk_klMinTree880_t2_b0_c1 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 729 klMinTree880_t2_b0_c1 = true := rfl

private theorem chk_klMinTree880_t2_b0_c2 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1458 klMinTree880_t2_b0_c2 = true := rfl

private theorem chk_klMinTree880_t2_b0_n3 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 0 klMinTree880_t2_b0_n3 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c0 chk_klMinTree880_t2_b0_c1 chk_klMinTree880_t2_b0_c2

private theorem chk_klMinTree880_t2_b0_c4 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 243 klMinTree880_t2_b0_c4 = true := rfl

private theorem chk_klMinTree880_t2_b0_c5 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 972 klMinTree880_t2_b0_c5 = true := rfl

private theorem chk_klMinTree880_t2_b0_c6 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1701 klMinTree880_t2_b0_c6 = true := rfl

private theorem chk_klMinTree880_t2_b0_n7 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 243 klMinTree880_t2_b0_n7 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c4 chk_klMinTree880_t2_b0_c5 chk_klMinTree880_t2_b0_c6

private theorem chk_klMinTree880_t2_b0_c8 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 486 klMinTree880_t2_b0_c8 = true := rfl

private theorem chk_klMinTree880_t2_b0_c9 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1215 klMinTree880_t2_b0_c9 = true := rfl

private theorem chk_klMinTree880_t2_b0_c10 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1944 klMinTree880_t2_b0_c10 = true := rfl

private theorem chk_klMinTree880_t2_b0_n11 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 486 klMinTree880_t2_b0_n11 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c8 chk_klMinTree880_t2_b0_c9 chk_klMinTree880_t2_b0_c10

private theorem chk_klMinTree880_t2_b0_n12 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 0 klMinTree880_t2_b0_n12 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n3 chk_klMinTree880_t2_b0_n7 chk_klMinTree880_t2_b0_n11

private theorem chk_klMinTree880_t2_b0_c13 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 81 klMinTree880_t2_b0_c13 = true := rfl

private theorem chk_klMinTree880_t2_b0_c14 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 810 klMinTree880_t2_b0_c14 = true := rfl

private theorem chk_klMinTree880_t2_b0_c15 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1539 klMinTree880_t2_b0_c15 = true := rfl

private theorem chk_klMinTree880_t2_b0_n16 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 81 klMinTree880_t2_b0_n16 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c13 chk_klMinTree880_t2_b0_c14 chk_klMinTree880_t2_b0_c15

private theorem chk_klMinTree880_t2_b0_c17 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 324 klMinTree880_t2_b0_c17 = true := rfl

private theorem chk_klMinTree880_t2_b0_c18 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1053 klMinTree880_t2_b0_c18 = true := rfl

private theorem chk_klMinTree880_t2_b0_c19 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1782 klMinTree880_t2_b0_c19 = true := rfl

private theorem chk_klMinTree880_t2_b0_n20 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 324 klMinTree880_t2_b0_n20 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c17 chk_klMinTree880_t2_b0_c18 chk_klMinTree880_t2_b0_c19

private theorem chk_klMinTree880_t2_b0_c21 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 567 klMinTree880_t2_b0_c21 = true := rfl

private theorem chk_klMinTree880_t2_b0_c22 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1296 klMinTree880_t2_b0_c22 = true := rfl

private theorem chk_klMinTree880_t2_b0_c23 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2025 klMinTree880_t2_b0_c23 = true := rfl

private theorem chk_klMinTree880_t2_b0_n24 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 567 klMinTree880_t2_b0_n24 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c21 chk_klMinTree880_t2_b0_c22 chk_klMinTree880_t2_b0_c23

private theorem chk_klMinTree880_t2_b0_n25 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 81 klMinTree880_t2_b0_n25 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n16 chk_klMinTree880_t2_b0_n20 chk_klMinTree880_t2_b0_n24

private theorem chk_klMinTree880_t2_b0_c26 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 162 klMinTree880_t2_b0_c26 = true := rfl

private theorem chk_klMinTree880_t2_b0_c27 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 891 klMinTree880_t2_b0_c27 = true := rfl

private theorem chk_klMinTree880_t2_b0_c28 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1620 klMinTree880_t2_b0_c28 = true := rfl

private theorem chk_klMinTree880_t2_b0_n29 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 162 klMinTree880_t2_b0_n29 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c26 chk_klMinTree880_t2_b0_c27 chk_klMinTree880_t2_b0_c28

private theorem chk_klMinTree880_t2_b0_c30 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 405 klMinTree880_t2_b0_c30 = true := rfl

private theorem chk_klMinTree880_t2_b0_c31 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1134 klMinTree880_t2_b0_c31 = true := rfl

private theorem chk_klMinTree880_t2_b0_c32 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1863 klMinTree880_t2_b0_c32 = true := rfl

private theorem chk_klMinTree880_t2_b0_n33 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 405 klMinTree880_t2_b0_n33 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c30 chk_klMinTree880_t2_b0_c31 chk_klMinTree880_t2_b0_c32

private theorem chk_klMinTree880_t2_b0_c34 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 648 klMinTree880_t2_b0_c34 = true := rfl

private theorem chk_klMinTree880_t2_b0_c35 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1377 klMinTree880_t2_b0_c35 = true := rfl

private theorem chk_klMinTree880_t2_b0_c36 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2106 klMinTree880_t2_b0_c36 = true := rfl

private theorem chk_klMinTree880_t2_b0_n37 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 648 klMinTree880_t2_b0_n37 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c34 chk_klMinTree880_t2_b0_c35 chk_klMinTree880_t2_b0_c36

private theorem chk_klMinTree880_t2_b0_n38 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 162 klMinTree880_t2_b0_n38 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n29 chk_klMinTree880_t2_b0_n33 chk_klMinTree880_t2_b0_n37

private theorem chk_klMinTree880_t2_b0_n39 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 0 klMinTree880_t2_b0_n39 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n12 chk_klMinTree880_t2_b0_n25 chk_klMinTree880_t2_b0_n38

private theorem chk_klMinTree880_t2_b0_c40 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 27 klMinTree880_t2_b0_c40 = true := rfl

private theorem chk_klMinTree880_t2_b0_c41 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 756 klMinTree880_t2_b0_c41 = true := rfl

private theorem chk_klMinTree880_t2_b0_c42 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1485 klMinTree880_t2_b0_c42 = true := rfl

private theorem chk_klMinTree880_t2_b0_n43 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 27 klMinTree880_t2_b0_n43 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c40 chk_klMinTree880_t2_b0_c41 chk_klMinTree880_t2_b0_c42

private theorem chk_klMinTree880_t2_b0_c44 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 270 klMinTree880_t2_b0_c44 = true := rfl

private theorem chk_klMinTree880_t2_b0_c45 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 999 klMinTree880_t2_b0_c45 = true := rfl

private theorem chk_klMinTree880_t2_b0_c46 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1728 klMinTree880_t2_b0_c46 = true := rfl

private theorem chk_klMinTree880_t2_b0_n47 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 270 klMinTree880_t2_b0_n47 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c44 chk_klMinTree880_t2_b0_c45 chk_klMinTree880_t2_b0_c46

private theorem chk_klMinTree880_t2_b0_c48 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 513 klMinTree880_t2_b0_c48 = true := rfl

private theorem chk_klMinTree880_t2_b0_c49 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1242 klMinTree880_t2_b0_c49 = true := rfl

private theorem chk_klMinTree880_t2_b0_c50 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1971 klMinTree880_t2_b0_c50 = true := rfl

private theorem chk_klMinTree880_t2_b0_n51 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 513 klMinTree880_t2_b0_n51 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c48 chk_klMinTree880_t2_b0_c49 chk_klMinTree880_t2_b0_c50

private theorem chk_klMinTree880_t2_b0_n52 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 27 klMinTree880_t2_b0_n52 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n43 chk_klMinTree880_t2_b0_n47 chk_klMinTree880_t2_b0_n51

private theorem chk_klMinTree880_t2_b0_c53 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 108 klMinTree880_t2_b0_c53 = true := rfl

private theorem chk_klMinTree880_t2_b0_c54 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 837 klMinTree880_t2_b0_c54 = true := rfl

private theorem chk_klMinTree880_t2_b0_c55 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1566 klMinTree880_t2_b0_c55 = true := rfl

private theorem chk_klMinTree880_t2_b0_n56 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 108 klMinTree880_t2_b0_n56 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c53 chk_klMinTree880_t2_b0_c54 chk_klMinTree880_t2_b0_c55

private theorem chk_klMinTree880_t2_b0_c57 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 351 klMinTree880_t2_b0_c57 = true := rfl

private theorem chk_klMinTree880_t2_b0_c58 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1080 klMinTree880_t2_b0_c58 = true := rfl

private theorem chk_klMinTree880_t2_b0_c59 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1809 klMinTree880_t2_b0_c59 = true := rfl

private theorem chk_klMinTree880_t2_b0_n60 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 351 klMinTree880_t2_b0_n60 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c57 chk_klMinTree880_t2_b0_c58 chk_klMinTree880_t2_b0_c59

private theorem chk_klMinTree880_t2_b0_c61 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 594 klMinTree880_t2_b0_c61 = true := rfl

private theorem chk_klMinTree880_t2_b0_c62 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1323 klMinTree880_t2_b0_c62 = true := rfl

private theorem chk_klMinTree880_t2_b0_c63 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2052 klMinTree880_t2_b0_c63 = true := rfl

private theorem chk_klMinTree880_t2_b0_n64 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 594 klMinTree880_t2_b0_n64 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c61 chk_klMinTree880_t2_b0_c62 chk_klMinTree880_t2_b0_c63

private theorem chk_klMinTree880_t2_b0_n65 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 108 klMinTree880_t2_b0_n65 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n56 chk_klMinTree880_t2_b0_n60 chk_klMinTree880_t2_b0_n64

private theorem chk_klMinTree880_t2_b0_c66 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 189 klMinTree880_t2_b0_c66 = true := rfl

private theorem chk_klMinTree880_t2_b0_c67 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 918 klMinTree880_t2_b0_c67 = true := rfl

private theorem chk_klMinTree880_t2_b0_c68 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1647 klMinTree880_t2_b0_c68 = true := rfl

private theorem chk_klMinTree880_t2_b0_n69 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 189 klMinTree880_t2_b0_n69 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c66 chk_klMinTree880_t2_b0_c67 chk_klMinTree880_t2_b0_c68

private theorem chk_klMinTree880_t2_b0_c70 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 432 klMinTree880_t2_b0_c70 = true := rfl

private theorem chk_klMinTree880_t2_b0_c71 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1161 klMinTree880_t2_b0_c71 = true := rfl

private theorem chk_klMinTree880_t2_b0_c72 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1890 klMinTree880_t2_b0_c72 = true := rfl

private theorem chk_klMinTree880_t2_b0_n73 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 432 klMinTree880_t2_b0_n73 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c70 chk_klMinTree880_t2_b0_c71 chk_klMinTree880_t2_b0_c72

private theorem chk_klMinTree880_t2_b0_c74 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 675 klMinTree880_t2_b0_c74 = true := rfl

private theorem chk_klMinTree880_t2_b0_c75 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1404 klMinTree880_t2_b0_c75 = true := rfl

private theorem chk_klMinTree880_t2_b0_c76 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2133 klMinTree880_t2_b0_c76 = true := rfl

private theorem chk_klMinTree880_t2_b0_n77 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 675 klMinTree880_t2_b0_n77 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c74 chk_klMinTree880_t2_b0_c75 chk_klMinTree880_t2_b0_c76

private theorem chk_klMinTree880_t2_b0_n78 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 189 klMinTree880_t2_b0_n78 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n69 chk_klMinTree880_t2_b0_n73 chk_klMinTree880_t2_b0_n77

private theorem chk_klMinTree880_t2_b0_n79 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 27 klMinTree880_t2_b0_n79 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n52 chk_klMinTree880_t2_b0_n65 chk_klMinTree880_t2_b0_n78

private theorem chk_klMinTree880_t2_b0_c80 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 54 klMinTree880_t2_b0_c80 = true := rfl

private theorem chk_klMinTree880_t2_b0_c81 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 783 klMinTree880_t2_b0_c81 = true := rfl

private theorem chk_klMinTree880_t2_b0_c82 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1512 klMinTree880_t2_b0_c82 = true := rfl

private theorem chk_klMinTree880_t2_b0_n83 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 54 klMinTree880_t2_b0_n83 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c80 chk_klMinTree880_t2_b0_c81 chk_klMinTree880_t2_b0_c82

private theorem chk_klMinTree880_t2_b0_c84 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 297 klMinTree880_t2_b0_c84 = true := rfl

private theorem chk_klMinTree880_t2_b0_c85 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1026 klMinTree880_t2_b0_c85 = true := rfl

private theorem chk_klMinTree880_t2_b0_c86 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1755 klMinTree880_t2_b0_c86 = true := rfl

private theorem chk_klMinTree880_t2_b0_n87 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 297 klMinTree880_t2_b0_n87 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c84 chk_klMinTree880_t2_b0_c85 chk_klMinTree880_t2_b0_c86

private theorem chk_klMinTree880_t2_b0_c88 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 540 klMinTree880_t2_b0_c88 = true := rfl

private theorem chk_klMinTree880_t2_b0_c89 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1269 klMinTree880_t2_b0_c89 = true := rfl

private theorem chk_klMinTree880_t2_b0_c90 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1998 klMinTree880_t2_b0_c90 = true := rfl

private theorem chk_klMinTree880_t2_b0_n91 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 540 klMinTree880_t2_b0_n91 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c88 chk_klMinTree880_t2_b0_c89 chk_klMinTree880_t2_b0_c90

private theorem chk_klMinTree880_t2_b0_n92 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 54 klMinTree880_t2_b0_n92 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n83 chk_klMinTree880_t2_b0_n87 chk_klMinTree880_t2_b0_n91

private theorem chk_klMinTree880_t2_b0_c93 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 135 klMinTree880_t2_b0_c93 = true := rfl

private theorem chk_klMinTree880_t2_b0_c94 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 864 klMinTree880_t2_b0_c94 = true := rfl

private theorem chk_klMinTree880_t2_b0_c95 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1593 klMinTree880_t2_b0_c95 = true := rfl

private theorem chk_klMinTree880_t2_b0_n96 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 135 klMinTree880_t2_b0_n96 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c93 chk_klMinTree880_t2_b0_c94 chk_klMinTree880_t2_b0_c95

private theorem chk_klMinTree880_t2_b0_c97 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 378 klMinTree880_t2_b0_c97 = true := rfl

private theorem chk_klMinTree880_t2_b0_c98 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1107 klMinTree880_t2_b0_c98 = true := rfl

private theorem chk_klMinTree880_t2_b0_c99 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1836 klMinTree880_t2_b0_c99 = true := rfl

private theorem chk_klMinTree880_t2_b0_n100 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 378 klMinTree880_t2_b0_n100 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c97 chk_klMinTree880_t2_b0_c98 chk_klMinTree880_t2_b0_c99

private theorem chk_klMinTree880_t2_b0_c101 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 621 klMinTree880_t2_b0_c101 = true := rfl

private theorem chk_klMinTree880_t2_b0_c102 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1350 klMinTree880_t2_b0_c102 = true := rfl

private theorem chk_klMinTree880_t2_b0_c103 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2079 klMinTree880_t2_b0_c103 = true := rfl

private theorem chk_klMinTree880_t2_b0_n104 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 621 klMinTree880_t2_b0_n104 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c101 chk_klMinTree880_t2_b0_c102 chk_klMinTree880_t2_b0_c103

private theorem chk_klMinTree880_t2_b0_n105 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 135 klMinTree880_t2_b0_n105 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n96 chk_klMinTree880_t2_b0_n100 chk_klMinTree880_t2_b0_n104

private theorem chk_klMinTree880_t2_b0_c106 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 216 klMinTree880_t2_b0_c106 = true := rfl

private theorem chk_klMinTree880_t2_b0_c107 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 945 klMinTree880_t2_b0_c107 = true := rfl

private theorem chk_klMinTree880_t2_b0_c108 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1674 klMinTree880_t2_b0_c108 = true := rfl

private theorem chk_klMinTree880_t2_b0_n109 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 216 klMinTree880_t2_b0_n109 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c106 chk_klMinTree880_t2_b0_c107 chk_klMinTree880_t2_b0_c108

private theorem chk_klMinTree880_t2_b0_c110 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 459 klMinTree880_t2_b0_c110 = true := rfl

private theorem chk_klMinTree880_t2_b0_c111 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1188 klMinTree880_t2_b0_c111 = true := rfl

private theorem chk_klMinTree880_t2_b0_c112 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1917 klMinTree880_t2_b0_c112 = true := rfl

private theorem chk_klMinTree880_t2_b0_n113 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 459 klMinTree880_t2_b0_n113 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c110 chk_klMinTree880_t2_b0_c111 chk_klMinTree880_t2_b0_c112

private theorem chk_klMinTree880_t2_b0_c114 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 702 klMinTree880_t2_b0_c114 = true := rfl

private theorem chk_klMinTree880_t2_b0_c115 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1431 klMinTree880_t2_b0_c115 = true := rfl

private theorem chk_klMinTree880_t2_b0_c116 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2160 klMinTree880_t2_b0_c116 = true := rfl

private theorem chk_klMinTree880_t2_b0_n117 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 702 klMinTree880_t2_b0_n117 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c114 chk_klMinTree880_t2_b0_c115 chk_klMinTree880_t2_b0_c116

private theorem chk_klMinTree880_t2_b0_n118 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 216 klMinTree880_t2_b0_n118 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n109 chk_klMinTree880_t2_b0_n113 chk_klMinTree880_t2_b0_n117

private theorem chk_klMinTree880_t2_b0_n119 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 54 klMinTree880_t2_b0_n119 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n92 chk_klMinTree880_t2_b0_n105 chk_klMinTree880_t2_b0_n118

private theorem chk_klMinTree880_t2_p000 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 0 klMinTree880_t2_p000 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n39 chk_klMinTree880_t2_b0_n79 chk_klMinTree880_t2_b0_n119

private theorem chk_klMinTree880_t2_b0_c120 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 9 klMinTree880_t2_b0_c120 = true := rfl

private theorem chk_klMinTree880_t2_b0_c121 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 738 klMinTree880_t2_b0_c121 = true := rfl

private theorem chk_klMinTree880_t2_b0_c122 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1467 klMinTree880_t2_b0_c122 = true := rfl

private theorem chk_klMinTree880_t2_b0_n123 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 9 klMinTree880_t2_b0_n123 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c120 chk_klMinTree880_t2_b0_c121 chk_klMinTree880_t2_b0_c122

private theorem chk_klMinTree880_t2_b0_c124 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 252 klMinTree880_t2_b0_c124 = true := rfl

private theorem chk_klMinTree880_t2_b0_c125 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 981 klMinTree880_t2_b0_c125 = true := rfl

private theorem chk_klMinTree880_t2_b0_c126 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1710 klMinTree880_t2_b0_c126 = true := rfl

private theorem chk_klMinTree880_t2_b0_n127 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 252 klMinTree880_t2_b0_n127 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c124 chk_klMinTree880_t2_b0_c125 chk_klMinTree880_t2_b0_c126

private theorem chk_klMinTree880_t2_b0_c128 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 495 klMinTree880_t2_b0_c128 = true := rfl

private theorem chk_klMinTree880_t2_b0_c129 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1224 klMinTree880_t2_b0_c129 = true := rfl

private theorem chk_klMinTree880_t2_b0_c130 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1953 klMinTree880_t2_b0_c130 = true := rfl

private theorem chk_klMinTree880_t2_b0_n131 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 495 klMinTree880_t2_b0_n131 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c128 chk_klMinTree880_t2_b0_c129 chk_klMinTree880_t2_b0_c130

private theorem chk_klMinTree880_t2_b0_n132 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 9 klMinTree880_t2_b0_n132 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n123 chk_klMinTree880_t2_b0_n127 chk_klMinTree880_t2_b0_n131

private theorem chk_klMinTree880_t2_b0_c133 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 90 klMinTree880_t2_b0_c133 = true := rfl

private theorem chk_klMinTree880_t2_b0_c134 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 819 klMinTree880_t2_b0_c134 = true := rfl

private theorem chk_klMinTree880_t2_b0_c135 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1548 klMinTree880_t2_b0_c135 = true := rfl

private theorem chk_klMinTree880_t2_b0_n136 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 90 klMinTree880_t2_b0_n136 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c133 chk_klMinTree880_t2_b0_c134 chk_klMinTree880_t2_b0_c135

private theorem chk_klMinTree880_t2_b0_c137 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 333 klMinTree880_t2_b0_c137 = true := rfl

private theorem chk_klMinTree880_t2_b0_c138 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1062 klMinTree880_t2_b0_c138 = true := rfl

private theorem chk_klMinTree880_t2_b0_c139 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1791 klMinTree880_t2_b0_c139 = true := rfl

private theorem chk_klMinTree880_t2_b0_n140 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 333 klMinTree880_t2_b0_n140 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c137 chk_klMinTree880_t2_b0_c138 chk_klMinTree880_t2_b0_c139

private theorem chk_klMinTree880_t2_b0_c141 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 576 klMinTree880_t2_b0_c141 = true := rfl

private theorem chk_klMinTree880_t2_b0_c142 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1305 klMinTree880_t2_b0_c142 = true := rfl

private theorem chk_klMinTree880_t2_b0_c143 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2034 klMinTree880_t2_b0_c143 = true := rfl

private theorem chk_klMinTree880_t2_b0_n144 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 576 klMinTree880_t2_b0_n144 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c141 chk_klMinTree880_t2_b0_c142 chk_klMinTree880_t2_b0_c143

private theorem chk_klMinTree880_t2_b0_n145 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 90 klMinTree880_t2_b0_n145 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n136 chk_klMinTree880_t2_b0_n140 chk_klMinTree880_t2_b0_n144

private theorem chk_klMinTree880_t2_b0_c146 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 171 klMinTree880_t2_b0_c146 = true := rfl

private theorem chk_klMinTree880_t2_b0_c147 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 900 klMinTree880_t2_b0_c147 = true := rfl

private theorem chk_klMinTree880_t2_b0_c148 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1629 klMinTree880_t2_b0_c148 = true := rfl

private theorem chk_klMinTree880_t2_b0_n149 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 171 klMinTree880_t2_b0_n149 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c146 chk_klMinTree880_t2_b0_c147 chk_klMinTree880_t2_b0_c148

private theorem chk_klMinTree880_t2_b0_c150 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 414 klMinTree880_t2_b0_c150 = true := rfl

private theorem chk_klMinTree880_t2_b0_c151 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1143 klMinTree880_t2_b0_c151 = true := rfl

private theorem chk_klMinTree880_t2_b0_c152 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1872 klMinTree880_t2_b0_c152 = true := rfl

private theorem chk_klMinTree880_t2_b0_n153 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 414 klMinTree880_t2_b0_n153 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c150 chk_klMinTree880_t2_b0_c151 chk_klMinTree880_t2_b0_c152

private theorem chk_klMinTree880_t2_b0_c154 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 657 klMinTree880_t2_b0_c154 = true := rfl

private theorem chk_klMinTree880_t2_b0_c155 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1386 klMinTree880_t2_b0_c155 = true := rfl

private theorem chk_klMinTree880_t2_b0_c156 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2115 klMinTree880_t2_b0_c156 = true := rfl

private theorem chk_klMinTree880_t2_b0_n157 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 657 klMinTree880_t2_b0_n157 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c154 chk_klMinTree880_t2_b0_c155 chk_klMinTree880_t2_b0_c156

private theorem chk_klMinTree880_t2_b0_n158 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 171 klMinTree880_t2_b0_n158 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n149 chk_klMinTree880_t2_b0_n153 chk_klMinTree880_t2_b0_n157

private theorem chk_klMinTree880_t2_b0_n159 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 9 klMinTree880_t2_b0_n159 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n132 chk_klMinTree880_t2_b0_n145 chk_klMinTree880_t2_b0_n158

private theorem chk_klMinTree880_t2_b0_c160 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 36 klMinTree880_t2_b0_c160 = true := rfl

private theorem chk_klMinTree880_t2_b0_c161 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 765 klMinTree880_t2_b0_c161 = true := rfl

private theorem chk_klMinTree880_t2_b0_c162 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1494 klMinTree880_t2_b0_c162 = true := rfl

private theorem chk_klMinTree880_t2_b0_n163 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 36 klMinTree880_t2_b0_n163 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c160 chk_klMinTree880_t2_b0_c161 chk_klMinTree880_t2_b0_c162

private theorem chk_klMinTree880_t2_b0_c164 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 279 klMinTree880_t2_b0_c164 = true := rfl

private theorem chk_klMinTree880_t2_b0_c165 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1008 klMinTree880_t2_b0_c165 = true := rfl

private theorem chk_klMinTree880_t2_b0_c166 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1737 klMinTree880_t2_b0_c166 = true := rfl

private theorem chk_klMinTree880_t2_b0_n167 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 279 klMinTree880_t2_b0_n167 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c164 chk_klMinTree880_t2_b0_c165 chk_klMinTree880_t2_b0_c166

private theorem chk_klMinTree880_t2_b0_c168 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 522 klMinTree880_t2_b0_c168 = true := rfl

private theorem chk_klMinTree880_t2_b0_c169 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1251 klMinTree880_t2_b0_c169 = true := rfl

private theorem chk_klMinTree880_t2_b0_c170 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1980 klMinTree880_t2_b0_c170 = true := rfl

private theorem chk_klMinTree880_t2_b0_n171 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 522 klMinTree880_t2_b0_n171 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c168 chk_klMinTree880_t2_b0_c169 chk_klMinTree880_t2_b0_c170

private theorem chk_klMinTree880_t2_b0_n172 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 36 klMinTree880_t2_b0_n172 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n163 chk_klMinTree880_t2_b0_n167 chk_klMinTree880_t2_b0_n171

private theorem chk_klMinTree880_t2_b0_c173 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 117 klMinTree880_t2_b0_c173 = true := rfl

private theorem chk_klMinTree880_t2_b0_c174 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 846 klMinTree880_t2_b0_c174 = true := rfl

private theorem chk_klMinTree880_t2_b0_c175 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1575 klMinTree880_t2_b0_c175 = true := rfl

private theorem chk_klMinTree880_t2_b0_n176 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 117 klMinTree880_t2_b0_n176 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c173 chk_klMinTree880_t2_b0_c174 chk_klMinTree880_t2_b0_c175

private theorem chk_klMinTree880_t2_b0_c177 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 360 klMinTree880_t2_b0_c177 = true := rfl

private theorem chk_klMinTree880_t2_b0_c178 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1089 klMinTree880_t2_b0_c178 = true := rfl

private theorem chk_klMinTree880_t2_b0_c179 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1818 klMinTree880_t2_b0_c179 = true := rfl

private theorem chk_klMinTree880_t2_b0_n180 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 360 klMinTree880_t2_b0_n180 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c177 chk_klMinTree880_t2_b0_c178 chk_klMinTree880_t2_b0_c179

private theorem chk_klMinTree880_t2_b0_c181 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 603 klMinTree880_t2_b0_c181 = true := rfl

private theorem chk_klMinTree880_t2_b0_c182 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1332 klMinTree880_t2_b0_c182 = true := rfl

private theorem chk_klMinTree880_t2_b0_c183 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2061 klMinTree880_t2_b0_c183 = true := rfl

private theorem chk_klMinTree880_t2_b0_n184 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 603 klMinTree880_t2_b0_n184 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c181 chk_klMinTree880_t2_b0_c182 chk_klMinTree880_t2_b0_c183

private theorem chk_klMinTree880_t2_b0_n185 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 117 klMinTree880_t2_b0_n185 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n176 chk_klMinTree880_t2_b0_n180 chk_klMinTree880_t2_b0_n184

private theorem chk_klMinTree880_t2_b0_c186 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 198 klMinTree880_t2_b0_c186 = true := rfl

private theorem chk_klMinTree880_t2_b0_c187 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 927 klMinTree880_t2_b0_c187 = true := rfl

private theorem chk_klMinTree880_t2_b0_c188 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1656 klMinTree880_t2_b0_c188 = true := rfl

private theorem chk_klMinTree880_t2_b0_n189 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 198 klMinTree880_t2_b0_n189 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c186 chk_klMinTree880_t2_b0_c187 chk_klMinTree880_t2_b0_c188

private theorem chk_klMinTree880_t2_b0_c190 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 441 klMinTree880_t2_b0_c190 = true := rfl

private theorem chk_klMinTree880_t2_b0_c191 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1170 klMinTree880_t2_b0_c191 = true := rfl

private theorem chk_klMinTree880_t2_b0_c192 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1899 klMinTree880_t2_b0_c192 = true := rfl

private theorem chk_klMinTree880_t2_b0_n193 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 441 klMinTree880_t2_b0_n193 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c190 chk_klMinTree880_t2_b0_c191 chk_klMinTree880_t2_b0_c192

private theorem chk_klMinTree880_t2_b0_c194 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 684 klMinTree880_t2_b0_c194 = true := rfl

private theorem chk_klMinTree880_t2_b0_c195 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1413 klMinTree880_t2_b0_c195 = true := rfl

private theorem chk_klMinTree880_t2_b0_c196 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2142 klMinTree880_t2_b0_c196 = true := rfl

private theorem chk_klMinTree880_t2_b0_n197 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 684 klMinTree880_t2_b0_n197 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c194 chk_klMinTree880_t2_b0_c195 chk_klMinTree880_t2_b0_c196

private theorem chk_klMinTree880_t2_b0_n198 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 198 klMinTree880_t2_b0_n198 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n189 chk_klMinTree880_t2_b0_n193 chk_klMinTree880_t2_b0_n197

private theorem chk_klMinTree880_t2_b0_n199 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 36 klMinTree880_t2_b0_n199 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n172 chk_klMinTree880_t2_b0_n185 chk_klMinTree880_t2_b0_n198

private theorem chk_klMinTree880_t2_b0_c200 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 63 klMinTree880_t2_b0_c200 = true := rfl

private theorem chk_klMinTree880_t2_b0_c201 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 792 klMinTree880_t2_b0_c201 = true := rfl

private theorem chk_klMinTree880_t2_b0_c202 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1521 klMinTree880_t2_b0_c202 = true := rfl

private theorem chk_klMinTree880_t2_b0_n203 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 63 klMinTree880_t2_b0_n203 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c200 chk_klMinTree880_t2_b0_c201 chk_klMinTree880_t2_b0_c202

private theorem chk_klMinTree880_t2_b0_c204 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 306 klMinTree880_t2_b0_c204 = true := rfl

private theorem chk_klMinTree880_t2_b0_c205 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1035 klMinTree880_t2_b0_c205 = true := rfl

private theorem chk_klMinTree880_t2_b0_c206 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1764 klMinTree880_t2_b0_c206 = true := rfl

private theorem chk_klMinTree880_t2_b0_n207 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 306 klMinTree880_t2_b0_n207 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c204 chk_klMinTree880_t2_b0_c205 chk_klMinTree880_t2_b0_c206

private theorem chk_klMinTree880_t2_b0_c208 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 549 klMinTree880_t2_b0_c208 = true := rfl

private theorem chk_klMinTree880_t2_b0_c209 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1278 klMinTree880_t2_b0_c209 = true := rfl

private theorem chk_klMinTree880_t2_b0_c210 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2007 klMinTree880_t2_b0_c210 = true := rfl

private theorem chk_klMinTree880_t2_b0_n211 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 549 klMinTree880_t2_b0_n211 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c208 chk_klMinTree880_t2_b0_c209 chk_klMinTree880_t2_b0_c210

private theorem chk_klMinTree880_t2_b0_n212 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 63 klMinTree880_t2_b0_n212 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n203 chk_klMinTree880_t2_b0_n207 chk_klMinTree880_t2_b0_n211

private theorem chk_klMinTree880_t2_b0_c213 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 144 klMinTree880_t2_b0_c213 = true := rfl

private theorem chk_klMinTree880_t2_b0_c214 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 873 klMinTree880_t2_b0_c214 = true := rfl

private theorem chk_klMinTree880_t2_b0_c215 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1602 klMinTree880_t2_b0_c215 = true := rfl

private theorem chk_klMinTree880_t2_b0_n216 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 144 klMinTree880_t2_b0_n216 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c213 chk_klMinTree880_t2_b0_c214 chk_klMinTree880_t2_b0_c215

private theorem chk_klMinTree880_t2_b0_c217 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 387 klMinTree880_t2_b0_c217 = true := rfl

private theorem chk_klMinTree880_t2_b0_c218 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1116 klMinTree880_t2_b0_c218 = true := rfl

private theorem chk_klMinTree880_t2_b0_c219 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1845 klMinTree880_t2_b0_c219 = true := rfl

private theorem chk_klMinTree880_t2_b0_n220 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 387 klMinTree880_t2_b0_n220 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c217 chk_klMinTree880_t2_b0_c218 chk_klMinTree880_t2_b0_c219

private theorem chk_klMinTree880_t2_b0_c221 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 630 klMinTree880_t2_b0_c221 = true := rfl

private theorem chk_klMinTree880_t2_b0_c222 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1359 klMinTree880_t2_b0_c222 = true := rfl

private theorem chk_klMinTree880_t2_b0_c223 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2088 klMinTree880_t2_b0_c223 = true := rfl

private theorem chk_klMinTree880_t2_b0_n224 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 630 klMinTree880_t2_b0_n224 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c221 chk_klMinTree880_t2_b0_c222 chk_klMinTree880_t2_b0_c223

private theorem chk_klMinTree880_t2_b0_n225 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 144 klMinTree880_t2_b0_n225 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n216 chk_klMinTree880_t2_b0_n220 chk_klMinTree880_t2_b0_n224

private theorem chk_klMinTree880_t2_b0_c226 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 225 klMinTree880_t2_b0_c226 = true := rfl

private theorem chk_klMinTree880_t2_b0_c227 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 954 klMinTree880_t2_b0_c227 = true := rfl

private theorem chk_klMinTree880_t2_b0_c228 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1683 klMinTree880_t2_b0_c228 = true := rfl

private theorem chk_klMinTree880_t2_b0_n229 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 225 klMinTree880_t2_b0_n229 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c226 chk_klMinTree880_t2_b0_c227 chk_klMinTree880_t2_b0_c228

private theorem chk_klMinTree880_t2_b0_c230 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 468 klMinTree880_t2_b0_c230 = true := rfl

private theorem chk_klMinTree880_t2_b0_c231 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1197 klMinTree880_t2_b0_c231 = true := rfl

private theorem chk_klMinTree880_t2_b0_c232 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1926 klMinTree880_t2_b0_c232 = true := rfl

private theorem chk_klMinTree880_t2_b0_n233 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 468 klMinTree880_t2_b0_n233 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c230 chk_klMinTree880_t2_b0_c231 chk_klMinTree880_t2_b0_c232

private theorem chk_klMinTree880_t2_b0_c234 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 711 klMinTree880_t2_b0_c234 = true := rfl

private theorem chk_klMinTree880_t2_b0_c235 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1440 klMinTree880_t2_b0_c235 = true := rfl

private theorem chk_klMinTree880_t2_b0_c236 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3627 klMinTree880_t2_b0_c236 = true := rfl

private theorem chk_klMinTree880_t2_b0_c237 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5814 klMinTree880_t2_b0_c237 = true := rfl

private theorem chk_klMinTree880_t2_b0_n238 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1440 klMinTree880_t2_b0_n238 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c235 chk_klMinTree880_t2_b0_c236 chk_klMinTree880_t2_b0_c237

private theorem chk_klMinTree880_t2_b0_c239 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2169 klMinTree880_t2_b0_c239 = true := rfl

private theorem chk_klMinTree880_t2_b0_n240 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 711 klMinTree880_t2_b0_n240 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c234 chk_klMinTree880_t2_b0_n238 chk_klMinTree880_t2_b0_c239

private theorem chk_klMinTree880_t2_b0_n241 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 225 klMinTree880_t2_b0_n241 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n229 chk_klMinTree880_t2_b0_n233 chk_klMinTree880_t2_b0_n240

private theorem chk_klMinTree880_t2_b0_n242 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 63 klMinTree880_t2_b0_n242 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n212 chk_klMinTree880_t2_b0_n225 chk_klMinTree880_t2_b0_n241

private theorem chk_klMinTree880_t2_p001 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 9 klMinTree880_t2_p001 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n159 chk_klMinTree880_t2_b0_n199 chk_klMinTree880_t2_b0_n242

/-- Verified `klMinCheckSub2` certificate shard `TwoA` (`57,162` leaves). -/
theorem klMinTree880_checkTwoA :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 0 klMinTree880_t2_p000 = true ∧
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 9 klMinTree880_t2_p001 = true :=
  ⟨chk_klMinTree880_t2_p000, chk_klMinTree880_t2_p001⟩

end
