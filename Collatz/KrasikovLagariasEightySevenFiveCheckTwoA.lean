module

public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightySevenFiveTreeZero
public import Collatz.KrasikovLagariasEightySevenFiveTreeTwo

/-!
# Krasikov–Lagarias `γ = 7/8` (`0.875`) Check Shard `TwoA`

Kernel-verified `klMinCheckSub2` leaf-inequality shard covering `4` depth-3 subtrees
(`p000`, `p001`, `p002`, `p010`; `60,442` leaves) of `klMinTree875_t2`.
-/

@[expose] public section

private theorem chk_klMinTree875_t2_c0 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 0 klMinTree875_t2_c0 = true := rfl

private theorem chk_klMinTree875_t2_c1 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 243 klMinTree875_t2_c1 = true := rfl

private theorem chk_klMinTree875_t2_c2 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 486 klMinTree875_t2_c2 = true := rfl

private theorem chk_klMinTree875_t2_n3 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 0 klMinTree875_t2_n3 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c0 chk_klMinTree875_t2_c1 chk_klMinTree875_t2_c2

private theorem chk_klMinTree875_t2_c4 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 81 klMinTree875_t2_c4 = true := rfl

private theorem chk_klMinTree875_t2_c5 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 324 klMinTree875_t2_c5 = true := rfl

private theorem chk_klMinTree875_t2_c6 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 567 klMinTree875_t2_c6 = true := rfl

private theorem chk_klMinTree875_t2_n7 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 81 klMinTree875_t2_n7 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c4 chk_klMinTree875_t2_c5 chk_klMinTree875_t2_c6

private theorem chk_klMinTree875_t2_c8 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 162 klMinTree875_t2_c8 = true := rfl

private theorem chk_klMinTree875_t2_c9 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 405 klMinTree875_t2_c9 = true := rfl

private theorem chk_klMinTree875_t2_c10 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 648 klMinTree875_t2_c10 = true := rfl

private theorem chk_klMinTree875_t2_n11 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 162 klMinTree875_t2_n11 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c8 chk_klMinTree875_t2_c9 chk_klMinTree875_t2_c10

private theorem chk_klMinTree875_t2_n12 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 0 klMinTree875_t2_n12 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n3 chk_klMinTree875_t2_n7 chk_klMinTree875_t2_n11

private theorem chk_klMinTree875_t2_c13 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 27 klMinTree875_t2_c13 = true := rfl

private theorem chk_klMinTree875_t2_c14 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 270 klMinTree875_t2_c14 = true := rfl

private theorem chk_klMinTree875_t2_c15 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 513 klMinTree875_t2_c15 = true := rfl

private theorem chk_klMinTree875_t2_n16 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 27 klMinTree875_t2_n16 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c13 chk_klMinTree875_t2_c14 chk_klMinTree875_t2_c15

private theorem chk_klMinTree875_t2_c17 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 108 klMinTree875_t2_c17 = true := rfl

private theorem chk_klMinTree875_t2_c18 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 351 klMinTree875_t2_c18 = true := rfl

private theorem chk_klMinTree875_t2_c19 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 594 klMinTree875_t2_c19 = true := rfl

private theorem chk_klMinTree875_t2_c20 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1323 klMinTree875_t2_c20 = true := rfl

private theorem chk_klMinTree875_t2_c21 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2052 klMinTree875_t2_c21 = true := rfl

private theorem chk_klMinTree875_t2_n22 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 594 klMinTree875_t2_n22 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c19 chk_klMinTree875_t2_c20 chk_klMinTree875_t2_c21

private theorem chk_klMinTree875_t2_n23 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 108 klMinTree875_t2_n23 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c17 chk_klMinTree875_t2_c18 chk_klMinTree875_t2_n22

private theorem chk_klMinTree875_t2_c24 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 189 klMinTree875_t2_c24 = true := rfl

private theorem chk_klMinTree875_t2_c25 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 432 klMinTree875_t2_c25 = true := rfl

private theorem chk_klMinTree875_t2_c26 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 675 klMinTree875_t2_c26 = true := rfl

private theorem chk_klMinTree875_t2_n27 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 189 klMinTree875_t2_n27 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c24 chk_klMinTree875_t2_c25 chk_klMinTree875_t2_c26

private theorem chk_klMinTree875_t2_n28 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 27 klMinTree875_t2_n28 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n16 chk_klMinTree875_t2_n23 chk_klMinTree875_t2_n27

private theorem chk_klMinTree875_t2_c29 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 54 klMinTree875_t2_c29 = true := rfl

private theorem chk_klMinTree875_t2_c30 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 297 klMinTree875_t2_c30 = true := rfl

private theorem chk_klMinTree875_t2_c31 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1026 klMinTree875_t2_c31 = true := rfl

private theorem chk_klMinTree875_t2_c32 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1755 klMinTree875_t2_c32 = true := rfl

private theorem chk_klMinTree875_t2_n33 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 297 klMinTree875_t2_n33 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c30 chk_klMinTree875_t2_c31 chk_klMinTree875_t2_c32

private theorem chk_klMinTree875_t2_c34 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 540 klMinTree875_t2_c34 = true := rfl

private theorem chk_klMinTree875_t2_n35 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 54 klMinTree875_t2_n35 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c29 chk_klMinTree875_t2_n33 chk_klMinTree875_t2_c34

private theorem chk_klMinTree875_t2_c36 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 135 klMinTree875_t2_c36 = true := rfl

private theorem chk_klMinTree875_t2_c37 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 378 klMinTree875_t2_c37 = true := rfl

private theorem chk_klMinTree875_t2_c38 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 621 klMinTree875_t2_c38 = true := rfl

private theorem chk_klMinTree875_t2_n39 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 135 klMinTree875_t2_n39 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c36 chk_klMinTree875_t2_c37 chk_klMinTree875_t2_c38

private theorem chk_klMinTree875_t2_c40 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 216 klMinTree875_t2_c40 = true := rfl

private theorem chk_klMinTree875_t2_c41 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 459 klMinTree875_t2_c41 = true := rfl

private theorem chk_klMinTree875_t2_c42 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 702 klMinTree875_t2_c42 = true := rfl

private theorem chk_klMinTree875_t2_n43 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 216 klMinTree875_t2_n43 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c40 chk_klMinTree875_t2_c41 chk_klMinTree875_t2_c42

private theorem chk_klMinTree875_t2_n44 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 54 klMinTree875_t2_n44 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n35 chk_klMinTree875_t2_n39 chk_klMinTree875_t2_n43

private theorem chk_klMinTree875_t2_p000 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 0 klMinTree875_t2_p000 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n12 chk_klMinTree875_t2_n28 chk_klMinTree875_t2_n44

private theorem chk_klMinTree875_t2_c45 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 9 klMinTree875_t2_c45 = true := rfl

private theorem chk_klMinTree875_t2_c46 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 252 klMinTree875_t2_c46 = true := rfl

private theorem chk_klMinTree875_t2_c47 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 495 klMinTree875_t2_c47 = true := rfl

private theorem chk_klMinTree875_t2_n48 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 9 klMinTree875_t2_n48 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c45 chk_klMinTree875_t2_c46 chk_klMinTree875_t2_c47

private theorem chk_klMinTree875_t2_c49 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 90 klMinTree875_t2_c49 = true := rfl

private theorem chk_klMinTree875_t2_c50 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 333 klMinTree875_t2_c50 = true := rfl

private theorem chk_klMinTree875_t2_c51 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 576 klMinTree875_t2_c51 = true := rfl

private theorem chk_klMinTree875_t2_n52 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 90 klMinTree875_t2_n52 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c49 chk_klMinTree875_t2_c50 chk_klMinTree875_t2_c51

private theorem chk_klMinTree875_t2_c53 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 171 klMinTree875_t2_c53 = true := rfl

private theorem chk_klMinTree875_t2_c54 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 414 klMinTree875_t2_c54 = true := rfl

private theorem chk_klMinTree875_t2_c55 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1143 klMinTree875_t2_c55 = true := rfl

private theorem chk_klMinTree875_t2_c56 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1872 klMinTree875_t2_c56 = true := rfl

private theorem chk_klMinTree875_t2_n57 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 414 klMinTree875_t2_n57 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c54 chk_klMinTree875_t2_c55 chk_klMinTree875_t2_c56

private theorem chk_klMinTree875_t2_c58 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 657 klMinTree875_t2_c58 = true := rfl

private theorem chk_klMinTree875_t2_n59 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 171 klMinTree875_t2_n59 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c53 chk_klMinTree875_t2_n57 chk_klMinTree875_t2_c58

private theorem chk_klMinTree875_t2_n60 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 9 klMinTree875_t2_n60 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n48 chk_klMinTree875_t2_n52 chk_klMinTree875_t2_n59

private theorem chk_klMinTree875_t2_c61 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 36 klMinTree875_t2_c61 = true := rfl

private theorem chk_klMinTree875_t2_c62 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 279 klMinTree875_t2_c62 = true := rfl

private theorem chk_klMinTree875_t2_c63 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 522 klMinTree875_t2_c63 = true := rfl

private theorem chk_klMinTree875_t2_n64 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 36 klMinTree875_t2_n64 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c61 chk_klMinTree875_t2_c62 chk_klMinTree875_t2_c63

private theorem chk_klMinTree875_t2_c65 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 117 klMinTree875_t2_c65 = true := rfl

private theorem chk_klMinTree875_t2_c66 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 360 klMinTree875_t2_c66 = true := rfl

private theorem chk_klMinTree875_t2_c67 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 603 klMinTree875_t2_c67 = true := rfl

private theorem chk_klMinTree875_t2_n68 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 117 klMinTree875_t2_n68 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c65 chk_klMinTree875_t2_c66 chk_klMinTree875_t2_c67

private theorem chk_klMinTree875_t2_c69 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 198 klMinTree875_t2_c69 = true := rfl

private theorem chk_klMinTree875_t2_c70 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 441 klMinTree875_t2_c70 = true := rfl

private theorem chk_klMinTree875_t2_c71 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 684 klMinTree875_t2_c71 = true := rfl

private theorem chk_klMinTree875_t2_n72 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 198 klMinTree875_t2_n72 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c69 chk_klMinTree875_t2_c70 chk_klMinTree875_t2_c71

private theorem chk_klMinTree875_t2_n73 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 36 klMinTree875_t2_n73 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n64 chk_klMinTree875_t2_n68 chk_klMinTree875_t2_n72

private theorem chk_klMinTree875_t2_c74 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 63 klMinTree875_t2_c74 = true := rfl

private theorem chk_klMinTree875_t2_c75 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 306 klMinTree875_t2_c75 = true := rfl

private theorem chk_klMinTree875_t2_c76 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 549 klMinTree875_t2_c76 = true := rfl

private theorem chk_klMinTree875_t2_n77 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 63 klMinTree875_t2_n77 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c74 chk_klMinTree875_t2_c75 chk_klMinTree875_t2_c76

private theorem chk_klMinTree875_t2_c78 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 144 klMinTree875_t2_c78 = true := rfl

private theorem chk_klMinTree875_t2_c79 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 387 klMinTree875_t2_c79 = true := rfl

private theorem chk_klMinTree875_t2_c80 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 630 klMinTree875_t2_c80 = true := rfl

private theorem chk_klMinTree875_t2_n81 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 144 klMinTree875_t2_n81 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c78 chk_klMinTree875_t2_c79 chk_klMinTree875_t2_c80

private theorem chk_klMinTree875_t2_c82 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 225 klMinTree875_t2_c82 = true := rfl

private theorem chk_klMinTree875_t2_c83 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 468 klMinTree875_t2_c83 = true := rfl

private theorem chk_klMinTree875_t2_c84 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 711 klMinTree875_t2_c84 = true := rfl

private theorem chk_klMinTree875_t2_n85 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 225 klMinTree875_t2_n85 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c82 chk_klMinTree875_t2_c83 chk_klMinTree875_t2_c84

private theorem chk_klMinTree875_t2_n86 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 63 klMinTree875_t2_n86 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n77 chk_klMinTree875_t2_n81 chk_klMinTree875_t2_n85

private theorem chk_klMinTree875_t2_p001 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 9 klMinTree875_t2_p001 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n60 chk_klMinTree875_t2_n73 chk_klMinTree875_t2_n86

private theorem chk_klMinTree875_t2_c87 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 18 klMinTree875_t2_c87 = true := rfl

private theorem chk_klMinTree875_t2_c88 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 747 klMinTree875_t2_c88 = true := rfl

private theorem chk_klMinTree875_t2_c89 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1476 klMinTree875_t2_c89 = true := rfl

private theorem chk_klMinTree875_t2_n90 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 18 klMinTree875_t2_n90 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c87 chk_klMinTree875_t2_c88 chk_klMinTree875_t2_c89

private theorem chk_klMinTree875_t2_c91 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 261 klMinTree875_t2_c91 = true := rfl

private theorem chk_klMinTree875_t2_c92 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 504 klMinTree875_t2_c92 = true := rfl

private theorem chk_klMinTree875_t2_c93 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1233 klMinTree875_t2_c93 = true := rfl

private theorem chk_klMinTree875_t2_c94 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1962 klMinTree875_t2_c94 = true := rfl

private theorem chk_klMinTree875_t2_n95 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 504 klMinTree875_t2_n95 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c92 chk_klMinTree875_t2_c93 chk_klMinTree875_t2_c94

private theorem chk_klMinTree875_t2_n96 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 18 klMinTree875_t2_n96 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n90 chk_klMinTree875_t2_c91 chk_klMinTree875_t2_n95

private theorem chk_klMinTree875_t2_c97 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 99 klMinTree875_t2_c97 = true := rfl

private theorem chk_klMinTree875_t2_c98 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 342 klMinTree875_t2_c98 = true := rfl

private theorem chk_klMinTree875_t2_c99 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 585 klMinTree875_t2_c99 = true := rfl

private theorem chk_klMinTree875_t2_n100 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 99 klMinTree875_t2_n100 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c97 chk_klMinTree875_t2_c98 chk_klMinTree875_t2_c99

private theorem chk_klMinTree875_t2_c101 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 180 klMinTree875_t2_c101 = true := rfl

private theorem chk_klMinTree875_t2_c102 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 423 klMinTree875_t2_c102 = true := rfl

private theorem chk_klMinTree875_t2_c103 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 666 klMinTree875_t2_c103 = true := rfl

private theorem chk_klMinTree875_t2_n104 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 180 klMinTree875_t2_n104 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c101 chk_klMinTree875_t2_c102 chk_klMinTree875_t2_c103

private theorem chk_klMinTree875_t2_n105 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 18 klMinTree875_t2_n105 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n96 chk_klMinTree875_t2_n100 chk_klMinTree875_t2_n104

private theorem chk_klMinTree875_t2_c106 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 45 klMinTree875_t2_c106 = true := rfl

private theorem chk_klMinTree875_t2_c107 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 288 klMinTree875_t2_c107 = true := rfl

private theorem chk_klMinTree875_t2_c108 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 531 klMinTree875_t2_c108 = true := rfl

private theorem chk_klMinTree875_t2_n109 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 45 klMinTree875_t2_n109 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c106 chk_klMinTree875_t2_c107 chk_klMinTree875_t2_c108

private theorem chk_klMinTree875_t2_c110 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 126 klMinTree875_t2_c110 = true := rfl

private theorem chk_klMinTree875_t2_c111 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 369 klMinTree875_t2_c111 = true := rfl

private theorem chk_klMinTree875_t2_c112 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 612 klMinTree875_t2_c112 = true := rfl

private theorem chk_klMinTree875_t2_n113 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 126 klMinTree875_t2_n113 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c110 chk_klMinTree875_t2_c111 chk_klMinTree875_t2_c112

private theorem chk_klMinTree875_t2_c114 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 207 klMinTree875_t2_c114 = true := rfl

private theorem chk_klMinTree875_t2_c115 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 450 klMinTree875_t2_c115 = true := rfl

private theorem chk_klMinTree875_t2_c116 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 693 klMinTree875_t2_c116 = true := rfl

private theorem chk_klMinTree875_t2_n117 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 207 klMinTree875_t2_n117 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c114 chk_klMinTree875_t2_c115 chk_klMinTree875_t2_c116

private theorem chk_klMinTree875_t2_n118 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 45 klMinTree875_t2_n118 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n109 chk_klMinTree875_t2_n113 chk_klMinTree875_t2_n117

private theorem chk_klMinTree875_t2_c119 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 72 klMinTree875_t2_c119 = true := rfl

private theorem chk_klMinTree875_t2_c120 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 315 klMinTree875_t2_c120 = true := rfl

private theorem chk_klMinTree875_t2_c121 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 558 klMinTree875_t2_c121 = true := rfl

private theorem chk_klMinTree875_t2_n122 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 72 klMinTree875_t2_n122 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c119 chk_klMinTree875_t2_c120 chk_klMinTree875_t2_c121

private theorem chk_klMinTree875_t2_c123 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 153 klMinTree875_t2_c123 = true := rfl

private theorem chk_klMinTree875_t2_c124 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 396 klMinTree875_t2_c124 = true := rfl

private theorem chk_klMinTree875_t2_c125 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1125 klMinTree875_t2_c125 = true := rfl

private theorem chk_klMinTree875_t2_c126 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1854 klMinTree875_t2_c126 = true := rfl

private theorem chk_klMinTree875_t2_n127 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 396 klMinTree875_t2_n127 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c124 chk_klMinTree875_t2_c125 chk_klMinTree875_t2_c126

private theorem chk_klMinTree875_t2_c128 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 639 klMinTree875_t2_c128 = true := rfl

private theorem chk_klMinTree875_t2_n129 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 153 klMinTree875_t2_n129 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c123 chk_klMinTree875_t2_n127 chk_klMinTree875_t2_c128

private theorem chk_klMinTree875_t2_c130 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 234 klMinTree875_t2_c130 = true := rfl

private theorem chk_klMinTree875_t2_c131 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 477 klMinTree875_t2_c131 = true := rfl

private theorem chk_klMinTree875_t2_c132 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 720 klMinTree875_t2_c132 = true := rfl

private theorem chk_klMinTree875_t2_n133 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 234 klMinTree875_t2_n133 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c130 chk_klMinTree875_t2_c131 chk_klMinTree875_t2_c132

private theorem chk_klMinTree875_t2_n134 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 72 klMinTree875_t2_n134 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n122 chk_klMinTree875_t2_n129 chk_klMinTree875_t2_n133

private theorem chk_klMinTree875_t2_p002 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 18 klMinTree875_t2_p002 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n105 chk_klMinTree875_t2_n118 chk_klMinTree875_t2_n134

private theorem chk_klMinTree875_t2_c135 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 3 klMinTree875_t2_c135 = true := rfl

private theorem chk_klMinTree875_t2_c136 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 246 klMinTree875_t2_c136 = true := rfl

private theorem chk_klMinTree875_t2_c137 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 489 klMinTree875_t2_c137 = true := rfl

private theorem chk_klMinTree875_t2_n138 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 3 klMinTree875_t2_n138 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c135 chk_klMinTree875_t2_c136 chk_klMinTree875_t2_c137

private theorem chk_klMinTree875_t2_c139 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 84 klMinTree875_t2_c139 = true := rfl

private theorem chk_klMinTree875_t2_c140 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 327 klMinTree875_t2_c140 = true := rfl

private theorem chk_klMinTree875_t2_c141 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 570 klMinTree875_t2_c141 = true := rfl

private theorem chk_klMinTree875_t2_n142 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 84 klMinTree875_t2_n142 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c139 chk_klMinTree875_t2_c140 chk_klMinTree875_t2_c141

private theorem chk_klMinTree875_t2_c143 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 165 klMinTree875_t2_c143 = true := rfl

private theorem chk_klMinTree875_t2_c144 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 408 klMinTree875_t2_c144 = true := rfl

private theorem chk_klMinTree875_t2_c145 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 651 klMinTree875_t2_c145 = true := rfl

private theorem chk_klMinTree875_t2_n146 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 165 klMinTree875_t2_n146 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c143 chk_klMinTree875_t2_c144 chk_klMinTree875_t2_c145

private theorem chk_klMinTree875_t2_n147 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 3 klMinTree875_t2_n147 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n138 chk_klMinTree875_t2_n142 chk_klMinTree875_t2_n146

private theorem chk_klMinTree875_t2_c148 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 30 klMinTree875_t2_c148 = true := rfl

private theorem chk_klMinTree875_t2_c149 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 273 klMinTree875_t2_c149 = true := rfl

private theorem chk_klMinTree875_t2_c150 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 516 klMinTree875_t2_c150 = true := rfl

private theorem chk_klMinTree875_t2_n151 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 30 klMinTree875_t2_n151 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c148 chk_klMinTree875_t2_c149 chk_klMinTree875_t2_c150

private theorem chk_klMinTree875_t2_c152 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 111 klMinTree875_t2_c152 = true := rfl

private theorem chk_klMinTree875_t2_c153 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 354 klMinTree875_t2_c153 = true := rfl

private theorem chk_klMinTree875_t2_c154 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 597 klMinTree875_t2_c154 = true := rfl

private theorem chk_klMinTree875_t2_n155 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 111 klMinTree875_t2_n155 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c152 chk_klMinTree875_t2_c153 chk_klMinTree875_t2_c154

private theorem chk_klMinTree875_t2_c156 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 192 klMinTree875_t2_c156 = true := rfl

private theorem chk_klMinTree875_t2_c157 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 435 klMinTree875_t2_c157 = true := rfl

private theorem chk_klMinTree875_t2_c158 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 678 klMinTree875_t2_c158 = true := rfl

private theorem chk_klMinTree875_t2_n159 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 192 klMinTree875_t2_n159 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c156 chk_klMinTree875_t2_c157 chk_klMinTree875_t2_c158

private theorem chk_klMinTree875_t2_n160 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 30 klMinTree875_t2_n160 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n151 chk_klMinTree875_t2_n155 chk_klMinTree875_t2_n159

private theorem chk_klMinTree875_t2_c161 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 57 klMinTree875_t2_c161 = true := rfl

private theorem chk_klMinTree875_t2_c162 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 300 klMinTree875_t2_c162 = true := rfl

private theorem chk_klMinTree875_t2_c163 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 543 klMinTree875_t2_c163 = true := rfl

private theorem chk_klMinTree875_t2_n164 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 57 klMinTree875_t2_n164 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c161 chk_klMinTree875_t2_c162 chk_klMinTree875_t2_c163

private theorem chk_klMinTree875_t2_c165 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 138 klMinTree875_t2_c165 = true := rfl

private theorem chk_klMinTree875_t2_c166 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 381 klMinTree875_t2_c166 = true := rfl

private theorem chk_klMinTree875_t2_c167 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 624 klMinTree875_t2_c167 = true := rfl

private theorem chk_klMinTree875_t2_n168 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 138 klMinTree875_t2_n168 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c165 chk_klMinTree875_t2_c166 chk_klMinTree875_t2_c167

private theorem chk_klMinTree875_t2_c169 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 219 klMinTree875_t2_c169 = true := rfl

private theorem chk_klMinTree875_t2_c170 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 462 klMinTree875_t2_c170 = true := rfl

private theorem chk_klMinTree875_t2_c171 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1191 klMinTree875_t2_c171 = true := rfl

private theorem chk_klMinTree875_t2_c172 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1920 klMinTree875_t2_c172 = true := rfl

private theorem chk_klMinTree875_t2_n173 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 462 klMinTree875_t2_n173 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c170 chk_klMinTree875_t2_c171 chk_klMinTree875_t2_c172

private theorem chk_klMinTree875_t2_c174 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 705 klMinTree875_t2_c174 = true := rfl

private theorem chk_klMinTree875_t2_n175 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 219 klMinTree875_t2_n175 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c169 chk_klMinTree875_t2_n173 chk_klMinTree875_t2_c174

private theorem chk_klMinTree875_t2_n176 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 57 klMinTree875_t2_n176 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n164 chk_klMinTree875_t2_n168 chk_klMinTree875_t2_n175

private theorem chk_klMinTree875_t2_p010 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 3 klMinTree875_t2_p010 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n147 chk_klMinTree875_t2_n160 chk_klMinTree875_t2_n176

/-- Verified `klMinCheckSub2` certificate shard `TwoA` (`60,442` leaves). -/
theorem klMinTree875_checkTwoA :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 0 klMinTree875_t2_p000 = true ∧
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 9 klMinTree875_t2_p001 = true ∧
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 18 klMinTree875_t2_p002 = true ∧
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 3 klMinTree875_t2_p010 = true :=
  ⟨chk_klMinTree875_t2_p000, chk_klMinTree875_t2_p001, chk_klMinTree875_t2_p002, chk_klMinTree875_t2_p010⟩

end
