module

public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightySevenFiveTreeZero
public import Collatz.KrasikovLagariasEightySevenFiveTreeTwo

/-!
# Krasikov–Lagarias `γ = 7/8` (`0.875`) Check Shard `ZeroA`

Kernel-verified `klMinCheckSub0` leaf-inequality shard covering `4` depth-3 subtrees
(`p000`, `p001`, `p002`, `p010`; `67,184` leaves) of `klMinTree875_t0`.
-/

@[expose] public section

private theorem chk_klMinTree875_t0_c0 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 0 klMinTree875_t0_c0 = true := rfl

private theorem chk_klMinTree875_t0_c1 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 243 klMinTree875_t0_c1 = true := rfl

private theorem chk_klMinTree875_t0_c2 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 486 klMinTree875_t0_c2 = true := rfl

private theorem chk_klMinTree875_t0_n3 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 0 klMinTree875_t0_n3 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c0 chk_klMinTree875_t0_c1 chk_klMinTree875_t0_c2

private theorem chk_klMinTree875_t0_c4 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 81 klMinTree875_t0_c4 = true := rfl

private theorem chk_klMinTree875_t0_c5 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 324 klMinTree875_t0_c5 = true := rfl

private theorem chk_klMinTree875_t0_c6 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 567 klMinTree875_t0_c6 = true := rfl

private theorem chk_klMinTree875_t0_n7 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 81 klMinTree875_t0_n7 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c4 chk_klMinTree875_t0_c5 chk_klMinTree875_t0_c6

private theorem chk_klMinTree875_t0_c8 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 162 klMinTree875_t0_c8 = true := rfl

private theorem chk_klMinTree875_t0_c9 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 405 klMinTree875_t0_c9 = true := rfl

private theorem chk_klMinTree875_t0_c10 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 648 klMinTree875_t0_c10 = true := rfl

private theorem chk_klMinTree875_t0_n11 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 162 klMinTree875_t0_n11 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c8 chk_klMinTree875_t0_c9 chk_klMinTree875_t0_c10

private theorem chk_klMinTree875_t0_n12 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 0 klMinTree875_t0_n12 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n3 chk_klMinTree875_t0_n7 chk_klMinTree875_t0_n11

private theorem chk_klMinTree875_t0_c13 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 27 klMinTree875_t0_c13 = true := rfl

private theorem chk_klMinTree875_t0_c14 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 270 klMinTree875_t0_c14 = true := rfl

private theorem chk_klMinTree875_t0_c15 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 513 klMinTree875_t0_c15 = true := rfl

private theorem chk_klMinTree875_t0_c16 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1242 klMinTree875_t0_c16 = true := rfl

private theorem chk_klMinTree875_t0_c17 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1971 klMinTree875_t0_c17 = true := rfl

private theorem chk_klMinTree875_t0_n18 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 513 klMinTree875_t0_n18 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c15 chk_klMinTree875_t0_c16 chk_klMinTree875_t0_c17

private theorem chk_klMinTree875_t0_n19 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 27 klMinTree875_t0_n19 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c13 chk_klMinTree875_t0_c14 chk_klMinTree875_t0_n18

private theorem chk_klMinTree875_t0_c20 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 108 klMinTree875_t0_c20 = true := rfl

private theorem chk_klMinTree875_t0_c21 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 351 klMinTree875_t0_c21 = true := rfl

private theorem chk_klMinTree875_t0_c22 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 594 klMinTree875_t0_c22 = true := rfl

private theorem chk_klMinTree875_t0_n23 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 108 klMinTree875_t0_n23 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c20 chk_klMinTree875_t0_c21 chk_klMinTree875_t0_c22

private theorem chk_klMinTree875_t0_c24 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 189 klMinTree875_t0_c24 = true := rfl

private theorem chk_klMinTree875_t0_c25 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 432 klMinTree875_t0_c25 = true := rfl

private theorem chk_klMinTree875_t0_c26 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 675 klMinTree875_t0_c26 = true := rfl

private theorem chk_klMinTree875_t0_n27 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 189 klMinTree875_t0_n27 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c24 chk_klMinTree875_t0_c25 chk_klMinTree875_t0_c26

private theorem chk_klMinTree875_t0_n28 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 27 klMinTree875_t0_n28 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n19 chk_klMinTree875_t0_n23 chk_klMinTree875_t0_n27

private theorem chk_klMinTree875_t0_c29 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 54 klMinTree875_t0_c29 = true := rfl

private theorem chk_klMinTree875_t0_c30 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 783 klMinTree875_t0_c30 = true := rfl

private theorem chk_klMinTree875_t0_c31 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1512 klMinTree875_t0_c31 = true := rfl

private theorem chk_klMinTree875_t0_n32 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 54 klMinTree875_t0_n32 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c29 chk_klMinTree875_t0_c30 chk_klMinTree875_t0_c31

private theorem chk_klMinTree875_t0_c33 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 297 klMinTree875_t0_c33 = true := rfl

private theorem chk_klMinTree875_t0_c34 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 540 klMinTree875_t0_c34 = true := rfl

private theorem chk_klMinTree875_t0_n35 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 54 klMinTree875_t0_n35 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n32 chk_klMinTree875_t0_c33 chk_klMinTree875_t0_c34

private theorem chk_klMinTree875_t0_c36 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 135 klMinTree875_t0_c36 = true := rfl

private theorem chk_klMinTree875_t0_c37 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 378 klMinTree875_t0_c37 = true := rfl

private theorem chk_klMinTree875_t0_c38 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 621 klMinTree875_t0_c38 = true := rfl

private theorem chk_klMinTree875_t0_n39 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 135 klMinTree875_t0_n39 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c36 chk_klMinTree875_t0_c37 chk_klMinTree875_t0_c38

private theorem chk_klMinTree875_t0_c40 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 216 klMinTree875_t0_c40 = true := rfl

private theorem chk_klMinTree875_t0_c41 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 459 klMinTree875_t0_c41 = true := rfl

private theorem chk_klMinTree875_t0_c42 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 702 klMinTree875_t0_c42 = true := rfl

private theorem chk_klMinTree875_t0_n43 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 216 klMinTree875_t0_n43 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c40 chk_klMinTree875_t0_c41 chk_klMinTree875_t0_c42

private theorem chk_klMinTree875_t0_n44 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 54 klMinTree875_t0_n44 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n35 chk_klMinTree875_t0_n39 chk_klMinTree875_t0_n43

private theorem chk_klMinTree875_t0_p000 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 0 klMinTree875_t0_p000 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n12 chk_klMinTree875_t0_n28 chk_klMinTree875_t0_n44

private theorem chk_klMinTree875_t0_c45 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 9 klMinTree875_t0_c45 = true := rfl

private theorem chk_klMinTree875_t0_c46 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 252 klMinTree875_t0_c46 = true := rfl

private theorem chk_klMinTree875_t0_c47 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 495 klMinTree875_t0_c47 = true := rfl

private theorem chk_klMinTree875_t0_n48 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 9 klMinTree875_t0_n48 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c45 chk_klMinTree875_t0_c46 chk_klMinTree875_t0_c47

private theorem chk_klMinTree875_t0_c49 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 90 klMinTree875_t0_c49 = true := rfl

private theorem chk_klMinTree875_t0_c50 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 333 klMinTree875_t0_c50 = true := rfl

private theorem chk_klMinTree875_t0_c51 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 576 klMinTree875_t0_c51 = true := rfl

private theorem chk_klMinTree875_t0_c52 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1305 klMinTree875_t0_c52 = true := rfl

private theorem chk_klMinTree875_t0_c53 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 2034 klMinTree875_t0_c53 = true := rfl

private theorem chk_klMinTree875_t0_n54 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 576 klMinTree875_t0_n54 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c51 chk_klMinTree875_t0_c52 chk_klMinTree875_t0_c53

private theorem chk_klMinTree875_t0_n55 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 90 klMinTree875_t0_n55 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c49 chk_klMinTree875_t0_c50 chk_klMinTree875_t0_n54

private theorem chk_klMinTree875_t0_c56 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 171 klMinTree875_t0_c56 = true := rfl

private theorem chk_klMinTree875_t0_c57 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 414 klMinTree875_t0_c57 = true := rfl

private theorem chk_klMinTree875_t0_c58 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 657 klMinTree875_t0_c58 = true := rfl

private theorem chk_klMinTree875_t0_n59 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 171 klMinTree875_t0_n59 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c56 chk_klMinTree875_t0_c57 chk_klMinTree875_t0_c58

private theorem chk_klMinTree875_t0_n60 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 9 klMinTree875_t0_n60 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n48 chk_klMinTree875_t0_n55 chk_klMinTree875_t0_n59

private theorem chk_klMinTree875_t0_c61 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 36 klMinTree875_t0_c61 = true := rfl

private theorem chk_klMinTree875_t0_c62 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 279 klMinTree875_t0_c62 = true := rfl

private theorem chk_klMinTree875_t0_c63 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1008 klMinTree875_t0_c63 = true := rfl

private theorem chk_klMinTree875_t0_c64 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1737 klMinTree875_t0_c64 = true := rfl

private theorem chk_klMinTree875_t0_n65 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 279 klMinTree875_t0_n65 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c62 chk_klMinTree875_t0_c63 chk_klMinTree875_t0_c64

private theorem chk_klMinTree875_t0_c66 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 522 klMinTree875_t0_c66 = true := rfl

private theorem chk_klMinTree875_t0_n67 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 36 klMinTree875_t0_n67 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c61 chk_klMinTree875_t0_n65 chk_klMinTree875_t0_c66

private theorem chk_klMinTree875_t0_c68 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 117 klMinTree875_t0_c68 = true := rfl

private theorem chk_klMinTree875_t0_c69 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 360 klMinTree875_t0_c69 = true := rfl

private theorem chk_klMinTree875_t0_c70 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 603 klMinTree875_t0_c70 = true := rfl

private theorem chk_klMinTree875_t0_n71 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 117 klMinTree875_t0_n71 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c68 chk_klMinTree875_t0_c69 chk_klMinTree875_t0_c70

private theorem chk_klMinTree875_t0_c72 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 198 klMinTree875_t0_c72 = true := rfl

private theorem chk_klMinTree875_t0_c73 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 441 klMinTree875_t0_c73 = true := rfl

private theorem chk_klMinTree875_t0_c74 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 684 klMinTree875_t0_c74 = true := rfl

private theorem chk_klMinTree875_t0_n75 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 198 klMinTree875_t0_n75 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c72 chk_klMinTree875_t0_c73 chk_klMinTree875_t0_c74

private theorem chk_klMinTree875_t0_n76 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 36 klMinTree875_t0_n76 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n67 chk_klMinTree875_t0_n71 chk_klMinTree875_t0_n75

private theorem chk_klMinTree875_t0_c77 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 63 klMinTree875_t0_c77 = true := rfl

private theorem chk_klMinTree875_t0_c78 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 306 klMinTree875_t0_c78 = true := rfl

private theorem chk_klMinTree875_t0_c79 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 549 klMinTree875_t0_c79 = true := rfl

private theorem chk_klMinTree875_t0_n80 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 63 klMinTree875_t0_n80 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c77 chk_klMinTree875_t0_c78 chk_klMinTree875_t0_c79

private theorem chk_klMinTree875_t0_c81 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 144 klMinTree875_t0_c81 = true := rfl

private theorem chk_klMinTree875_t0_c82 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 387 klMinTree875_t0_c82 = true := rfl

private theorem chk_klMinTree875_t0_c83 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 630 klMinTree875_t0_c83 = true := rfl

private theorem chk_klMinTree875_t0_n84 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 144 klMinTree875_t0_n84 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c81 chk_klMinTree875_t0_c82 chk_klMinTree875_t0_c83

private theorem chk_klMinTree875_t0_c85 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 225 klMinTree875_t0_c85 = true := rfl

private theorem chk_klMinTree875_t0_c86 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 468 klMinTree875_t0_c86 = true := rfl

private theorem chk_klMinTree875_t0_c87 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 711 klMinTree875_t0_c87 = true := rfl

private theorem chk_klMinTree875_t0_n88 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 225 klMinTree875_t0_n88 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c85 chk_klMinTree875_t0_c86 chk_klMinTree875_t0_c87

private theorem chk_klMinTree875_t0_n89 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 63 klMinTree875_t0_n89 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n80 chk_klMinTree875_t0_n84 chk_klMinTree875_t0_n88

private theorem chk_klMinTree875_t0_p001 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 9 klMinTree875_t0_p001 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n60 chk_klMinTree875_t0_n76 chk_klMinTree875_t0_n89

private theorem chk_klMinTree875_t0_c90 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 18 klMinTree875_t0_c90 = true := rfl

private theorem chk_klMinTree875_t0_c91 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 747 klMinTree875_t0_c91 = true := rfl

private theorem chk_klMinTree875_t0_c92 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1476 klMinTree875_t0_c92 = true := rfl

private theorem chk_klMinTree875_t0_n93 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 18 klMinTree875_t0_n93 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c90 chk_klMinTree875_t0_c91 chk_klMinTree875_t0_c92

private theorem chk_klMinTree875_t0_c94 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 261 klMinTree875_t0_c94 = true := rfl

private theorem chk_klMinTree875_t0_c95 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 504 klMinTree875_t0_c95 = true := rfl

private theorem chk_klMinTree875_t0_n96 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 18 klMinTree875_t0_n96 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n93 chk_klMinTree875_t0_c94 chk_klMinTree875_t0_c95

private theorem chk_klMinTree875_t0_c97 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 99 klMinTree875_t0_c97 = true := rfl

private theorem chk_klMinTree875_t0_c98 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 828 klMinTree875_t0_c98 = true := rfl

private theorem chk_klMinTree875_t0_c99 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1557 klMinTree875_t0_c99 = true := rfl

private theorem chk_klMinTree875_t0_n100 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 99 klMinTree875_t0_n100 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c97 chk_klMinTree875_t0_c98 chk_klMinTree875_t0_c99

private theorem chk_klMinTree875_t0_c101 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 342 klMinTree875_t0_c101 = true := rfl

private theorem chk_klMinTree875_t0_c102 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 585 klMinTree875_t0_c102 = true := rfl

private theorem chk_klMinTree875_t0_c103 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1314 klMinTree875_t0_c103 = true := rfl

private theorem chk_klMinTree875_t0_c104 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 2043 klMinTree875_t0_c104 = true := rfl

private theorem chk_klMinTree875_t0_n105 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 585 klMinTree875_t0_n105 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c102 chk_klMinTree875_t0_c103 chk_klMinTree875_t0_c104

private theorem chk_klMinTree875_t0_n106 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 99 klMinTree875_t0_n106 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n100 chk_klMinTree875_t0_c101 chk_klMinTree875_t0_n105

private theorem chk_klMinTree875_t0_c107 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 180 klMinTree875_t0_c107 = true := rfl

private theorem chk_klMinTree875_t0_c108 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 423 klMinTree875_t0_c108 = true := rfl

private theorem chk_klMinTree875_t0_c109 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 666 klMinTree875_t0_c109 = true := rfl

private theorem chk_klMinTree875_t0_n110 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 180 klMinTree875_t0_n110 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c107 chk_klMinTree875_t0_c108 chk_klMinTree875_t0_c109

private theorem chk_klMinTree875_t0_n111 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 18 klMinTree875_t0_n111 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n96 chk_klMinTree875_t0_n106 chk_klMinTree875_t0_n110

private theorem chk_klMinTree875_t0_c112 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 45 klMinTree875_t0_c112 = true := rfl

private theorem chk_klMinTree875_t0_c113 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 774 klMinTree875_t0_c113 = true := rfl

private theorem chk_klMinTree875_t0_c114 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1503 klMinTree875_t0_c114 = true := rfl

private theorem chk_klMinTree875_t0_n115 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 45 klMinTree875_t0_n115 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c112 chk_klMinTree875_t0_c113 chk_klMinTree875_t0_c114

private theorem chk_klMinTree875_t0_c116 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 288 klMinTree875_t0_c116 = true := rfl

private theorem chk_klMinTree875_t0_c117 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1017 klMinTree875_t0_c117 = true := rfl

private theorem chk_klMinTree875_t0_c118 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1746 klMinTree875_t0_c118 = true := rfl

private theorem chk_klMinTree875_t0_n119 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 288 klMinTree875_t0_n119 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c116 chk_klMinTree875_t0_c117 chk_klMinTree875_t0_c118

private theorem chk_klMinTree875_t0_c120 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 531 klMinTree875_t0_c120 = true := rfl

private theorem chk_klMinTree875_t0_c121 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1260 klMinTree875_t0_c121 = true := rfl

private theorem chk_klMinTree875_t0_c122 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1989 klMinTree875_t0_c122 = true := rfl

private theorem chk_klMinTree875_t0_n123 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 531 klMinTree875_t0_n123 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c120 chk_klMinTree875_t0_c121 chk_klMinTree875_t0_c122

private theorem chk_klMinTree875_t0_n124 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 45 klMinTree875_t0_n124 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n115 chk_klMinTree875_t0_n119 chk_klMinTree875_t0_n123

private theorem chk_klMinTree875_t0_c125 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 126 klMinTree875_t0_c125 = true := rfl

private theorem chk_klMinTree875_t0_c126 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 369 klMinTree875_t0_c126 = true := rfl

private theorem chk_klMinTree875_t0_c127 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 612 klMinTree875_t0_c127 = true := rfl

private theorem chk_klMinTree875_t0_n128 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 126 klMinTree875_t0_n128 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c125 chk_klMinTree875_t0_c126 chk_klMinTree875_t0_c127

private theorem chk_klMinTree875_t0_c129 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 207 klMinTree875_t0_c129 = true := rfl

private theorem chk_klMinTree875_t0_c130 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 450 klMinTree875_t0_c130 = true := rfl

private theorem chk_klMinTree875_t0_c131 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 693 klMinTree875_t0_c131 = true := rfl

private theorem chk_klMinTree875_t0_n132 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 207 klMinTree875_t0_n132 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c129 chk_klMinTree875_t0_c130 chk_klMinTree875_t0_c131

private theorem chk_klMinTree875_t0_n133 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 45 klMinTree875_t0_n133 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n124 chk_klMinTree875_t0_n128 chk_klMinTree875_t0_n132

private theorem chk_klMinTree875_t0_c134 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 72 klMinTree875_t0_c134 = true := rfl

private theorem chk_klMinTree875_t0_c135 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 801 klMinTree875_t0_c135 = true := rfl

private theorem chk_klMinTree875_t0_c136 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1530 klMinTree875_t0_c136 = true := rfl

private theorem chk_klMinTree875_t0_n137 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 72 klMinTree875_t0_n137 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c134 chk_klMinTree875_t0_c135 chk_klMinTree875_t0_c136

private theorem chk_klMinTree875_t0_c138 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 315 klMinTree875_t0_c138 = true := rfl

private theorem chk_klMinTree875_t0_c139 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1044 klMinTree875_t0_c139 = true := rfl

private theorem chk_klMinTree875_t0_c140 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1773 klMinTree875_t0_c140 = true := rfl

private theorem chk_klMinTree875_t0_n141 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 315 klMinTree875_t0_n141 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c138 chk_klMinTree875_t0_c139 chk_klMinTree875_t0_c140

private theorem chk_klMinTree875_t0_c142 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 558 klMinTree875_t0_c142 = true := rfl

private theorem chk_klMinTree875_t0_c143 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1287 klMinTree875_t0_c143 = true := rfl

private theorem chk_klMinTree875_t0_c144 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 2016 klMinTree875_t0_c144 = true := rfl

private theorem chk_klMinTree875_t0_n145 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 558 klMinTree875_t0_n145 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c142 chk_klMinTree875_t0_c143 chk_klMinTree875_t0_c144

private theorem chk_klMinTree875_t0_n146 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 72 klMinTree875_t0_n146 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n137 chk_klMinTree875_t0_n141 chk_klMinTree875_t0_n145

private theorem chk_klMinTree875_t0_c147 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 153 klMinTree875_t0_c147 = true := rfl

private theorem chk_klMinTree875_t0_c148 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 882 klMinTree875_t0_c148 = true := rfl

private theorem chk_klMinTree875_t0_c149 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1611 klMinTree875_t0_c149 = true := rfl

private theorem chk_klMinTree875_t0_n150 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 153 klMinTree875_t0_n150 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c147 chk_klMinTree875_t0_c148 chk_klMinTree875_t0_c149

private theorem chk_klMinTree875_t0_c151 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 396 klMinTree875_t0_c151 = true := rfl

private theorem chk_klMinTree875_t0_c152 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 639 klMinTree875_t0_c152 = true := rfl

private theorem chk_klMinTree875_t0_n153 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 153 klMinTree875_t0_n153 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n150 chk_klMinTree875_t0_c151 chk_klMinTree875_t0_c152

private theorem chk_klMinTree875_t0_c154 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 234 klMinTree875_t0_c154 = true := rfl

private theorem chk_klMinTree875_t0_c155 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 477 klMinTree875_t0_c155 = true := rfl

private theorem chk_klMinTree875_t0_c156 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1206 klMinTree875_t0_c156 = true := rfl

private theorem chk_klMinTree875_t0_c157 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1935 klMinTree875_t0_c157 = true := rfl

private theorem chk_klMinTree875_t0_n158 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 477 klMinTree875_t0_n158 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c155 chk_klMinTree875_t0_c156 chk_klMinTree875_t0_c157

private theorem chk_klMinTree875_t0_c159 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 720 klMinTree875_t0_c159 = true := rfl

private theorem chk_klMinTree875_t0_n160 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 234 klMinTree875_t0_n160 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c154 chk_klMinTree875_t0_n158 chk_klMinTree875_t0_c159

private theorem chk_klMinTree875_t0_n161 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 72 klMinTree875_t0_n161 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n146 chk_klMinTree875_t0_n153 chk_klMinTree875_t0_n160

private theorem chk_klMinTree875_t0_p002 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 18 klMinTree875_t0_p002 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n111 chk_klMinTree875_t0_n133 chk_klMinTree875_t0_n161

private theorem chk_klMinTree875_t0_c162 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 3 klMinTree875_t0_c162 = true := rfl

private theorem chk_klMinTree875_t0_c163 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 246 klMinTree875_t0_c163 = true := rfl

private theorem chk_klMinTree875_t0_c164 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 489 klMinTree875_t0_c164 = true := rfl

private theorem chk_klMinTree875_t0_n165 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 3 klMinTree875_t0_n165 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c162 chk_klMinTree875_t0_c163 chk_klMinTree875_t0_c164

private theorem chk_klMinTree875_t0_c166 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 84 klMinTree875_t0_c166 = true := rfl

private theorem chk_klMinTree875_t0_c167 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 327 klMinTree875_t0_c167 = true := rfl

private theorem chk_klMinTree875_t0_c168 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 570 klMinTree875_t0_c168 = true := rfl

private theorem chk_klMinTree875_t0_n169 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 84 klMinTree875_t0_n169 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c166 chk_klMinTree875_t0_c167 chk_klMinTree875_t0_c168

private theorem chk_klMinTree875_t0_c170 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 165 klMinTree875_t0_c170 = true := rfl

private theorem chk_klMinTree875_t0_c171 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 408 klMinTree875_t0_c171 = true := rfl

private theorem chk_klMinTree875_t0_c172 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 651 klMinTree875_t0_c172 = true := rfl

private theorem chk_klMinTree875_t0_n173 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 165 klMinTree875_t0_n173 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c170 chk_klMinTree875_t0_c171 chk_klMinTree875_t0_c172

private theorem chk_klMinTree875_t0_n174 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 3 klMinTree875_t0_n174 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n165 chk_klMinTree875_t0_n169 chk_klMinTree875_t0_n173

private theorem chk_klMinTree875_t0_c175 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 30 klMinTree875_t0_c175 = true := rfl

private theorem chk_klMinTree875_t0_c176 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 273 klMinTree875_t0_c176 = true := rfl

private theorem chk_klMinTree875_t0_c177 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 516 klMinTree875_t0_c177 = true := rfl

private theorem chk_klMinTree875_t0_n178 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 30 klMinTree875_t0_n178 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c175 chk_klMinTree875_t0_c176 chk_klMinTree875_t0_c177

private theorem chk_klMinTree875_t0_c179 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 111 klMinTree875_t0_c179 = true := rfl

private theorem chk_klMinTree875_t0_c180 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 354 klMinTree875_t0_c180 = true := rfl

private theorem chk_klMinTree875_t0_c181 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 597 klMinTree875_t0_c181 = true := rfl

private theorem chk_klMinTree875_t0_n182 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 111 klMinTree875_t0_n182 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c179 chk_klMinTree875_t0_c180 chk_klMinTree875_t0_c181

private theorem chk_klMinTree875_t0_c183 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 192 klMinTree875_t0_c183 = true := rfl

private theorem chk_klMinTree875_t0_c184 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 435 klMinTree875_t0_c184 = true := rfl

private theorem chk_klMinTree875_t0_c185 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 678 klMinTree875_t0_c185 = true := rfl

private theorem chk_klMinTree875_t0_n186 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 192 klMinTree875_t0_n186 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c183 chk_klMinTree875_t0_c184 chk_klMinTree875_t0_c185

private theorem chk_klMinTree875_t0_n187 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 30 klMinTree875_t0_n187 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n178 chk_klMinTree875_t0_n182 chk_klMinTree875_t0_n186

private theorem chk_klMinTree875_t0_c188 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 57 klMinTree875_t0_c188 = true := rfl

private theorem chk_klMinTree875_t0_c189 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 786 klMinTree875_t0_c189 = true := rfl

private theorem chk_klMinTree875_t0_c190 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1515 klMinTree875_t0_c190 = true := rfl

private theorem chk_klMinTree875_t0_n191 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 57 klMinTree875_t0_n191 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c188 chk_klMinTree875_t0_c189 chk_klMinTree875_t0_c190

private theorem chk_klMinTree875_t0_c192 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 300 klMinTree875_t0_c192 = true := rfl

private theorem chk_klMinTree875_t0_c193 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 543 klMinTree875_t0_c193 = true := rfl

private theorem chk_klMinTree875_t0_n194 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 57 klMinTree875_t0_n194 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n191 chk_klMinTree875_t0_c192 chk_klMinTree875_t0_c193

private theorem chk_klMinTree875_t0_c195 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 138 klMinTree875_t0_c195 = true := rfl

private theorem chk_klMinTree875_t0_c196 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 381 klMinTree875_t0_c196 = true := rfl

private theorem chk_klMinTree875_t0_c197 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 624 klMinTree875_t0_c197 = true := rfl

private theorem chk_klMinTree875_t0_c198 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1353 klMinTree875_t0_c198 = true := rfl

private theorem chk_klMinTree875_t0_c199 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 2082 klMinTree875_t0_c199 = true := rfl

private theorem chk_klMinTree875_t0_n200 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 624 klMinTree875_t0_n200 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c197 chk_klMinTree875_t0_c198 chk_klMinTree875_t0_c199

private theorem chk_klMinTree875_t0_n201 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 138 klMinTree875_t0_n201 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c195 chk_klMinTree875_t0_c196 chk_klMinTree875_t0_n200

private theorem chk_klMinTree875_t0_c202 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 219 klMinTree875_t0_c202 = true := rfl

private theorem chk_klMinTree875_t0_c203 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 462 klMinTree875_t0_c203 = true := rfl

private theorem chk_klMinTree875_t0_c204 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1191 klMinTree875_t0_c204 = true := rfl

private theorem chk_klMinTree875_t0_c205 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1920 klMinTree875_t0_c205 = true := rfl

private theorem chk_klMinTree875_t0_n206 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 462 klMinTree875_t0_n206 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c203 chk_klMinTree875_t0_c204 chk_klMinTree875_t0_c205

private theorem chk_klMinTree875_t0_c207 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 705 klMinTree875_t0_c207 = true := rfl

private theorem chk_klMinTree875_t0_n208 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 219 klMinTree875_t0_n208 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c202 chk_klMinTree875_t0_n206 chk_klMinTree875_t0_c207

private theorem chk_klMinTree875_t0_n209 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 57 klMinTree875_t0_n209 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n194 chk_klMinTree875_t0_n201 chk_klMinTree875_t0_n208

private theorem chk_klMinTree875_t0_p010 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 3 klMinTree875_t0_p010 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n174 chk_klMinTree875_t0_n187 chk_klMinTree875_t0_n209

/-- Verified `klMinCheckSub0` certificate shard `ZeroA` (`67,184` leaves). -/
theorem klMinTree875_checkZeroA :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 0 klMinTree875_t0_p000 = true ∧
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 9 klMinTree875_t0_p001 = true ∧
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 18 klMinTree875_t0_p002 = true ∧
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 3 klMinTree875_t0_p010 = true :=
  ⟨chk_klMinTree875_t0_p000, chk_klMinTree875_t0_p001, chk_klMinTree875_t0_p002, chk_klMinTree875_t0_p010⟩

end
