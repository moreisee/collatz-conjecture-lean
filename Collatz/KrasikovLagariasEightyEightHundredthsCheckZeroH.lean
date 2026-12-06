module

public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeZero
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeTwo

/-!
# Krasikov–Lagarias `γ = 22/25 = 0.880` Check Shard `ZeroH`

Kernel-verified `klMinCheckSub0` leaf-inequality shard covering `2` depth-3 subtrees
(`p112`, `p120`; `54,210` leaves) of `klMinTree880_t0`.
-/

@[expose] public section

private theorem chk_klMinTree880_t0_b1_c612 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 22 klMinTree880_t0_b1_c612 = true := rfl

private theorem chk_klMinTree880_t0_b1_c613 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 751 klMinTree880_t0_b1_c613 = true := rfl

private theorem chk_klMinTree880_t0_b1_c614 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1480 klMinTree880_t0_b1_c614 = true := rfl

private theorem chk_klMinTree880_t0_b1_n615 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 22 klMinTree880_t0_b1_n615 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c612 chk_klMinTree880_t0_b1_c613 chk_klMinTree880_t0_b1_c614

private theorem chk_klMinTree880_t0_b1_c616 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 265 klMinTree880_t0_b1_c616 = true := rfl

private theorem chk_klMinTree880_t0_b1_c617 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 994 klMinTree880_t0_b1_c617 = true := rfl

private theorem chk_klMinTree880_t0_b1_c618 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1723 klMinTree880_t0_b1_c618 = true := rfl

private theorem chk_klMinTree880_t0_b1_n619 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 265 klMinTree880_t0_b1_n619 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c616 chk_klMinTree880_t0_b1_c617 chk_klMinTree880_t0_b1_c618

private theorem chk_klMinTree880_t0_b1_c620 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 508 klMinTree880_t0_b1_c620 = true := rfl

private theorem chk_klMinTree880_t0_b1_c621 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1237 klMinTree880_t0_b1_c621 = true := rfl

private theorem chk_klMinTree880_t0_b1_c622 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1966 klMinTree880_t0_b1_c622 = true := rfl

private theorem chk_klMinTree880_t0_b1_n623 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 508 klMinTree880_t0_b1_n623 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c620 chk_klMinTree880_t0_b1_c621 chk_klMinTree880_t0_b1_c622

private theorem chk_klMinTree880_t0_b1_n624 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 22 klMinTree880_t0_b1_n624 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n615 chk_klMinTree880_t0_b1_n619 chk_klMinTree880_t0_b1_n623

private theorem chk_klMinTree880_t0_b1_c625 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 103 klMinTree880_t0_b1_c625 = true := rfl

private theorem chk_klMinTree880_t0_b1_c626 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 832 klMinTree880_t0_b1_c626 = true := rfl

private theorem chk_klMinTree880_t0_b1_c627 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1561 klMinTree880_t0_b1_c627 = true := rfl

private theorem chk_klMinTree880_t0_b1_n628 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 103 klMinTree880_t0_b1_n628 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c625 chk_klMinTree880_t0_b1_c626 chk_klMinTree880_t0_b1_c627

private theorem chk_klMinTree880_t0_b1_c629 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 346 klMinTree880_t0_b1_c629 = true := rfl

private theorem chk_klMinTree880_t0_b1_c630 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1075 klMinTree880_t0_b1_c630 = true := rfl

private theorem chk_klMinTree880_t0_b1_c631 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1804 klMinTree880_t0_b1_c631 = true := rfl

private theorem chk_klMinTree880_t0_b1_n632 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 346 klMinTree880_t0_b1_n632 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c629 chk_klMinTree880_t0_b1_c630 chk_klMinTree880_t0_b1_c631

private theorem chk_klMinTree880_t0_b1_c633 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 589 klMinTree880_t0_b1_c633 = true := rfl

private theorem chk_klMinTree880_t0_b1_c634 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1318 klMinTree880_t0_b1_c634 = true := rfl

private theorem chk_klMinTree880_t0_b1_c635 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2047 klMinTree880_t0_b1_c635 = true := rfl

private theorem chk_klMinTree880_t0_b1_n636 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 589 klMinTree880_t0_b1_n636 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c633 chk_klMinTree880_t0_b1_c634 chk_klMinTree880_t0_b1_c635

private theorem chk_klMinTree880_t0_b1_n637 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 103 klMinTree880_t0_b1_n637 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n628 chk_klMinTree880_t0_b1_n632 chk_klMinTree880_t0_b1_n636

private theorem chk_klMinTree880_t0_b1_c638 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 184 klMinTree880_t0_b1_c638 = true := rfl

private theorem chk_klMinTree880_t0_b1_c639 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 913 klMinTree880_t0_b1_c639 = true := rfl

private theorem chk_klMinTree880_t0_b1_c640 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1642 klMinTree880_t0_b1_c640 = true := rfl

private theorem chk_klMinTree880_t0_b1_n641 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 184 klMinTree880_t0_b1_n641 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c638 chk_klMinTree880_t0_b1_c639 chk_klMinTree880_t0_b1_c640

private theorem chk_klMinTree880_t0_b1_c642 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 427 klMinTree880_t0_b1_c642 = true := rfl

private theorem chk_klMinTree880_t0_b1_c643 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1156 klMinTree880_t0_b1_c643 = true := rfl

private theorem chk_klMinTree880_t0_b1_c644 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1885 klMinTree880_t0_b1_c644 = true := rfl

private theorem chk_klMinTree880_t0_b1_n645 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 427 klMinTree880_t0_b1_n645 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c642 chk_klMinTree880_t0_b1_c643 chk_klMinTree880_t0_b1_c644

private theorem chk_klMinTree880_t0_b1_c646 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 670 klMinTree880_t0_b1_c646 = true := rfl

private theorem chk_klMinTree880_t0_b1_c647 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1399 klMinTree880_t0_b1_c647 = true := rfl

private theorem chk_klMinTree880_t0_b1_c648 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2128 klMinTree880_t0_b1_c648 = true := rfl

private theorem chk_klMinTree880_t0_b1_n649 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 670 klMinTree880_t0_b1_n649 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c646 chk_klMinTree880_t0_b1_c647 chk_klMinTree880_t0_b1_c648

private theorem chk_klMinTree880_t0_b1_n650 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 184 klMinTree880_t0_b1_n650 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n641 chk_klMinTree880_t0_b1_n645 chk_klMinTree880_t0_b1_n649

private theorem chk_klMinTree880_t0_b1_n651 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 22 klMinTree880_t0_b1_n651 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n624 chk_klMinTree880_t0_b1_n637 chk_klMinTree880_t0_b1_n650

private theorem chk_klMinTree880_t0_b1_c652 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 49 klMinTree880_t0_b1_c652 = true := rfl

private theorem chk_klMinTree880_t0_b1_c653 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 778 klMinTree880_t0_b1_c653 = true := rfl

private theorem chk_klMinTree880_t0_b1_c654 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1507 klMinTree880_t0_b1_c654 = true := rfl

private theorem chk_klMinTree880_t0_b1_n655 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 49 klMinTree880_t0_b1_n655 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c652 chk_klMinTree880_t0_b1_c653 chk_klMinTree880_t0_b1_c654

private theorem chk_klMinTree880_t0_b1_c656 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 292 klMinTree880_t0_b1_c656 = true := rfl

private theorem chk_klMinTree880_t0_b1_c657 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1021 klMinTree880_t0_b1_c657 = true := rfl

private theorem chk_klMinTree880_t0_b1_c658 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1750 klMinTree880_t0_b1_c658 = true := rfl

private theorem chk_klMinTree880_t0_b1_n659 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 292 klMinTree880_t0_b1_n659 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c656 chk_klMinTree880_t0_b1_c657 chk_klMinTree880_t0_b1_c658

private theorem chk_klMinTree880_t0_b1_c660 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 535 klMinTree880_t0_b1_c660 = true := rfl

private theorem chk_klMinTree880_t0_b1_c661 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1264 klMinTree880_t0_b1_c661 = true := rfl

private theorem chk_klMinTree880_t0_b1_c662 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1993 klMinTree880_t0_b1_c662 = true := rfl

private theorem chk_klMinTree880_t0_b1_n663 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 535 klMinTree880_t0_b1_n663 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c660 chk_klMinTree880_t0_b1_c661 chk_klMinTree880_t0_b1_c662

private theorem chk_klMinTree880_t0_b1_n664 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 49 klMinTree880_t0_b1_n664 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n655 chk_klMinTree880_t0_b1_n659 chk_klMinTree880_t0_b1_n663

private theorem chk_klMinTree880_t0_b1_c665 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 130 klMinTree880_t0_b1_c665 = true := rfl

private theorem chk_klMinTree880_t0_b1_c666 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 859 klMinTree880_t0_b1_c666 = true := rfl

private theorem chk_klMinTree880_t0_b1_c667 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1588 klMinTree880_t0_b1_c667 = true := rfl

private theorem chk_klMinTree880_t0_b1_n668 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 130 klMinTree880_t0_b1_n668 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c665 chk_klMinTree880_t0_b1_c666 chk_klMinTree880_t0_b1_c667

private theorem chk_klMinTree880_t0_b1_c669 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 373 klMinTree880_t0_b1_c669 = true := rfl

private theorem chk_klMinTree880_t0_b1_c670 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1102 klMinTree880_t0_b1_c670 = true := rfl

private theorem chk_klMinTree880_t0_b1_c671 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1831 klMinTree880_t0_b1_c671 = true := rfl

private theorem chk_klMinTree880_t0_b1_n672 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 373 klMinTree880_t0_b1_n672 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c669 chk_klMinTree880_t0_b1_c670 chk_klMinTree880_t0_b1_c671

private theorem chk_klMinTree880_t0_b1_c673 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 616 klMinTree880_t0_b1_c673 = true := rfl

private theorem chk_klMinTree880_t0_b1_c674 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1345 klMinTree880_t0_b1_c674 = true := rfl

private theorem chk_klMinTree880_t0_b1_c675 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2074 klMinTree880_t0_b1_c675 = true := rfl

private theorem chk_klMinTree880_t0_b1_n676 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 616 klMinTree880_t0_b1_n676 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c673 chk_klMinTree880_t0_b1_c674 chk_klMinTree880_t0_b1_c675

private theorem chk_klMinTree880_t0_b1_n677 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 130 klMinTree880_t0_b1_n677 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n668 chk_klMinTree880_t0_b1_n672 chk_klMinTree880_t0_b1_n676

private theorem chk_klMinTree880_t0_b1_c678 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 211 klMinTree880_t0_b1_c678 = true := rfl

private theorem chk_klMinTree880_t0_b1_c679 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 2398 klMinTree880_t0_b1_c679 = true := rfl

private theorem chk_klMinTree880_t0_b1_c680 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 4585 klMinTree880_t0_b1_c680 = true := rfl

private theorem chk_klMinTree880_t0_b1_n681 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 211 klMinTree880_t0_b1_n681 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c678 chk_klMinTree880_t0_b1_c679 chk_klMinTree880_t0_b1_c680

private theorem chk_klMinTree880_t0_b1_c682 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 940 klMinTree880_t0_b1_c682 = true := rfl

private theorem chk_klMinTree880_t0_b1_c683 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1669 klMinTree880_t0_b1_c683 = true := rfl

private theorem chk_klMinTree880_t0_b1_n684 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 211 klMinTree880_t0_b1_n684 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n681 chk_klMinTree880_t0_b1_c682 chk_klMinTree880_t0_b1_c683

private theorem chk_klMinTree880_t0_b1_c685 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 454 klMinTree880_t0_b1_c685 = true := rfl

private theorem chk_klMinTree880_t0_b1_c686 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1183 klMinTree880_t0_b1_c686 = true := rfl

private theorem chk_klMinTree880_t0_b1_c687 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1912 klMinTree880_t0_b1_c687 = true := rfl

private theorem chk_klMinTree880_t0_b1_n688 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 454 klMinTree880_t0_b1_n688 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c685 chk_klMinTree880_t0_b1_c686 chk_klMinTree880_t0_b1_c687

private theorem chk_klMinTree880_t0_b1_c689 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 697 klMinTree880_t0_b1_c689 = true := rfl

private theorem chk_klMinTree880_t0_b1_c690 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1426 klMinTree880_t0_b1_c690 = true := rfl

private theorem chk_klMinTree880_t0_b1_c691 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2155 klMinTree880_t0_b1_c691 = true := rfl

private theorem chk_klMinTree880_t0_b1_n692 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 697 klMinTree880_t0_b1_n692 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c689 chk_klMinTree880_t0_b1_c690 chk_klMinTree880_t0_b1_c691

private theorem chk_klMinTree880_t0_b1_n693 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 211 klMinTree880_t0_b1_n693 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n684 chk_klMinTree880_t0_b1_n688 chk_klMinTree880_t0_b1_n692

private theorem chk_klMinTree880_t0_b1_n694 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 49 klMinTree880_t0_b1_n694 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n664 chk_klMinTree880_t0_b1_n677 chk_klMinTree880_t0_b1_n693

private theorem chk_klMinTree880_t0_b1_c695 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 76 klMinTree880_t0_b1_c695 = true := rfl

private theorem chk_klMinTree880_t0_b1_c696 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 805 klMinTree880_t0_b1_c696 = true := rfl

private theorem chk_klMinTree880_t0_b1_c697 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1534 klMinTree880_t0_b1_c697 = true := rfl

private theorem chk_klMinTree880_t0_b1_n698 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 76 klMinTree880_t0_b1_n698 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c695 chk_klMinTree880_t0_b1_c696 chk_klMinTree880_t0_b1_c697

private theorem chk_klMinTree880_t0_b1_c699 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 319 klMinTree880_t0_b1_c699 = true := rfl

private theorem chk_klMinTree880_t0_b1_c700 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1048 klMinTree880_t0_b1_c700 = true := rfl

private theorem chk_klMinTree880_t0_b1_c701 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1777 klMinTree880_t0_b1_c701 = true := rfl

private theorem chk_klMinTree880_t0_b1_n702 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 319 klMinTree880_t0_b1_n702 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c699 chk_klMinTree880_t0_b1_c700 chk_klMinTree880_t0_b1_c701

private theorem chk_klMinTree880_t0_b1_c703 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 562 klMinTree880_t0_b1_c703 = true := rfl

private theorem chk_klMinTree880_t0_b1_c704 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1291 klMinTree880_t0_b1_c704 = true := rfl

private theorem chk_klMinTree880_t0_b1_c705 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2020 klMinTree880_t0_b1_c705 = true := rfl

private theorem chk_klMinTree880_t0_b1_n706 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 562 klMinTree880_t0_b1_n706 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c703 chk_klMinTree880_t0_b1_c704 chk_klMinTree880_t0_b1_c705

private theorem chk_klMinTree880_t0_b1_n707 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 76 klMinTree880_t0_b1_n707 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n698 chk_klMinTree880_t0_b1_n702 chk_klMinTree880_t0_b1_n706

private theorem chk_klMinTree880_t0_b1_c708 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 157 klMinTree880_t0_b1_c708 = true := rfl

private theorem chk_klMinTree880_t0_b1_c709 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 886 klMinTree880_t0_b1_c709 = true := rfl

private theorem chk_klMinTree880_t0_b1_c710 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1615 klMinTree880_t0_b1_c710 = true := rfl

private theorem chk_klMinTree880_t0_b1_n711 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 157 klMinTree880_t0_b1_n711 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c708 chk_klMinTree880_t0_b1_c709 chk_klMinTree880_t0_b1_c710

private theorem chk_klMinTree880_t0_b1_c712 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 400 klMinTree880_t0_b1_c712 = true := rfl

private theorem chk_klMinTree880_t0_b1_c713 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1129 klMinTree880_t0_b1_c713 = true := rfl

private theorem chk_klMinTree880_t0_b1_c714 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1858 klMinTree880_t0_b1_c714 = true := rfl

private theorem chk_klMinTree880_t0_b1_n715 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 400 klMinTree880_t0_b1_n715 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c712 chk_klMinTree880_t0_b1_c713 chk_klMinTree880_t0_b1_c714

private theorem chk_klMinTree880_t0_b1_c716 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 643 klMinTree880_t0_b1_c716 = true := rfl

private theorem chk_klMinTree880_t0_b1_c717 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1372 klMinTree880_t0_b1_c717 = true := rfl

private theorem chk_klMinTree880_t0_b1_c718 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2101 klMinTree880_t0_b1_c718 = true := rfl

private theorem chk_klMinTree880_t0_b1_n719 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 643 klMinTree880_t0_b1_n719 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c716 chk_klMinTree880_t0_b1_c717 chk_klMinTree880_t0_b1_c718

private theorem chk_klMinTree880_t0_b1_n720 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 157 klMinTree880_t0_b1_n720 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n711 chk_klMinTree880_t0_b1_n715 chk_klMinTree880_t0_b1_n719

private theorem chk_klMinTree880_t0_b1_c721 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 238 klMinTree880_t0_b1_c721 = true := rfl

private theorem chk_klMinTree880_t0_b1_c722 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 967 klMinTree880_t0_b1_c722 = true := rfl

private theorem chk_klMinTree880_t0_b1_c723 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1696 klMinTree880_t0_b1_c723 = true := rfl

private theorem chk_klMinTree880_t0_b1_n724 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 238 klMinTree880_t0_b1_n724 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c721 chk_klMinTree880_t0_b1_c722 chk_klMinTree880_t0_b1_c723

private theorem chk_klMinTree880_t0_b1_c725 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 481 klMinTree880_t0_b1_c725 = true := rfl

private theorem chk_klMinTree880_t0_b1_c726 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1210 klMinTree880_t0_b1_c726 = true := rfl

private theorem chk_klMinTree880_t0_b1_c727 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1939 klMinTree880_t0_b1_c727 = true := rfl

private theorem chk_klMinTree880_t0_b1_n728 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 481 klMinTree880_t0_b1_n728 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c725 chk_klMinTree880_t0_b1_c726 chk_klMinTree880_t0_b1_c727

private theorem chk_klMinTree880_t0_b1_c729 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 724 klMinTree880_t0_b1_c729 = true := rfl

private theorem chk_klMinTree880_t0_b1_c730 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1453 klMinTree880_t0_b1_c730 = true := rfl

private theorem chk_klMinTree880_t0_b1_c731 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2182 klMinTree880_t0_b1_c731 = true := rfl

private theorem chk_klMinTree880_t0_b1_n732 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 724 klMinTree880_t0_b1_n732 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c729 chk_klMinTree880_t0_b1_c730 chk_klMinTree880_t0_b1_c731

private theorem chk_klMinTree880_t0_b1_n733 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 238 klMinTree880_t0_b1_n733 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n724 chk_klMinTree880_t0_b1_n728 chk_klMinTree880_t0_b1_n732

private theorem chk_klMinTree880_t0_b1_n734 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 76 klMinTree880_t0_b1_n734 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n707 chk_klMinTree880_t0_b1_n720 chk_klMinTree880_t0_b1_n733

private theorem chk_klMinTree880_t0_p112 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 22 klMinTree880_t0_p112 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n651 chk_klMinTree880_t0_b1_n694 chk_klMinTree880_t0_b1_n734

private theorem chk_klMinTree880_t0_b1_c735 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 7 klMinTree880_t0_b1_c735 = true := rfl

private theorem chk_klMinTree880_t0_b1_c736 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 736 klMinTree880_t0_b1_c736 = true := rfl

private theorem chk_klMinTree880_t0_b1_c737 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1465 klMinTree880_t0_b1_c737 = true := rfl

private theorem chk_klMinTree880_t0_b1_n738 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 7 klMinTree880_t0_b1_n738 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c735 chk_klMinTree880_t0_b1_c736 chk_klMinTree880_t0_b1_c737

private theorem chk_klMinTree880_t0_b1_c739 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 250 klMinTree880_t0_b1_c739 = true := rfl

private theorem chk_klMinTree880_t0_b1_c740 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 979 klMinTree880_t0_b1_c740 = true := rfl

private theorem chk_klMinTree880_t0_b1_c741 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1708 klMinTree880_t0_b1_c741 = true := rfl

private theorem chk_klMinTree880_t0_b1_n742 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 250 klMinTree880_t0_b1_n742 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c739 chk_klMinTree880_t0_b1_c740 chk_klMinTree880_t0_b1_c741

private theorem chk_klMinTree880_t0_b1_c743 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 493 klMinTree880_t0_b1_c743 = true := rfl

private theorem chk_klMinTree880_t0_b1_c744 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1222 klMinTree880_t0_b1_c744 = true := rfl

private theorem chk_klMinTree880_t0_b1_c745 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1951 klMinTree880_t0_b1_c745 = true := rfl

private theorem chk_klMinTree880_t0_b1_n746 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 493 klMinTree880_t0_b1_n746 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c743 chk_klMinTree880_t0_b1_c744 chk_klMinTree880_t0_b1_c745

private theorem chk_klMinTree880_t0_b1_n747 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 7 klMinTree880_t0_b1_n747 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n738 chk_klMinTree880_t0_b1_n742 chk_klMinTree880_t0_b1_n746

private theorem chk_klMinTree880_t0_b1_c748 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 88 klMinTree880_t0_b1_c748 = true := rfl

private theorem chk_klMinTree880_t0_b1_c749 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 817 klMinTree880_t0_b1_c749 = true := rfl

private theorem chk_klMinTree880_t0_b1_c750 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1546 klMinTree880_t0_b1_c750 = true := rfl

private theorem chk_klMinTree880_t0_b1_n751 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 88 klMinTree880_t0_b1_n751 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c748 chk_klMinTree880_t0_b1_c749 chk_klMinTree880_t0_b1_c750

private theorem chk_klMinTree880_t0_b1_c752 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 331 klMinTree880_t0_b1_c752 = true := rfl

private theorem chk_klMinTree880_t0_b1_c753 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1060 klMinTree880_t0_b1_c753 = true := rfl

private theorem chk_klMinTree880_t0_b1_c754 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1789 klMinTree880_t0_b1_c754 = true := rfl

private theorem chk_klMinTree880_t0_b1_n755 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 331 klMinTree880_t0_b1_n755 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c752 chk_klMinTree880_t0_b1_c753 chk_klMinTree880_t0_b1_c754

private theorem chk_klMinTree880_t0_b1_c756 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 574 klMinTree880_t0_b1_c756 = true := rfl

private theorem chk_klMinTree880_t0_b1_c757 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1303 klMinTree880_t0_b1_c757 = true := rfl

private theorem chk_klMinTree880_t0_b1_c758 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2032 klMinTree880_t0_b1_c758 = true := rfl

private theorem chk_klMinTree880_t0_b1_n759 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 574 klMinTree880_t0_b1_n759 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c756 chk_klMinTree880_t0_b1_c757 chk_klMinTree880_t0_b1_c758

private theorem chk_klMinTree880_t0_b1_n760 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 88 klMinTree880_t0_b1_n760 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n751 chk_klMinTree880_t0_b1_n755 chk_klMinTree880_t0_b1_n759

private theorem chk_klMinTree880_t0_b1_c761 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 169 klMinTree880_t0_b1_c761 = true := rfl

private theorem chk_klMinTree880_t0_b1_c762 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 898 klMinTree880_t0_b1_c762 = true := rfl

private theorem chk_klMinTree880_t0_b1_c763 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1627 klMinTree880_t0_b1_c763 = true := rfl

private theorem chk_klMinTree880_t0_b1_n764 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 169 klMinTree880_t0_b1_n764 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c761 chk_klMinTree880_t0_b1_c762 chk_klMinTree880_t0_b1_c763

private theorem chk_klMinTree880_t0_b1_c765 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 412 klMinTree880_t0_b1_c765 = true := rfl

private theorem chk_klMinTree880_t0_b1_c766 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1141 klMinTree880_t0_b1_c766 = true := rfl

private theorem chk_klMinTree880_t0_b1_c767 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1870 klMinTree880_t0_b1_c767 = true := rfl

private theorem chk_klMinTree880_t0_b1_n768 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 412 klMinTree880_t0_b1_n768 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c765 chk_klMinTree880_t0_b1_c766 chk_klMinTree880_t0_b1_c767

private theorem chk_klMinTree880_t0_b1_c769 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 655 klMinTree880_t0_b1_c769 = true := rfl

private theorem chk_klMinTree880_t0_b1_c770 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1384 klMinTree880_t0_b1_c770 = true := rfl

private theorem chk_klMinTree880_t0_b1_c771 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2113 klMinTree880_t0_b1_c771 = true := rfl

private theorem chk_klMinTree880_t0_b1_n772 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 655 klMinTree880_t0_b1_n772 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c769 chk_klMinTree880_t0_b1_c770 chk_klMinTree880_t0_b1_c771

private theorem chk_klMinTree880_t0_b1_n773 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 169 klMinTree880_t0_b1_n773 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n764 chk_klMinTree880_t0_b1_n768 chk_klMinTree880_t0_b1_n772

private theorem chk_klMinTree880_t0_b1_n774 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 7 klMinTree880_t0_b1_n774 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n747 chk_klMinTree880_t0_b1_n760 chk_klMinTree880_t0_b1_n773

private theorem chk_klMinTree880_t0_b1_c775 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 34 klMinTree880_t0_b1_c775 = true := rfl

private theorem chk_klMinTree880_t0_b1_c776 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 763 klMinTree880_t0_b1_c776 = true := rfl

private theorem chk_klMinTree880_t0_b1_c777 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1492 klMinTree880_t0_b1_c777 = true := rfl

private theorem chk_klMinTree880_t0_b1_n778 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 34 klMinTree880_t0_b1_n778 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c775 chk_klMinTree880_t0_b1_c776 chk_klMinTree880_t0_b1_c777

private theorem chk_klMinTree880_t0_b1_c779 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 277 klMinTree880_t0_b1_c779 = true := rfl

private theorem chk_klMinTree880_t0_b1_c780 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1006 klMinTree880_t0_b1_c780 = true := rfl

private theorem chk_klMinTree880_t0_b1_c781 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1735 klMinTree880_t0_b1_c781 = true := rfl

private theorem chk_klMinTree880_t0_b1_n782 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 277 klMinTree880_t0_b1_n782 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c779 chk_klMinTree880_t0_b1_c780 chk_klMinTree880_t0_b1_c781

private theorem chk_klMinTree880_t0_b1_c783 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 520 klMinTree880_t0_b1_c783 = true := rfl

private theorem chk_klMinTree880_t0_b1_c784 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1249 klMinTree880_t0_b1_c784 = true := rfl

private theorem chk_klMinTree880_t0_b1_c785 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1978 klMinTree880_t0_b1_c785 = true := rfl

private theorem chk_klMinTree880_t0_b1_n786 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 520 klMinTree880_t0_b1_n786 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c783 chk_klMinTree880_t0_b1_c784 chk_klMinTree880_t0_b1_c785

private theorem chk_klMinTree880_t0_b1_n787 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 34 klMinTree880_t0_b1_n787 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n778 chk_klMinTree880_t0_b1_n782 chk_klMinTree880_t0_b1_n786

private theorem chk_klMinTree880_t0_b1_c788 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 115 klMinTree880_t0_b1_c788 = true := rfl

private theorem chk_klMinTree880_t0_b1_c789 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 844 klMinTree880_t0_b1_c789 = true := rfl

private theorem chk_klMinTree880_t0_b1_c790 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1573 klMinTree880_t0_b1_c790 = true := rfl

private theorem chk_klMinTree880_t0_b1_n791 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 115 klMinTree880_t0_b1_n791 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c788 chk_klMinTree880_t0_b1_c789 chk_klMinTree880_t0_b1_c790

private theorem chk_klMinTree880_t0_b1_c792 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 358 klMinTree880_t0_b1_c792 = true := rfl

private theorem chk_klMinTree880_t0_b1_c793 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1087 klMinTree880_t0_b1_c793 = true := rfl

private theorem chk_klMinTree880_t0_b1_c794 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1816 klMinTree880_t0_b1_c794 = true := rfl

private theorem chk_klMinTree880_t0_b1_n795 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 358 klMinTree880_t0_b1_n795 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c792 chk_klMinTree880_t0_b1_c793 chk_klMinTree880_t0_b1_c794

private theorem chk_klMinTree880_t0_b1_c796 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 601 klMinTree880_t0_b1_c796 = true := rfl

private theorem chk_klMinTree880_t0_b1_c797 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1330 klMinTree880_t0_b1_c797 = true := rfl

private theorem chk_klMinTree880_t0_b1_c798 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2059 klMinTree880_t0_b1_c798 = true := rfl

private theorem chk_klMinTree880_t0_b1_n799 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 601 klMinTree880_t0_b1_n799 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c796 chk_klMinTree880_t0_b1_c797 chk_klMinTree880_t0_b1_c798

private theorem chk_klMinTree880_t0_b1_n800 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 115 klMinTree880_t0_b1_n800 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n791 chk_klMinTree880_t0_b1_n795 chk_klMinTree880_t0_b1_n799

private theorem chk_klMinTree880_t0_b1_c801 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 196 klMinTree880_t0_b1_c801 = true := rfl

private theorem chk_klMinTree880_t0_b1_c802 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 925 klMinTree880_t0_b1_c802 = true := rfl

private theorem chk_klMinTree880_t0_b1_c803 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1654 klMinTree880_t0_b1_c803 = true := rfl

private theorem chk_klMinTree880_t0_b1_n804 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 196 klMinTree880_t0_b1_n804 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c801 chk_klMinTree880_t0_b1_c802 chk_klMinTree880_t0_b1_c803

private theorem chk_klMinTree880_t0_b1_c805 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 439 klMinTree880_t0_b1_c805 = true := rfl

private theorem chk_klMinTree880_t0_b1_c806 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1168 klMinTree880_t0_b1_c806 = true := rfl

private theorem chk_klMinTree880_t0_b1_c807 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1897 klMinTree880_t0_b1_c807 = true := rfl

private theorem chk_klMinTree880_t0_b1_n808 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 439 klMinTree880_t0_b1_n808 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c805 chk_klMinTree880_t0_b1_c806 chk_klMinTree880_t0_b1_c807

private theorem chk_klMinTree880_t0_b1_c809 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 682 klMinTree880_t0_b1_c809 = true := rfl

private theorem chk_klMinTree880_t0_b1_c810 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1411 klMinTree880_t0_b1_c810 = true := rfl

private theorem chk_klMinTree880_t0_b1_c811 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2140 klMinTree880_t0_b1_c811 = true := rfl

private theorem chk_klMinTree880_t0_b1_n812 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 682 klMinTree880_t0_b1_n812 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c809 chk_klMinTree880_t0_b1_c810 chk_klMinTree880_t0_b1_c811

private theorem chk_klMinTree880_t0_b1_n813 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 196 klMinTree880_t0_b1_n813 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n804 chk_klMinTree880_t0_b1_n808 chk_klMinTree880_t0_b1_n812

private theorem chk_klMinTree880_t0_b1_n814 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 34 klMinTree880_t0_b1_n814 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n787 chk_klMinTree880_t0_b1_n800 chk_klMinTree880_t0_b1_n813

private theorem chk_klMinTree880_t0_b1_c815 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 61 klMinTree880_t0_b1_c815 = true := rfl

private theorem chk_klMinTree880_t0_b1_c816 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 790 klMinTree880_t0_b1_c816 = true := rfl

private theorem chk_klMinTree880_t0_b1_c817 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1519 klMinTree880_t0_b1_c817 = true := rfl

private theorem chk_klMinTree880_t0_b1_n818 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 61 klMinTree880_t0_b1_n818 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c815 chk_klMinTree880_t0_b1_c816 chk_klMinTree880_t0_b1_c817

private theorem chk_klMinTree880_t0_b1_c819 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 304 klMinTree880_t0_b1_c819 = true := rfl

private theorem chk_klMinTree880_t0_b1_c820 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1033 klMinTree880_t0_b1_c820 = true := rfl

private theorem chk_klMinTree880_t0_b1_c821 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1762 klMinTree880_t0_b1_c821 = true := rfl

private theorem chk_klMinTree880_t0_b1_n822 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 304 klMinTree880_t0_b1_n822 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c819 chk_klMinTree880_t0_b1_c820 chk_klMinTree880_t0_b1_c821

private theorem chk_klMinTree880_t0_b1_c823 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 547 klMinTree880_t0_b1_c823 = true := rfl

private theorem chk_klMinTree880_t0_b1_c824 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1276 klMinTree880_t0_b1_c824 = true := rfl

private theorem chk_klMinTree880_t0_b1_c825 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2005 klMinTree880_t0_b1_c825 = true := rfl

private theorem chk_klMinTree880_t0_b1_n826 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 547 klMinTree880_t0_b1_n826 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c823 chk_klMinTree880_t0_b1_c824 chk_klMinTree880_t0_b1_c825

private theorem chk_klMinTree880_t0_b1_n827 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 61 klMinTree880_t0_b1_n827 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n818 chk_klMinTree880_t0_b1_n822 chk_klMinTree880_t0_b1_n826

private theorem chk_klMinTree880_t0_b1_c828 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 142 klMinTree880_t0_b1_c828 = true := rfl

private theorem chk_klMinTree880_t0_b1_c829 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 871 klMinTree880_t0_b1_c829 = true := rfl

private theorem chk_klMinTree880_t0_b1_c830 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1600 klMinTree880_t0_b1_c830 = true := rfl

private theorem chk_klMinTree880_t0_b1_n831 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 142 klMinTree880_t0_b1_n831 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c828 chk_klMinTree880_t0_b1_c829 chk_klMinTree880_t0_b1_c830

private theorem chk_klMinTree880_t0_b1_c832 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 385 klMinTree880_t0_b1_c832 = true := rfl

private theorem chk_klMinTree880_t0_b1_c833 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1114 klMinTree880_t0_b1_c833 = true := rfl

private theorem chk_klMinTree880_t0_b1_c834 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1843 klMinTree880_t0_b1_c834 = true := rfl

private theorem chk_klMinTree880_t0_b1_n835 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 385 klMinTree880_t0_b1_n835 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c832 chk_klMinTree880_t0_b1_c833 chk_klMinTree880_t0_b1_c834

private theorem chk_klMinTree880_t0_b1_c836 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 628 klMinTree880_t0_b1_c836 = true := rfl

private theorem chk_klMinTree880_t0_b1_c837 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1357 klMinTree880_t0_b1_c837 = true := rfl

private theorem chk_klMinTree880_t0_b1_c838 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2086 klMinTree880_t0_b1_c838 = true := rfl

private theorem chk_klMinTree880_t0_b1_n839 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 628 klMinTree880_t0_b1_n839 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c836 chk_klMinTree880_t0_b1_c837 chk_klMinTree880_t0_b1_c838

private theorem chk_klMinTree880_t0_b1_n840 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 142 klMinTree880_t0_b1_n840 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n831 chk_klMinTree880_t0_b1_n835 chk_klMinTree880_t0_b1_n839

private theorem chk_klMinTree880_t0_b1_c841 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 223 klMinTree880_t0_b1_c841 = true := rfl

private theorem chk_klMinTree880_t0_b1_c842 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 952 klMinTree880_t0_b1_c842 = true := rfl

private theorem chk_klMinTree880_t0_b1_c843 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1681 klMinTree880_t0_b1_c843 = true := rfl

private theorem chk_klMinTree880_t0_b1_n844 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 223 klMinTree880_t0_b1_n844 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c841 chk_klMinTree880_t0_b1_c842 chk_klMinTree880_t0_b1_c843

private theorem chk_klMinTree880_t0_b1_c845 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 466 klMinTree880_t0_b1_c845 = true := rfl

private theorem chk_klMinTree880_t0_b1_c846 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1195 klMinTree880_t0_b1_c846 = true := rfl

private theorem chk_klMinTree880_t0_b1_c847 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1924 klMinTree880_t0_b1_c847 = true := rfl

private theorem chk_klMinTree880_t0_b1_n848 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 466 klMinTree880_t0_b1_n848 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c845 chk_klMinTree880_t0_b1_c846 chk_klMinTree880_t0_b1_c847

private theorem chk_klMinTree880_t0_b1_c849 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 709 klMinTree880_t0_b1_c849 = true := rfl

private theorem chk_klMinTree880_t0_b1_c850 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1438 klMinTree880_t0_b1_c850 = true := rfl

private theorem chk_klMinTree880_t0_b1_c851 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2167 klMinTree880_t0_b1_c851 = true := rfl

private theorem chk_klMinTree880_t0_b1_n852 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 709 klMinTree880_t0_b1_n852 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c849 chk_klMinTree880_t0_b1_c850 chk_klMinTree880_t0_b1_c851

private theorem chk_klMinTree880_t0_b1_n853 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 223 klMinTree880_t0_b1_n853 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n844 chk_klMinTree880_t0_b1_n848 chk_klMinTree880_t0_b1_n852

private theorem chk_klMinTree880_t0_b1_n854 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 61 klMinTree880_t0_b1_n854 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n827 chk_klMinTree880_t0_b1_n840 chk_klMinTree880_t0_b1_n853

private theorem chk_klMinTree880_t0_p120 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 7 klMinTree880_t0_p120 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n774 chk_klMinTree880_t0_b1_n814 chk_klMinTree880_t0_b1_n854

/-- Verified `klMinCheckSub0` certificate shard `ZeroH` (`54,210` leaves). -/
theorem klMinTree880_checkZeroH :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 22 klMinTree880_t0_p112 = true ∧
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 7 klMinTree880_t0_p120 = true :=
  ⟨chk_klMinTree880_t0_p112, chk_klMinTree880_t0_p120⟩

end
