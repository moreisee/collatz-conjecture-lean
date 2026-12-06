module

public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeZero
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeTwo

/-!
# Krasikov–Lagarias `γ = 22/25 = 0.880` Check Shard `TwoC`

Kernel-verified `klMinCheckSub2` leaf-inequality shard covering `2` depth-3 subtrees
(`p012`, `p020`; `55,250` leaves) of `klMinTree880_t2`.
-/

@[expose] public section

private theorem chk_klMinTree880_t2_b0_c606 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 21 klMinTree880_t2_b0_c606 = true := rfl

private theorem chk_klMinTree880_t2_b0_c607 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 750 klMinTree880_t2_b0_c607 = true := rfl

private theorem chk_klMinTree880_t2_b0_c608 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1479 klMinTree880_t2_b0_c608 = true := rfl

private theorem chk_klMinTree880_t2_b0_n609 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 21 klMinTree880_t2_b0_n609 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c606 chk_klMinTree880_t2_b0_c607 chk_klMinTree880_t2_b0_c608

private theorem chk_klMinTree880_t2_b0_c610 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 264 klMinTree880_t2_b0_c610 = true := rfl

private theorem chk_klMinTree880_t2_b0_c611 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 993 klMinTree880_t2_b0_c611 = true := rfl

private theorem chk_klMinTree880_t2_b0_c612 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1722 klMinTree880_t2_b0_c612 = true := rfl

private theorem chk_klMinTree880_t2_b0_n613 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 264 klMinTree880_t2_b0_n613 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c610 chk_klMinTree880_t2_b0_c611 chk_klMinTree880_t2_b0_c612

private theorem chk_klMinTree880_t2_b0_c614 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 507 klMinTree880_t2_b0_c614 = true := rfl

private theorem chk_klMinTree880_t2_b0_c615 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1236 klMinTree880_t2_b0_c615 = true := rfl

private theorem chk_klMinTree880_t2_b0_c616 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1965 klMinTree880_t2_b0_c616 = true := rfl

private theorem chk_klMinTree880_t2_b0_n617 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 507 klMinTree880_t2_b0_n617 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c614 chk_klMinTree880_t2_b0_c615 chk_klMinTree880_t2_b0_c616

private theorem chk_klMinTree880_t2_b0_n618 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 21 klMinTree880_t2_b0_n618 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n609 chk_klMinTree880_t2_b0_n613 chk_klMinTree880_t2_b0_n617

private theorem chk_klMinTree880_t2_b0_c619 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 102 klMinTree880_t2_b0_c619 = true := rfl

private theorem chk_klMinTree880_t2_b0_c620 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 831 klMinTree880_t2_b0_c620 = true := rfl

private theorem chk_klMinTree880_t2_b0_c621 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1560 klMinTree880_t2_b0_c621 = true := rfl

private theorem chk_klMinTree880_t2_b0_n622 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 102 klMinTree880_t2_b0_n622 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c619 chk_klMinTree880_t2_b0_c620 chk_klMinTree880_t2_b0_c621

private theorem chk_klMinTree880_t2_b0_c623 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 345 klMinTree880_t2_b0_c623 = true := rfl

private theorem chk_klMinTree880_t2_b0_c624 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1074 klMinTree880_t2_b0_c624 = true := rfl

private theorem chk_klMinTree880_t2_b0_c625 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1803 klMinTree880_t2_b0_c625 = true := rfl

private theorem chk_klMinTree880_t2_b0_n626 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 345 klMinTree880_t2_b0_n626 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c623 chk_klMinTree880_t2_b0_c624 chk_klMinTree880_t2_b0_c625

private theorem chk_klMinTree880_t2_b0_c627 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 588 klMinTree880_t2_b0_c627 = true := rfl

private theorem chk_klMinTree880_t2_b0_c628 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1317 klMinTree880_t2_b0_c628 = true := rfl

private theorem chk_klMinTree880_t2_b0_c629 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2046 klMinTree880_t2_b0_c629 = true := rfl

private theorem chk_klMinTree880_t2_b0_n630 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 588 klMinTree880_t2_b0_n630 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c627 chk_klMinTree880_t2_b0_c628 chk_klMinTree880_t2_b0_c629

private theorem chk_klMinTree880_t2_b0_n631 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 102 klMinTree880_t2_b0_n631 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n622 chk_klMinTree880_t2_b0_n626 chk_klMinTree880_t2_b0_n630

private theorem chk_klMinTree880_t2_b0_c632 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 183 klMinTree880_t2_b0_c632 = true := rfl

private theorem chk_klMinTree880_t2_b0_c633 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 912 klMinTree880_t2_b0_c633 = true := rfl

private theorem chk_klMinTree880_t2_b0_c634 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1641 klMinTree880_t2_b0_c634 = true := rfl

private theorem chk_klMinTree880_t2_b0_n635 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 183 klMinTree880_t2_b0_n635 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c632 chk_klMinTree880_t2_b0_c633 chk_klMinTree880_t2_b0_c634

private theorem chk_klMinTree880_t2_b0_c636 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 426 klMinTree880_t2_b0_c636 = true := rfl

private theorem chk_klMinTree880_t2_b0_c637 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1155 klMinTree880_t2_b0_c637 = true := rfl

private theorem chk_klMinTree880_t2_b0_c638 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1884 klMinTree880_t2_b0_c638 = true := rfl

private theorem chk_klMinTree880_t2_b0_n639 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 426 klMinTree880_t2_b0_n639 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c636 chk_klMinTree880_t2_b0_c637 chk_klMinTree880_t2_b0_c638

private theorem chk_klMinTree880_t2_b0_c640 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 669 klMinTree880_t2_b0_c640 = true := rfl

private theorem chk_klMinTree880_t2_b0_c641 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1398 klMinTree880_t2_b0_c641 = true := rfl

private theorem chk_klMinTree880_t2_b0_c642 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2127 klMinTree880_t2_b0_c642 = true := rfl

private theorem chk_klMinTree880_t2_b0_n643 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 669 klMinTree880_t2_b0_n643 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c640 chk_klMinTree880_t2_b0_c641 chk_klMinTree880_t2_b0_c642

private theorem chk_klMinTree880_t2_b0_n644 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 183 klMinTree880_t2_b0_n644 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n635 chk_klMinTree880_t2_b0_n639 chk_klMinTree880_t2_b0_n643

private theorem chk_klMinTree880_t2_b0_n645 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 21 klMinTree880_t2_b0_n645 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n618 chk_klMinTree880_t2_b0_n631 chk_klMinTree880_t2_b0_n644

private theorem chk_klMinTree880_t2_b0_c646 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 48 klMinTree880_t2_b0_c646 = true := rfl

private theorem chk_klMinTree880_t2_b0_c647 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 777 klMinTree880_t2_b0_c647 = true := rfl

private theorem chk_klMinTree880_t2_b0_c648 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1506 klMinTree880_t2_b0_c648 = true := rfl

private theorem chk_klMinTree880_t2_b0_n649 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 48 klMinTree880_t2_b0_n649 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c646 chk_klMinTree880_t2_b0_c647 chk_klMinTree880_t2_b0_c648

private theorem chk_klMinTree880_t2_b0_c650 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 291 klMinTree880_t2_b0_c650 = true := rfl

private theorem chk_klMinTree880_t2_b0_c651 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1020 klMinTree880_t2_b0_c651 = true := rfl

private theorem chk_klMinTree880_t2_b0_c652 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1749 klMinTree880_t2_b0_c652 = true := rfl

private theorem chk_klMinTree880_t2_b0_n653 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 291 klMinTree880_t2_b0_n653 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c650 chk_klMinTree880_t2_b0_c651 chk_klMinTree880_t2_b0_c652

private theorem chk_klMinTree880_t2_b0_c654 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 534 klMinTree880_t2_b0_c654 = true := rfl

private theorem chk_klMinTree880_t2_b0_c655 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1263 klMinTree880_t2_b0_c655 = true := rfl

private theorem chk_klMinTree880_t2_b0_c656 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1992 klMinTree880_t2_b0_c656 = true := rfl

private theorem chk_klMinTree880_t2_b0_n657 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 534 klMinTree880_t2_b0_n657 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c654 chk_klMinTree880_t2_b0_c655 chk_klMinTree880_t2_b0_c656

private theorem chk_klMinTree880_t2_b0_n658 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 48 klMinTree880_t2_b0_n658 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n649 chk_klMinTree880_t2_b0_n653 chk_klMinTree880_t2_b0_n657

private theorem chk_klMinTree880_t2_b0_c659 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 129 klMinTree880_t2_b0_c659 = true := rfl

private theorem chk_klMinTree880_t2_b0_c660 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 858 klMinTree880_t2_b0_c660 = true := rfl

private theorem chk_klMinTree880_t2_b0_c661 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1587 klMinTree880_t2_b0_c661 = true := rfl

private theorem chk_klMinTree880_t2_b0_n662 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 129 klMinTree880_t2_b0_n662 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c659 chk_klMinTree880_t2_b0_c660 chk_klMinTree880_t2_b0_c661

private theorem chk_klMinTree880_t2_b0_c663 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 372 klMinTree880_t2_b0_c663 = true := rfl

private theorem chk_klMinTree880_t2_b0_c664 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1101 klMinTree880_t2_b0_c664 = true := rfl

private theorem chk_klMinTree880_t2_b0_c665 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1830 klMinTree880_t2_b0_c665 = true := rfl

private theorem chk_klMinTree880_t2_b0_n666 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 372 klMinTree880_t2_b0_n666 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c663 chk_klMinTree880_t2_b0_c664 chk_klMinTree880_t2_b0_c665

private theorem chk_klMinTree880_t2_b0_c667 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 615 klMinTree880_t2_b0_c667 = true := rfl

private theorem chk_klMinTree880_t2_b0_c668 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1344 klMinTree880_t2_b0_c668 = true := rfl

private theorem chk_klMinTree880_t2_b0_c669 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2073 klMinTree880_t2_b0_c669 = true := rfl

private theorem chk_klMinTree880_t2_b0_n670 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 615 klMinTree880_t2_b0_n670 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c667 chk_klMinTree880_t2_b0_c668 chk_klMinTree880_t2_b0_c669

private theorem chk_klMinTree880_t2_b0_n671 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 129 klMinTree880_t2_b0_n671 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n662 chk_klMinTree880_t2_b0_n666 chk_klMinTree880_t2_b0_n670

private theorem chk_klMinTree880_t2_b0_c672 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 210 klMinTree880_t2_b0_c672 = true := rfl

private theorem chk_klMinTree880_t2_b0_c673 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 939 klMinTree880_t2_b0_c673 = true := rfl

private theorem chk_klMinTree880_t2_b0_c674 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1668 klMinTree880_t2_b0_c674 = true := rfl

private theorem chk_klMinTree880_t2_b0_n675 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 210 klMinTree880_t2_b0_n675 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c672 chk_klMinTree880_t2_b0_c673 chk_klMinTree880_t2_b0_c674

private theorem chk_klMinTree880_t2_b0_c676 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 453 klMinTree880_t2_b0_c676 = true := rfl

private theorem chk_klMinTree880_t2_b0_c677 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1182 klMinTree880_t2_b0_c677 = true := rfl

private theorem chk_klMinTree880_t2_b0_c678 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1911 klMinTree880_t2_b0_c678 = true := rfl

private theorem chk_klMinTree880_t2_b0_n679 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 453 klMinTree880_t2_b0_n679 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c676 chk_klMinTree880_t2_b0_c677 chk_klMinTree880_t2_b0_c678

private theorem chk_klMinTree880_t2_b0_c680 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 696 klMinTree880_t2_b0_c680 = true := rfl

private theorem chk_klMinTree880_t2_b0_c681 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1425 klMinTree880_t2_b0_c681 = true := rfl

private theorem chk_klMinTree880_t2_b0_c682 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2154 klMinTree880_t2_b0_c682 = true := rfl

private theorem chk_klMinTree880_t2_b0_n683 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 696 klMinTree880_t2_b0_n683 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c680 chk_klMinTree880_t2_b0_c681 chk_klMinTree880_t2_b0_c682

private theorem chk_klMinTree880_t2_b0_n684 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 210 klMinTree880_t2_b0_n684 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n675 chk_klMinTree880_t2_b0_n679 chk_klMinTree880_t2_b0_n683

private theorem chk_klMinTree880_t2_b0_n685 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 48 klMinTree880_t2_b0_n685 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n658 chk_klMinTree880_t2_b0_n671 chk_klMinTree880_t2_b0_n684

private theorem chk_klMinTree880_t2_b0_c686 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 75 klMinTree880_t2_b0_c686 = true := rfl

private theorem chk_klMinTree880_t2_b0_c687 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 804 klMinTree880_t2_b0_c687 = true := rfl

private theorem chk_klMinTree880_t2_b0_c688 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1533 klMinTree880_t2_b0_c688 = true := rfl

private theorem chk_klMinTree880_t2_b0_n689 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 75 klMinTree880_t2_b0_n689 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c686 chk_klMinTree880_t2_b0_c687 chk_klMinTree880_t2_b0_c688

private theorem chk_klMinTree880_t2_b0_c690 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 318 klMinTree880_t2_b0_c690 = true := rfl

private theorem chk_klMinTree880_t2_b0_c691 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1047 klMinTree880_t2_b0_c691 = true := rfl

private theorem chk_klMinTree880_t2_b0_c692 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1776 klMinTree880_t2_b0_c692 = true := rfl

private theorem chk_klMinTree880_t2_b0_n693 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 318 klMinTree880_t2_b0_n693 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c690 chk_klMinTree880_t2_b0_c691 chk_klMinTree880_t2_b0_c692

private theorem chk_klMinTree880_t2_b0_c694 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 561 klMinTree880_t2_b0_c694 = true := rfl

private theorem chk_klMinTree880_t2_b0_c695 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1290 klMinTree880_t2_b0_c695 = true := rfl

private theorem chk_klMinTree880_t2_b0_c696 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2019 klMinTree880_t2_b0_c696 = true := rfl

private theorem chk_klMinTree880_t2_b0_n697 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 561 klMinTree880_t2_b0_n697 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c694 chk_klMinTree880_t2_b0_c695 chk_klMinTree880_t2_b0_c696

private theorem chk_klMinTree880_t2_b0_n698 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 75 klMinTree880_t2_b0_n698 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n689 chk_klMinTree880_t2_b0_n693 chk_klMinTree880_t2_b0_n697

private theorem chk_klMinTree880_t2_b0_c699 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 156 klMinTree880_t2_b0_c699 = true := rfl

private theorem chk_klMinTree880_t2_b0_c700 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 885 klMinTree880_t2_b0_c700 = true := rfl

private theorem chk_klMinTree880_t2_b0_c701 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1614 klMinTree880_t2_b0_c701 = true := rfl

private theorem chk_klMinTree880_t2_b0_n702 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 156 klMinTree880_t2_b0_n702 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c699 chk_klMinTree880_t2_b0_c700 chk_klMinTree880_t2_b0_c701

private theorem chk_klMinTree880_t2_b0_c703 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 399 klMinTree880_t2_b0_c703 = true := rfl

private theorem chk_klMinTree880_t2_b0_c704 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1128 klMinTree880_t2_b0_c704 = true := rfl

private theorem chk_klMinTree880_t2_b0_c705 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1857 klMinTree880_t2_b0_c705 = true := rfl

private theorem chk_klMinTree880_t2_b0_n706 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 399 klMinTree880_t2_b0_n706 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c703 chk_klMinTree880_t2_b0_c704 chk_klMinTree880_t2_b0_c705

private theorem chk_klMinTree880_t2_b0_c707 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 642 klMinTree880_t2_b0_c707 = true := rfl

private theorem chk_klMinTree880_t2_b0_c708 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1371 klMinTree880_t2_b0_c708 = true := rfl

private theorem chk_klMinTree880_t2_b0_c709 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2100 klMinTree880_t2_b0_c709 = true := rfl

private theorem chk_klMinTree880_t2_b0_n710 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 642 klMinTree880_t2_b0_n710 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c707 chk_klMinTree880_t2_b0_c708 chk_klMinTree880_t2_b0_c709

private theorem chk_klMinTree880_t2_b0_n711 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 156 klMinTree880_t2_b0_n711 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n702 chk_klMinTree880_t2_b0_n706 chk_klMinTree880_t2_b0_n710

private theorem chk_klMinTree880_t2_b0_c712 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 237 klMinTree880_t2_b0_c712 = true := rfl

private theorem chk_klMinTree880_t2_b0_c713 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 966 klMinTree880_t2_b0_c713 = true := rfl

private theorem chk_klMinTree880_t2_b0_c714 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1695 klMinTree880_t2_b0_c714 = true := rfl

private theorem chk_klMinTree880_t2_b0_n715 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 237 klMinTree880_t2_b0_n715 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c712 chk_klMinTree880_t2_b0_c713 chk_klMinTree880_t2_b0_c714

private theorem chk_klMinTree880_t2_b0_c716 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 480 klMinTree880_t2_b0_c716 = true := rfl

private theorem chk_klMinTree880_t2_b0_c717 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1209 klMinTree880_t2_b0_c717 = true := rfl

private theorem chk_klMinTree880_t2_b0_c718 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3396 klMinTree880_t2_b0_c718 = true := rfl

private theorem chk_klMinTree880_t2_b0_c719 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5583 klMinTree880_t2_b0_c719 = true := rfl

private theorem chk_klMinTree880_t2_b0_n720 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1209 klMinTree880_t2_b0_n720 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c717 chk_klMinTree880_t2_b0_c718 chk_klMinTree880_t2_b0_c719

private theorem chk_klMinTree880_t2_b0_c721 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1938 klMinTree880_t2_b0_c721 = true := rfl

private theorem chk_klMinTree880_t2_b0_n722 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 480 klMinTree880_t2_b0_n722 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c716 chk_klMinTree880_t2_b0_n720 chk_klMinTree880_t2_b0_c721

private theorem chk_klMinTree880_t2_b0_c723 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 723 klMinTree880_t2_b0_c723 = true := rfl

private theorem chk_klMinTree880_t2_b0_c724 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1452 klMinTree880_t2_b0_c724 = true := rfl

private theorem chk_klMinTree880_t2_b0_c725 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2181 klMinTree880_t2_b0_c725 = true := rfl

private theorem chk_klMinTree880_t2_b0_n726 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 723 klMinTree880_t2_b0_n726 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c723 chk_klMinTree880_t2_b0_c724 chk_klMinTree880_t2_b0_c725

private theorem chk_klMinTree880_t2_b0_n727 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 237 klMinTree880_t2_b0_n727 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n715 chk_klMinTree880_t2_b0_n722 chk_klMinTree880_t2_b0_n726

private theorem chk_klMinTree880_t2_b0_n728 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 75 klMinTree880_t2_b0_n728 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n698 chk_klMinTree880_t2_b0_n711 chk_klMinTree880_t2_b0_n727

private theorem chk_klMinTree880_t2_p012 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 21 klMinTree880_t2_p012 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n645 chk_klMinTree880_t2_b0_n685 chk_klMinTree880_t2_b0_n728

private theorem chk_klMinTree880_t2_b0_c729 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 6 klMinTree880_t2_b0_c729 = true := rfl

private theorem chk_klMinTree880_t2_b0_c730 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 735 klMinTree880_t2_b0_c730 = true := rfl

private theorem chk_klMinTree880_t2_b0_c731 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1464 klMinTree880_t2_b0_c731 = true := rfl

private theorem chk_klMinTree880_t2_b0_n732 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 6 klMinTree880_t2_b0_n732 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c729 chk_klMinTree880_t2_b0_c730 chk_klMinTree880_t2_b0_c731

private theorem chk_klMinTree880_t2_b0_c733 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 249 klMinTree880_t2_b0_c733 = true := rfl

private theorem chk_klMinTree880_t2_b0_c734 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 978 klMinTree880_t2_b0_c734 = true := rfl

private theorem chk_klMinTree880_t2_b0_c735 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1707 klMinTree880_t2_b0_c735 = true := rfl

private theorem chk_klMinTree880_t2_b0_n736 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 249 klMinTree880_t2_b0_n736 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c733 chk_klMinTree880_t2_b0_c734 chk_klMinTree880_t2_b0_c735

private theorem chk_klMinTree880_t2_b0_c737 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 492 klMinTree880_t2_b0_c737 = true := rfl

private theorem chk_klMinTree880_t2_b0_c738 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1221 klMinTree880_t2_b0_c738 = true := rfl

private theorem chk_klMinTree880_t2_b0_c739 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1950 klMinTree880_t2_b0_c739 = true := rfl

private theorem chk_klMinTree880_t2_b0_n740 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 492 klMinTree880_t2_b0_n740 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c737 chk_klMinTree880_t2_b0_c738 chk_klMinTree880_t2_b0_c739

private theorem chk_klMinTree880_t2_b0_n741 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 6 klMinTree880_t2_b0_n741 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n732 chk_klMinTree880_t2_b0_n736 chk_klMinTree880_t2_b0_n740

private theorem chk_klMinTree880_t2_b0_c742 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 87 klMinTree880_t2_b0_c742 = true := rfl

private theorem chk_klMinTree880_t2_b0_c743 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 816 klMinTree880_t2_b0_c743 = true := rfl

private theorem chk_klMinTree880_t2_b0_c744 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1545 klMinTree880_t2_b0_c744 = true := rfl

private theorem chk_klMinTree880_t2_b0_c745 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3732 klMinTree880_t2_b0_c745 = true := rfl

private theorem chk_klMinTree880_t2_b0_c746 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5919 klMinTree880_t2_b0_c746 = true := rfl

private theorem chk_klMinTree880_t2_b0_n747 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1545 klMinTree880_t2_b0_n747 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c744 chk_klMinTree880_t2_b0_c745 chk_klMinTree880_t2_b0_c746

private theorem chk_klMinTree880_t2_b0_n748 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 87 klMinTree880_t2_b0_n748 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c742 chk_klMinTree880_t2_b0_c743 chk_klMinTree880_t2_b0_n747

private theorem chk_klMinTree880_t2_b0_c749 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 330 klMinTree880_t2_b0_c749 = true := rfl

private theorem chk_klMinTree880_t2_b0_c750 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1059 klMinTree880_t2_b0_c750 = true := rfl

private theorem chk_klMinTree880_t2_b0_c751 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1788 klMinTree880_t2_b0_c751 = true := rfl

private theorem chk_klMinTree880_t2_b0_n752 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 330 klMinTree880_t2_b0_n752 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c749 chk_klMinTree880_t2_b0_c750 chk_klMinTree880_t2_b0_c751

private theorem chk_klMinTree880_t2_b0_c753 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 573 klMinTree880_t2_b0_c753 = true := rfl

private theorem chk_klMinTree880_t2_b0_c754 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1302 klMinTree880_t2_b0_c754 = true := rfl

private theorem chk_klMinTree880_t2_b0_c755 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2031 klMinTree880_t2_b0_c755 = true := rfl

private theorem chk_klMinTree880_t2_b0_n756 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 573 klMinTree880_t2_b0_n756 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c753 chk_klMinTree880_t2_b0_c754 chk_klMinTree880_t2_b0_c755

private theorem chk_klMinTree880_t2_b0_n757 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 87 klMinTree880_t2_b0_n757 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n748 chk_klMinTree880_t2_b0_n752 chk_klMinTree880_t2_b0_n756

private theorem chk_klMinTree880_t2_b0_c758 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 168 klMinTree880_t2_b0_c758 = true := rfl

private theorem chk_klMinTree880_t2_b0_c759 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 897 klMinTree880_t2_b0_c759 = true := rfl

private theorem chk_klMinTree880_t2_b0_c760 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1626 klMinTree880_t2_b0_c760 = true := rfl

private theorem chk_klMinTree880_t2_b0_n761 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 168 klMinTree880_t2_b0_n761 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c758 chk_klMinTree880_t2_b0_c759 chk_klMinTree880_t2_b0_c760

private theorem chk_klMinTree880_t2_b0_c762 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 411 klMinTree880_t2_b0_c762 = true := rfl

private theorem chk_klMinTree880_t2_b0_c763 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1140 klMinTree880_t2_b0_c763 = true := rfl

private theorem chk_klMinTree880_t2_b0_c764 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1869 klMinTree880_t2_b0_c764 = true := rfl

private theorem chk_klMinTree880_t2_b0_n765 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 411 klMinTree880_t2_b0_n765 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c762 chk_klMinTree880_t2_b0_c763 chk_klMinTree880_t2_b0_c764

private theorem chk_klMinTree880_t2_b0_c766 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 654 klMinTree880_t2_b0_c766 = true := rfl

private theorem chk_klMinTree880_t2_b0_c767 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1383 klMinTree880_t2_b0_c767 = true := rfl

private theorem chk_klMinTree880_t2_b0_c768 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2112 klMinTree880_t2_b0_c768 = true := rfl

private theorem chk_klMinTree880_t2_b0_n769 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 654 klMinTree880_t2_b0_n769 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c766 chk_klMinTree880_t2_b0_c767 chk_klMinTree880_t2_b0_c768

private theorem chk_klMinTree880_t2_b0_n770 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 168 klMinTree880_t2_b0_n770 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n761 chk_klMinTree880_t2_b0_n765 chk_klMinTree880_t2_b0_n769

private theorem chk_klMinTree880_t2_b0_n771 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 6 klMinTree880_t2_b0_n771 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n741 chk_klMinTree880_t2_b0_n757 chk_klMinTree880_t2_b0_n770

private theorem chk_klMinTree880_t2_b0_c772 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 33 klMinTree880_t2_b0_c772 = true := rfl

private theorem chk_klMinTree880_t2_b0_c773 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 762 klMinTree880_t2_b0_c773 = true := rfl

private theorem chk_klMinTree880_t2_b0_c774 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1491 klMinTree880_t2_b0_c774 = true := rfl

private theorem chk_klMinTree880_t2_b0_n775 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 33 klMinTree880_t2_b0_n775 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c772 chk_klMinTree880_t2_b0_c773 chk_klMinTree880_t2_b0_c774

private theorem chk_klMinTree880_t2_b0_c776 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 276 klMinTree880_t2_b0_c776 = true := rfl

private theorem chk_klMinTree880_t2_b0_c777 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1005 klMinTree880_t2_b0_c777 = true := rfl

private theorem chk_klMinTree880_t2_b0_c778 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1734 klMinTree880_t2_b0_c778 = true := rfl

private theorem chk_klMinTree880_t2_b0_n779 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 276 klMinTree880_t2_b0_n779 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c776 chk_klMinTree880_t2_b0_c777 chk_klMinTree880_t2_b0_c778

private theorem chk_klMinTree880_t2_b0_c780 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 519 klMinTree880_t2_b0_c780 = true := rfl

private theorem chk_klMinTree880_t2_b0_c781 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1248 klMinTree880_t2_b0_c781 = true := rfl

private theorem chk_klMinTree880_t2_b0_c782 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1977 klMinTree880_t2_b0_c782 = true := rfl

private theorem chk_klMinTree880_t2_b0_n783 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 519 klMinTree880_t2_b0_n783 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c780 chk_klMinTree880_t2_b0_c781 chk_klMinTree880_t2_b0_c782

private theorem chk_klMinTree880_t2_b0_n784 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 33 klMinTree880_t2_b0_n784 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n775 chk_klMinTree880_t2_b0_n779 chk_klMinTree880_t2_b0_n783

private theorem chk_klMinTree880_t2_b0_c785 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 114 klMinTree880_t2_b0_c785 = true := rfl

private theorem chk_klMinTree880_t2_b0_c786 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 843 klMinTree880_t2_b0_c786 = true := rfl

private theorem chk_klMinTree880_t2_b0_c787 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3030 klMinTree880_t2_b0_c787 = true := rfl

private theorem chk_klMinTree880_t2_b0_c788 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5217 klMinTree880_t2_b0_c788 = true := rfl

private theorem chk_klMinTree880_t2_b0_n789 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 843 klMinTree880_t2_b0_n789 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c786 chk_klMinTree880_t2_b0_c787 chk_klMinTree880_t2_b0_c788

private theorem chk_klMinTree880_t2_b0_c790 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1572 klMinTree880_t2_b0_c790 = true := rfl

private theorem chk_klMinTree880_t2_b0_n791 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 114 klMinTree880_t2_b0_n791 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c785 chk_klMinTree880_t2_b0_n789 chk_klMinTree880_t2_b0_c790

private theorem chk_klMinTree880_t2_b0_c792 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 357 klMinTree880_t2_b0_c792 = true := rfl

private theorem chk_klMinTree880_t2_b0_c793 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1086 klMinTree880_t2_b0_c793 = true := rfl

private theorem chk_klMinTree880_t2_b0_c794 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1815 klMinTree880_t2_b0_c794 = true := rfl

private theorem chk_klMinTree880_t2_b0_n795 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 357 klMinTree880_t2_b0_n795 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c792 chk_klMinTree880_t2_b0_c793 chk_klMinTree880_t2_b0_c794

private theorem chk_klMinTree880_t2_b0_c796 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 600 klMinTree880_t2_b0_c796 = true := rfl

private theorem chk_klMinTree880_t2_b0_c797 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1329 klMinTree880_t2_b0_c797 = true := rfl

private theorem chk_klMinTree880_t2_b0_c798 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2058 klMinTree880_t2_b0_c798 = true := rfl

private theorem chk_klMinTree880_t2_b0_n799 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 600 klMinTree880_t2_b0_n799 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c796 chk_klMinTree880_t2_b0_c797 chk_klMinTree880_t2_b0_c798

private theorem chk_klMinTree880_t2_b0_n800 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 114 klMinTree880_t2_b0_n800 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n791 chk_klMinTree880_t2_b0_n795 chk_klMinTree880_t2_b0_n799

private theorem chk_klMinTree880_t2_b0_c801 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 195 klMinTree880_t2_b0_c801 = true := rfl

private theorem chk_klMinTree880_t2_b0_c802 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 924 klMinTree880_t2_b0_c802 = true := rfl

private theorem chk_klMinTree880_t2_b0_c803 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1653 klMinTree880_t2_b0_c803 = true := rfl

private theorem chk_klMinTree880_t2_b0_n804 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 195 klMinTree880_t2_b0_n804 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c801 chk_klMinTree880_t2_b0_c802 chk_klMinTree880_t2_b0_c803

private theorem chk_klMinTree880_t2_b0_c805 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 438 klMinTree880_t2_b0_c805 = true := rfl

private theorem chk_klMinTree880_t2_b0_c806 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1167 klMinTree880_t2_b0_c806 = true := rfl

private theorem chk_klMinTree880_t2_b0_c807 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1896 klMinTree880_t2_b0_c807 = true := rfl

private theorem chk_klMinTree880_t2_b0_n808 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 438 klMinTree880_t2_b0_n808 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c805 chk_klMinTree880_t2_b0_c806 chk_klMinTree880_t2_b0_c807

private theorem chk_klMinTree880_t2_b0_c809 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 681 klMinTree880_t2_b0_c809 = true := rfl

private theorem chk_klMinTree880_t2_b0_c810 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1410 klMinTree880_t2_b0_c810 = true := rfl

private theorem chk_klMinTree880_t2_b0_c811 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2139 klMinTree880_t2_b0_c811 = true := rfl

private theorem chk_klMinTree880_t2_b0_n812 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 681 klMinTree880_t2_b0_n812 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c809 chk_klMinTree880_t2_b0_c810 chk_klMinTree880_t2_b0_c811

private theorem chk_klMinTree880_t2_b0_n813 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 195 klMinTree880_t2_b0_n813 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n804 chk_klMinTree880_t2_b0_n808 chk_klMinTree880_t2_b0_n812

private theorem chk_klMinTree880_t2_b0_n814 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 33 klMinTree880_t2_b0_n814 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n784 chk_klMinTree880_t2_b0_n800 chk_klMinTree880_t2_b0_n813

private theorem chk_klMinTree880_t2_b0_c815 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 60 klMinTree880_t2_b0_c815 = true := rfl

private theorem chk_klMinTree880_t2_b0_c816 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 789 klMinTree880_t2_b0_c816 = true := rfl

private theorem chk_klMinTree880_t2_b0_c817 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1518 klMinTree880_t2_b0_c817 = true := rfl

private theorem chk_klMinTree880_t2_b0_n818 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 60 klMinTree880_t2_b0_n818 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c815 chk_klMinTree880_t2_b0_c816 chk_klMinTree880_t2_b0_c817

private theorem chk_klMinTree880_t2_b0_c819 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 303 klMinTree880_t2_b0_c819 = true := rfl

private theorem chk_klMinTree880_t2_b0_c820 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1032 klMinTree880_t2_b0_c820 = true := rfl

private theorem chk_klMinTree880_t2_b0_c821 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1761 klMinTree880_t2_b0_c821 = true := rfl

private theorem chk_klMinTree880_t2_b0_n822 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 303 klMinTree880_t2_b0_n822 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c819 chk_klMinTree880_t2_b0_c820 chk_klMinTree880_t2_b0_c821

private theorem chk_klMinTree880_t2_b0_c823 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 546 klMinTree880_t2_b0_c823 = true := rfl

private theorem chk_klMinTree880_t2_b0_c824 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1275 klMinTree880_t2_b0_c824 = true := rfl

private theorem chk_klMinTree880_t2_b0_c825 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2004 klMinTree880_t2_b0_c825 = true := rfl

private theorem chk_klMinTree880_t2_b0_n826 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 546 klMinTree880_t2_b0_n826 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c823 chk_klMinTree880_t2_b0_c824 chk_klMinTree880_t2_b0_c825

private theorem chk_klMinTree880_t2_b0_n827 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 60 klMinTree880_t2_b0_n827 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n818 chk_klMinTree880_t2_b0_n822 chk_klMinTree880_t2_b0_n826

private theorem chk_klMinTree880_t2_b0_c828 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 141 klMinTree880_t2_b0_c828 = true := rfl

private theorem chk_klMinTree880_t2_b0_c829 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 870 klMinTree880_t2_b0_c829 = true := rfl

private theorem chk_klMinTree880_t2_b0_c830 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1599 klMinTree880_t2_b0_c830 = true := rfl

private theorem chk_klMinTree880_t2_b0_n831 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 141 klMinTree880_t2_b0_n831 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c828 chk_klMinTree880_t2_b0_c829 chk_klMinTree880_t2_b0_c830

private theorem chk_klMinTree880_t2_b0_c832 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 384 klMinTree880_t2_b0_c832 = true := rfl

private theorem chk_klMinTree880_t2_b0_c833 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1113 klMinTree880_t2_b0_c833 = true := rfl

private theorem chk_klMinTree880_t2_b0_c834 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1842 klMinTree880_t2_b0_c834 = true := rfl

private theorem chk_klMinTree880_t2_b0_n835 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 384 klMinTree880_t2_b0_n835 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c832 chk_klMinTree880_t2_b0_c833 chk_klMinTree880_t2_b0_c834

private theorem chk_klMinTree880_t2_b0_c836 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 627 klMinTree880_t2_b0_c836 = true := rfl

private theorem chk_klMinTree880_t2_b0_c837 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1356 klMinTree880_t2_b0_c837 = true := rfl

private theorem chk_klMinTree880_t2_b0_c838 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2085 klMinTree880_t2_b0_c838 = true := rfl

private theorem chk_klMinTree880_t2_b0_n839 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 627 klMinTree880_t2_b0_n839 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c836 chk_klMinTree880_t2_b0_c837 chk_klMinTree880_t2_b0_c838

private theorem chk_klMinTree880_t2_b0_n840 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 141 klMinTree880_t2_b0_n840 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n831 chk_klMinTree880_t2_b0_n835 chk_klMinTree880_t2_b0_n839

private theorem chk_klMinTree880_t2_b0_c841 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 222 klMinTree880_t2_b0_c841 = true := rfl

private theorem chk_klMinTree880_t2_b0_c842 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 951 klMinTree880_t2_b0_c842 = true := rfl

private theorem chk_klMinTree880_t2_b0_c843 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1680 klMinTree880_t2_b0_c843 = true := rfl

private theorem chk_klMinTree880_t2_b0_n844 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 222 klMinTree880_t2_b0_n844 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c841 chk_klMinTree880_t2_b0_c842 chk_klMinTree880_t2_b0_c843

private theorem chk_klMinTree880_t2_b0_c845 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 465 klMinTree880_t2_b0_c845 = true := rfl

private theorem chk_klMinTree880_t2_b0_c846 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1194 klMinTree880_t2_b0_c846 = true := rfl

private theorem chk_klMinTree880_t2_b0_c847 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1923 klMinTree880_t2_b0_c847 = true := rfl

private theorem chk_klMinTree880_t2_b0_n848 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 465 klMinTree880_t2_b0_n848 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c845 chk_klMinTree880_t2_b0_c846 chk_klMinTree880_t2_b0_c847

private theorem chk_klMinTree880_t2_b0_c849 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 708 klMinTree880_t2_b0_c849 = true := rfl

private theorem chk_klMinTree880_t2_b0_c850 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1437 klMinTree880_t2_b0_c850 = true := rfl

private theorem chk_klMinTree880_t2_b0_c851 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2166 klMinTree880_t2_b0_c851 = true := rfl

private theorem chk_klMinTree880_t2_b0_n852 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 708 klMinTree880_t2_b0_n852 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c849 chk_klMinTree880_t2_b0_c850 chk_klMinTree880_t2_b0_c851

private theorem chk_klMinTree880_t2_b0_n853 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 222 klMinTree880_t2_b0_n853 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n844 chk_klMinTree880_t2_b0_n848 chk_klMinTree880_t2_b0_n852

private theorem chk_klMinTree880_t2_b0_n854 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 60 klMinTree880_t2_b0_n854 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n827 chk_klMinTree880_t2_b0_n840 chk_klMinTree880_t2_b0_n853

private theorem chk_klMinTree880_t2_p020 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 6 klMinTree880_t2_p020 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n771 chk_klMinTree880_t2_b0_n814 chk_klMinTree880_t2_b0_n854

/-- Verified `klMinCheckSub2` certificate shard `TwoC` (`55,250` leaves). -/
theorem klMinTree880_checkTwoC :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 21 klMinTree880_t2_p012 = true ∧
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 6 klMinTree880_t2_p020 = true :=
  ⟨chk_klMinTree880_t2_p012, chk_klMinTree880_t2_p020⟩

end
