module

public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeZero
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeTwo

/-!
# Krasikov–Lagarias `γ = 22/25 = 0.880` Check Shard `TwoL`

Kernel-verified `klMinCheckSub2` leaf-inequality shard covering `2` depth-3 subtrees
(`p212`, `p220`; `62,106` leaves) of `klMinTree880_t2`.
-/

@[expose] public section

private theorem chk_klMinTree880_t2_b2_c687 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 23 klMinTree880_t2_b2_c687 = true := rfl

private theorem chk_klMinTree880_t2_b2_c688 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 752 klMinTree880_t2_b2_c688 = true := rfl

private theorem chk_klMinTree880_t2_b2_c689 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1481 klMinTree880_t2_b2_c689 = true := rfl

private theorem chk_klMinTree880_t2_b2_n690 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 23 klMinTree880_t2_b2_n690 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c687 chk_klMinTree880_t2_b2_c688 chk_klMinTree880_t2_b2_c689

private theorem chk_klMinTree880_t2_b2_c691 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 266 klMinTree880_t2_b2_c691 = true := rfl

private theorem chk_klMinTree880_t2_b2_c692 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 995 klMinTree880_t2_b2_c692 = true := rfl

private theorem chk_klMinTree880_t2_b2_c693 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1724 klMinTree880_t2_b2_c693 = true := rfl

private theorem chk_klMinTree880_t2_b2_n694 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 266 klMinTree880_t2_b2_n694 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c691 chk_klMinTree880_t2_b2_c692 chk_klMinTree880_t2_b2_c693

private theorem chk_klMinTree880_t2_b2_c695 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 509 klMinTree880_t2_b2_c695 = true := rfl

private theorem chk_klMinTree880_t2_b2_c696 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1238 klMinTree880_t2_b2_c696 = true := rfl

private theorem chk_klMinTree880_t2_b2_c697 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1967 klMinTree880_t2_b2_c697 = true := rfl

private theorem chk_klMinTree880_t2_b2_n698 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 509 klMinTree880_t2_b2_n698 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c695 chk_klMinTree880_t2_b2_c696 chk_klMinTree880_t2_b2_c697

private theorem chk_klMinTree880_t2_b2_n699 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 23 klMinTree880_t2_b2_n699 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n690 chk_klMinTree880_t2_b2_n694 chk_klMinTree880_t2_b2_n698

private theorem chk_klMinTree880_t2_b2_c700 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 104 klMinTree880_t2_b2_c700 = true := rfl

private theorem chk_klMinTree880_t2_b2_c701 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 833 klMinTree880_t2_b2_c701 = true := rfl

private theorem chk_klMinTree880_t2_b2_c702 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1562 klMinTree880_t2_b2_c702 = true := rfl

private theorem chk_klMinTree880_t2_b2_n703 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 104 klMinTree880_t2_b2_n703 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c700 chk_klMinTree880_t2_b2_c701 chk_klMinTree880_t2_b2_c702

private theorem chk_klMinTree880_t2_b2_c704 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 347 klMinTree880_t2_b2_c704 = true := rfl

private theorem chk_klMinTree880_t2_b2_c705 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1076 klMinTree880_t2_b2_c705 = true := rfl

private theorem chk_klMinTree880_t2_b2_c706 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1805 klMinTree880_t2_b2_c706 = true := rfl

private theorem chk_klMinTree880_t2_b2_n707 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 347 klMinTree880_t2_b2_n707 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c704 chk_klMinTree880_t2_b2_c705 chk_klMinTree880_t2_b2_c706

private theorem chk_klMinTree880_t2_b2_c708 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 590 klMinTree880_t2_b2_c708 = true := rfl

private theorem chk_klMinTree880_t2_b2_c709 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1319 klMinTree880_t2_b2_c709 = true := rfl

private theorem chk_klMinTree880_t2_b2_c710 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2048 klMinTree880_t2_b2_c710 = true := rfl

private theorem chk_klMinTree880_t2_b2_n711 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 590 klMinTree880_t2_b2_n711 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c708 chk_klMinTree880_t2_b2_c709 chk_klMinTree880_t2_b2_c710

private theorem chk_klMinTree880_t2_b2_n712 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 104 klMinTree880_t2_b2_n712 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n703 chk_klMinTree880_t2_b2_n707 chk_klMinTree880_t2_b2_n711

private theorem chk_klMinTree880_t2_b2_c713 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 185 klMinTree880_t2_b2_c713 = true := rfl

private theorem chk_klMinTree880_t2_b2_c714 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 914 klMinTree880_t2_b2_c714 = true := rfl

private theorem chk_klMinTree880_t2_b2_c715 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1643 klMinTree880_t2_b2_c715 = true := rfl

private theorem chk_klMinTree880_t2_b2_n716 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 185 klMinTree880_t2_b2_n716 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c713 chk_klMinTree880_t2_b2_c714 chk_klMinTree880_t2_b2_c715

private theorem chk_klMinTree880_t2_b2_c717 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 428 klMinTree880_t2_b2_c717 = true := rfl

private theorem chk_klMinTree880_t2_b2_c718 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1157 klMinTree880_t2_b2_c718 = true := rfl

private theorem chk_klMinTree880_t2_b2_c719 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1886 klMinTree880_t2_b2_c719 = true := rfl

private theorem chk_klMinTree880_t2_b2_n720 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 428 klMinTree880_t2_b2_n720 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c717 chk_klMinTree880_t2_b2_c718 chk_klMinTree880_t2_b2_c719

private theorem chk_klMinTree880_t2_b2_c721 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 671 klMinTree880_t2_b2_c721 = true := rfl

private theorem chk_klMinTree880_t2_b2_c722 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1400 klMinTree880_t2_b2_c722 = true := rfl

private theorem chk_klMinTree880_t2_b2_c723 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2129 klMinTree880_t2_b2_c723 = true := rfl

private theorem chk_klMinTree880_t2_b2_n724 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 671 klMinTree880_t2_b2_n724 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c721 chk_klMinTree880_t2_b2_c722 chk_klMinTree880_t2_b2_c723

private theorem chk_klMinTree880_t2_b2_n725 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 185 klMinTree880_t2_b2_n725 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n716 chk_klMinTree880_t2_b2_n720 chk_klMinTree880_t2_b2_n724

private theorem chk_klMinTree880_t2_b2_n726 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 23 klMinTree880_t2_b2_n726 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n699 chk_klMinTree880_t2_b2_n712 chk_klMinTree880_t2_b2_n725

private theorem chk_klMinTree880_t2_b2_c727 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 50 klMinTree880_t2_b2_c727 = true := rfl

private theorem chk_klMinTree880_t2_b2_c728 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 779 klMinTree880_t2_b2_c728 = true := rfl

private theorem chk_klMinTree880_t2_b2_c729 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1508 klMinTree880_t2_b2_c729 = true := rfl

private theorem chk_klMinTree880_t2_b2_n730 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 50 klMinTree880_t2_b2_n730 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c727 chk_klMinTree880_t2_b2_c728 chk_klMinTree880_t2_b2_c729

private theorem chk_klMinTree880_t2_b2_c731 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 293 klMinTree880_t2_b2_c731 = true := rfl

private theorem chk_klMinTree880_t2_b2_c732 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1022 klMinTree880_t2_b2_c732 = true := rfl

private theorem chk_klMinTree880_t2_b2_c733 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1751 klMinTree880_t2_b2_c733 = true := rfl

private theorem chk_klMinTree880_t2_b2_n734 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 293 klMinTree880_t2_b2_n734 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c731 chk_klMinTree880_t2_b2_c732 chk_klMinTree880_t2_b2_c733

private theorem chk_klMinTree880_t2_b2_c735 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 536 klMinTree880_t2_b2_c735 = true := rfl

private theorem chk_klMinTree880_t2_b2_c736 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1265 klMinTree880_t2_b2_c736 = true := rfl

private theorem chk_klMinTree880_t2_b2_c737 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1994 klMinTree880_t2_b2_c737 = true := rfl

private theorem chk_klMinTree880_t2_b2_n738 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 536 klMinTree880_t2_b2_n738 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c735 chk_klMinTree880_t2_b2_c736 chk_klMinTree880_t2_b2_c737

private theorem chk_klMinTree880_t2_b2_n739 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 50 klMinTree880_t2_b2_n739 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n730 chk_klMinTree880_t2_b2_n734 chk_klMinTree880_t2_b2_n738

private theorem chk_klMinTree880_t2_b2_c740 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 131 klMinTree880_t2_b2_c740 = true := rfl

private theorem chk_klMinTree880_t2_b2_c741 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 860 klMinTree880_t2_b2_c741 = true := rfl

private theorem chk_klMinTree880_t2_b2_c742 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1589 klMinTree880_t2_b2_c742 = true := rfl

private theorem chk_klMinTree880_t2_b2_n743 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 131 klMinTree880_t2_b2_n743 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c740 chk_klMinTree880_t2_b2_c741 chk_klMinTree880_t2_b2_c742

private theorem chk_klMinTree880_t2_b2_c744 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 374 klMinTree880_t2_b2_c744 = true := rfl

private theorem chk_klMinTree880_t2_b2_c745 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1103 klMinTree880_t2_b2_c745 = true := rfl

private theorem chk_klMinTree880_t2_b2_c746 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1832 klMinTree880_t2_b2_c746 = true := rfl

private theorem chk_klMinTree880_t2_b2_n747 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 374 klMinTree880_t2_b2_n747 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c744 chk_klMinTree880_t2_b2_c745 chk_klMinTree880_t2_b2_c746

private theorem chk_klMinTree880_t2_b2_c748 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 617 klMinTree880_t2_b2_c748 = true := rfl

private theorem chk_klMinTree880_t2_b2_c749 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1346 klMinTree880_t2_b2_c749 = true := rfl

private theorem chk_klMinTree880_t2_b2_c750 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2075 klMinTree880_t2_b2_c750 = true := rfl

private theorem chk_klMinTree880_t2_b2_n751 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 617 klMinTree880_t2_b2_n751 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c748 chk_klMinTree880_t2_b2_c749 chk_klMinTree880_t2_b2_c750

private theorem chk_klMinTree880_t2_b2_n752 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 131 klMinTree880_t2_b2_n752 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n743 chk_klMinTree880_t2_b2_n747 chk_klMinTree880_t2_b2_n751

private theorem chk_klMinTree880_t2_b2_c753 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 212 klMinTree880_t2_b2_c753 = true := rfl

private theorem chk_klMinTree880_t2_b2_c754 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 941 klMinTree880_t2_b2_c754 = true := rfl

private theorem chk_klMinTree880_t2_b2_c755 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1670 klMinTree880_t2_b2_c755 = true := rfl

private theorem chk_klMinTree880_t2_b2_n756 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 212 klMinTree880_t2_b2_n756 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c753 chk_klMinTree880_t2_b2_c754 chk_klMinTree880_t2_b2_c755

private theorem chk_klMinTree880_t2_b2_c757 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 455 klMinTree880_t2_b2_c757 = true := rfl

private theorem chk_klMinTree880_t2_b2_c758 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1184 klMinTree880_t2_b2_c758 = true := rfl

private theorem chk_klMinTree880_t2_b2_c759 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1913 klMinTree880_t2_b2_c759 = true := rfl

private theorem chk_klMinTree880_t2_b2_n760 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 455 klMinTree880_t2_b2_n760 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c757 chk_klMinTree880_t2_b2_c758 chk_klMinTree880_t2_b2_c759

private theorem chk_klMinTree880_t2_b2_c761 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 698 klMinTree880_t2_b2_c761 = true := rfl

private theorem chk_klMinTree880_t2_b2_c762 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1427 klMinTree880_t2_b2_c762 = true := rfl

private theorem chk_klMinTree880_t2_b2_c763 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2156 klMinTree880_t2_b2_c763 = true := rfl

private theorem chk_klMinTree880_t2_b2_n764 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 698 klMinTree880_t2_b2_n764 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c761 chk_klMinTree880_t2_b2_c762 chk_klMinTree880_t2_b2_c763

private theorem chk_klMinTree880_t2_b2_n765 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 212 klMinTree880_t2_b2_n765 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n756 chk_klMinTree880_t2_b2_n760 chk_klMinTree880_t2_b2_n764

private theorem chk_klMinTree880_t2_b2_n766 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 50 klMinTree880_t2_b2_n766 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n739 chk_klMinTree880_t2_b2_n752 chk_klMinTree880_t2_b2_n765

private theorem chk_klMinTree880_t2_b2_c767 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 77 klMinTree880_t2_b2_c767 = true := rfl

private theorem chk_klMinTree880_t2_b2_c768 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 806 klMinTree880_t2_b2_c768 = true := rfl

private theorem chk_klMinTree880_t2_b2_c769 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1535 klMinTree880_t2_b2_c769 = true := rfl

private theorem chk_klMinTree880_t2_b2_n770 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 77 klMinTree880_t2_b2_n770 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c767 chk_klMinTree880_t2_b2_c768 chk_klMinTree880_t2_b2_c769

private theorem chk_klMinTree880_t2_b2_c771 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 320 klMinTree880_t2_b2_c771 = true := rfl

private theorem chk_klMinTree880_t2_b2_c772 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1049 klMinTree880_t2_b2_c772 = true := rfl

private theorem chk_klMinTree880_t2_b2_c773 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1778 klMinTree880_t2_b2_c773 = true := rfl

private theorem chk_klMinTree880_t2_b2_n774 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 320 klMinTree880_t2_b2_n774 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c771 chk_klMinTree880_t2_b2_c772 chk_klMinTree880_t2_b2_c773

private theorem chk_klMinTree880_t2_b2_c775 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 563 klMinTree880_t2_b2_c775 = true := rfl

private theorem chk_klMinTree880_t2_b2_c776 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1292 klMinTree880_t2_b2_c776 = true := rfl

private theorem chk_klMinTree880_t2_b2_c777 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2021 klMinTree880_t2_b2_c777 = true := rfl

private theorem chk_klMinTree880_t2_b2_n778 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 563 klMinTree880_t2_b2_n778 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c775 chk_klMinTree880_t2_b2_c776 chk_klMinTree880_t2_b2_c777

private theorem chk_klMinTree880_t2_b2_n779 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 77 klMinTree880_t2_b2_n779 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n770 chk_klMinTree880_t2_b2_n774 chk_klMinTree880_t2_b2_n778

private theorem chk_klMinTree880_t2_b2_c780 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 158 klMinTree880_t2_b2_c780 = true := rfl

private theorem chk_klMinTree880_t2_b2_c781 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 887 klMinTree880_t2_b2_c781 = true := rfl

private theorem chk_klMinTree880_t2_b2_c782 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1616 klMinTree880_t2_b2_c782 = true := rfl

private theorem chk_klMinTree880_t2_b2_n783 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 158 klMinTree880_t2_b2_n783 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c780 chk_klMinTree880_t2_b2_c781 chk_klMinTree880_t2_b2_c782

private theorem chk_klMinTree880_t2_b2_c784 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 401 klMinTree880_t2_b2_c784 = true := rfl

private theorem chk_klMinTree880_t2_b2_c785 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1130 klMinTree880_t2_b2_c785 = true := rfl

private theorem chk_klMinTree880_t2_b2_c786 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1859 klMinTree880_t2_b2_c786 = true := rfl

private theorem chk_klMinTree880_t2_b2_n787 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 401 klMinTree880_t2_b2_n787 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c784 chk_klMinTree880_t2_b2_c785 chk_klMinTree880_t2_b2_c786

private theorem chk_klMinTree880_t2_b2_c788 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 644 klMinTree880_t2_b2_c788 = true := rfl

private theorem chk_klMinTree880_t2_b2_c789 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1373 klMinTree880_t2_b2_c789 = true := rfl

private theorem chk_klMinTree880_t2_b2_c790 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2102 klMinTree880_t2_b2_c790 = true := rfl

private theorem chk_klMinTree880_t2_b2_n791 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 644 klMinTree880_t2_b2_n791 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c788 chk_klMinTree880_t2_b2_c789 chk_klMinTree880_t2_b2_c790

private theorem chk_klMinTree880_t2_b2_n792 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 158 klMinTree880_t2_b2_n792 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n783 chk_klMinTree880_t2_b2_n787 chk_klMinTree880_t2_b2_n791

private theorem chk_klMinTree880_t2_b2_c793 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 239 klMinTree880_t2_b2_c793 = true := rfl

private theorem chk_klMinTree880_t2_b2_c794 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 968 klMinTree880_t2_b2_c794 = true := rfl

private theorem chk_klMinTree880_t2_b2_c795 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1697 klMinTree880_t2_b2_c795 = true := rfl

private theorem chk_klMinTree880_t2_b2_n796 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 239 klMinTree880_t2_b2_n796 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c793 chk_klMinTree880_t2_b2_c794 chk_klMinTree880_t2_b2_c795

private theorem chk_klMinTree880_t2_b2_c797 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 482 klMinTree880_t2_b2_c797 = true := rfl

private theorem chk_klMinTree880_t2_b2_c798 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1211 klMinTree880_t2_b2_c798 = true := rfl

private theorem chk_klMinTree880_t2_b2_c799 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1940 klMinTree880_t2_b2_c799 = true := rfl

private theorem chk_klMinTree880_t2_b2_n800 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 482 klMinTree880_t2_b2_n800 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c797 chk_klMinTree880_t2_b2_c798 chk_klMinTree880_t2_b2_c799

private theorem chk_klMinTree880_t2_b2_c801 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 725 klMinTree880_t2_b2_c801 = true := rfl

private theorem chk_klMinTree880_t2_b2_c802 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1454 klMinTree880_t2_b2_c802 = true := rfl

private theorem chk_klMinTree880_t2_b2_c803 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2183 klMinTree880_t2_b2_c803 = true := rfl

private theorem chk_klMinTree880_t2_b2_n804 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 725 klMinTree880_t2_b2_n804 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c801 chk_klMinTree880_t2_b2_c802 chk_klMinTree880_t2_b2_c803

private theorem chk_klMinTree880_t2_b2_n805 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 239 klMinTree880_t2_b2_n805 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n796 chk_klMinTree880_t2_b2_n800 chk_klMinTree880_t2_b2_n804

private theorem chk_klMinTree880_t2_b2_n806 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 77 klMinTree880_t2_b2_n806 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n779 chk_klMinTree880_t2_b2_n792 chk_klMinTree880_t2_b2_n805

private theorem chk_klMinTree880_t2_p212 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 23 klMinTree880_t2_p212 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n726 chk_klMinTree880_t2_b2_n766 chk_klMinTree880_t2_b2_n806

private theorem chk_klMinTree880_t2_b2_c807 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 8 klMinTree880_t2_b2_c807 = true := rfl

private theorem chk_klMinTree880_t2_b2_c808 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 737 klMinTree880_t2_b2_c808 = true := rfl

private theorem chk_klMinTree880_t2_b2_c809 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1466 klMinTree880_t2_b2_c809 = true := rfl

private theorem chk_klMinTree880_t2_b2_n810 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 8 klMinTree880_t2_b2_n810 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c807 chk_klMinTree880_t2_b2_c808 chk_klMinTree880_t2_b2_c809

private theorem chk_klMinTree880_t2_b2_c811 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 251 klMinTree880_t2_b2_c811 = true := rfl

private theorem chk_klMinTree880_t2_b2_c812 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 980 klMinTree880_t2_b2_c812 = true := rfl

private theorem chk_klMinTree880_t2_b2_c813 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1709 klMinTree880_t2_b2_c813 = true := rfl

private theorem chk_klMinTree880_t2_b2_n814 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 251 klMinTree880_t2_b2_n814 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c811 chk_klMinTree880_t2_b2_c812 chk_klMinTree880_t2_b2_c813

private theorem chk_klMinTree880_t2_b2_c815 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 494 klMinTree880_t2_b2_c815 = true := rfl

private theorem chk_klMinTree880_t2_b2_c816 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1223 klMinTree880_t2_b2_c816 = true := rfl

private theorem chk_klMinTree880_t2_b2_c817 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1952 klMinTree880_t2_b2_c817 = true := rfl

private theorem chk_klMinTree880_t2_b2_n818 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 494 klMinTree880_t2_b2_n818 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c815 chk_klMinTree880_t2_b2_c816 chk_klMinTree880_t2_b2_c817

private theorem chk_klMinTree880_t2_b2_n819 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 8 klMinTree880_t2_b2_n819 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n810 chk_klMinTree880_t2_b2_n814 chk_klMinTree880_t2_b2_n818

private theorem chk_klMinTree880_t2_b2_c820 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 89 klMinTree880_t2_b2_c820 = true := rfl

private theorem chk_klMinTree880_t2_b2_c821 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 818 klMinTree880_t2_b2_c821 = true := rfl

private theorem chk_klMinTree880_t2_b2_c822 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1547 klMinTree880_t2_b2_c822 = true := rfl

private theorem chk_klMinTree880_t2_b2_n823 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 89 klMinTree880_t2_b2_n823 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c820 chk_klMinTree880_t2_b2_c821 chk_klMinTree880_t2_b2_c822

private theorem chk_klMinTree880_t2_b2_c824 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 332 klMinTree880_t2_b2_c824 = true := rfl

private theorem chk_klMinTree880_t2_b2_c825 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1061 klMinTree880_t2_b2_c825 = true := rfl

private theorem chk_klMinTree880_t2_b2_c826 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1790 klMinTree880_t2_b2_c826 = true := rfl

private theorem chk_klMinTree880_t2_b2_c827 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3977 klMinTree880_t2_b2_c827 = true := rfl

private theorem chk_klMinTree880_t2_b2_c828 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 6164 klMinTree880_t2_b2_c828 = true := rfl

private theorem chk_klMinTree880_t2_b2_n829 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1790 klMinTree880_t2_b2_n829 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c826 chk_klMinTree880_t2_b2_c827 chk_klMinTree880_t2_b2_c828

private theorem chk_klMinTree880_t2_b2_n830 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 332 klMinTree880_t2_b2_n830 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c824 chk_klMinTree880_t2_b2_c825 chk_klMinTree880_t2_b2_n829

private theorem chk_klMinTree880_t2_b2_c831 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 575 klMinTree880_t2_b2_c831 = true := rfl

private theorem chk_klMinTree880_t2_b2_c832 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1304 klMinTree880_t2_b2_c832 = true := rfl

private theorem chk_klMinTree880_t2_b2_c833 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2033 klMinTree880_t2_b2_c833 = true := rfl

private theorem chk_klMinTree880_t2_b2_n834 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 575 klMinTree880_t2_b2_n834 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c831 chk_klMinTree880_t2_b2_c832 chk_klMinTree880_t2_b2_c833

private theorem chk_klMinTree880_t2_b2_n835 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 89 klMinTree880_t2_b2_n835 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n823 chk_klMinTree880_t2_b2_n830 chk_klMinTree880_t2_b2_n834

private theorem chk_klMinTree880_t2_b2_c836 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 170 klMinTree880_t2_b2_c836 = true := rfl

private theorem chk_klMinTree880_t2_b2_c837 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 899 klMinTree880_t2_b2_c837 = true := rfl

private theorem chk_klMinTree880_t2_b2_c838 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1628 klMinTree880_t2_b2_c838 = true := rfl

private theorem chk_klMinTree880_t2_b2_n839 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 170 klMinTree880_t2_b2_n839 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c836 chk_klMinTree880_t2_b2_c837 chk_klMinTree880_t2_b2_c838

private theorem chk_klMinTree880_t2_b2_c840 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 413 klMinTree880_t2_b2_c840 = true := rfl

private theorem chk_klMinTree880_t2_b2_c841 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1142 klMinTree880_t2_b2_c841 = true := rfl

private theorem chk_klMinTree880_t2_b2_c842 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1871 klMinTree880_t2_b2_c842 = true := rfl

private theorem chk_klMinTree880_t2_b2_n843 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 413 klMinTree880_t2_b2_n843 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c840 chk_klMinTree880_t2_b2_c841 chk_klMinTree880_t2_b2_c842

private theorem chk_klMinTree880_t2_b2_c844 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 656 klMinTree880_t2_b2_c844 = true := rfl

private theorem chk_klMinTree880_t2_b2_c845 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1385 klMinTree880_t2_b2_c845 = true := rfl

private theorem chk_klMinTree880_t2_b2_c846 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2114 klMinTree880_t2_b2_c846 = true := rfl

private theorem chk_klMinTree880_t2_b2_n847 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 656 klMinTree880_t2_b2_n847 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c844 chk_klMinTree880_t2_b2_c845 chk_klMinTree880_t2_b2_c846

private theorem chk_klMinTree880_t2_b2_n848 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 170 klMinTree880_t2_b2_n848 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n839 chk_klMinTree880_t2_b2_n843 chk_klMinTree880_t2_b2_n847

private theorem chk_klMinTree880_t2_b2_n849 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 8 klMinTree880_t2_b2_n849 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n819 chk_klMinTree880_t2_b2_n835 chk_klMinTree880_t2_b2_n848

private theorem chk_klMinTree880_t2_b2_c850 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 35 klMinTree880_t2_b2_c850 = true := rfl

private theorem chk_klMinTree880_t2_b2_c851 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 764 klMinTree880_t2_b2_c851 = true := rfl

private theorem chk_klMinTree880_t2_b2_c852 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1493 klMinTree880_t2_b2_c852 = true := rfl

private theorem chk_klMinTree880_t2_b2_n853 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 35 klMinTree880_t2_b2_n853 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c850 chk_klMinTree880_t2_b2_c851 chk_klMinTree880_t2_b2_c852

private theorem chk_klMinTree880_t2_b2_c854 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 278 klMinTree880_t2_b2_c854 = true := rfl

private theorem chk_klMinTree880_t2_b2_c855 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1007 klMinTree880_t2_b2_c855 = true := rfl

private theorem chk_klMinTree880_t2_b2_c856 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1736 klMinTree880_t2_b2_c856 = true := rfl

private theorem chk_klMinTree880_t2_b2_n857 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 278 klMinTree880_t2_b2_n857 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c854 chk_klMinTree880_t2_b2_c855 chk_klMinTree880_t2_b2_c856

private theorem chk_klMinTree880_t2_b2_c858 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 521 klMinTree880_t2_b2_c858 = true := rfl

private theorem chk_klMinTree880_t2_b2_c859 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1250 klMinTree880_t2_b2_c859 = true := rfl

private theorem chk_klMinTree880_t2_b2_c860 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1979 klMinTree880_t2_b2_c860 = true := rfl

private theorem chk_klMinTree880_t2_b2_n861 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 521 klMinTree880_t2_b2_n861 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c858 chk_klMinTree880_t2_b2_c859 chk_klMinTree880_t2_b2_c860

private theorem chk_klMinTree880_t2_b2_n862 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 35 klMinTree880_t2_b2_n862 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n853 chk_klMinTree880_t2_b2_n857 chk_klMinTree880_t2_b2_n861

private theorem chk_klMinTree880_t2_b2_c863 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 116 klMinTree880_t2_b2_c863 = true := rfl

private theorem chk_klMinTree880_t2_b2_c864 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 845 klMinTree880_t2_b2_c864 = true := rfl

private theorem chk_klMinTree880_t2_b2_c865 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1574 klMinTree880_t2_b2_c865 = true := rfl

private theorem chk_klMinTree880_t2_b2_n866 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 116 klMinTree880_t2_b2_n866 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c863 chk_klMinTree880_t2_b2_c864 chk_klMinTree880_t2_b2_c865

private theorem chk_klMinTree880_t2_b2_c867 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 359 klMinTree880_t2_b2_c867 = true := rfl

private theorem chk_klMinTree880_t2_b2_c868 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1088 klMinTree880_t2_b2_c868 = true := rfl

private theorem chk_klMinTree880_t2_b2_c869 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1817 klMinTree880_t2_b2_c869 = true := rfl

private theorem chk_klMinTree880_t2_b2_n870 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 359 klMinTree880_t2_b2_n870 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c867 chk_klMinTree880_t2_b2_c868 chk_klMinTree880_t2_b2_c869

private theorem chk_klMinTree880_t2_b2_c871 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 602 klMinTree880_t2_b2_c871 = true := rfl

private theorem chk_klMinTree880_t2_b2_c872 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2789 klMinTree880_t2_b2_c872 = true := rfl

private theorem chk_klMinTree880_t2_b2_c873 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4976 klMinTree880_t2_b2_c873 = true := rfl

private theorem chk_klMinTree880_t2_b2_n874 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 602 klMinTree880_t2_b2_n874 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c871 chk_klMinTree880_t2_b2_c872 chk_klMinTree880_t2_b2_c873

private theorem chk_klMinTree880_t2_b2_c875 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1331 klMinTree880_t2_b2_c875 = true := rfl

private theorem chk_klMinTree880_t2_b2_c876 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2060 klMinTree880_t2_b2_c876 = true := rfl

private theorem chk_klMinTree880_t2_b2_n877 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 602 klMinTree880_t2_b2_n877 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n874 chk_klMinTree880_t2_b2_c875 chk_klMinTree880_t2_b2_c876

private theorem chk_klMinTree880_t2_b2_n878 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 116 klMinTree880_t2_b2_n878 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n866 chk_klMinTree880_t2_b2_n870 chk_klMinTree880_t2_b2_n877

private theorem chk_klMinTree880_t2_b2_c879 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 197 klMinTree880_t2_b2_c879 = true := rfl

private theorem chk_klMinTree880_t2_b2_c880 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 926 klMinTree880_t2_b2_c880 = true := rfl

private theorem chk_klMinTree880_t2_b2_c881 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1655 klMinTree880_t2_b2_c881 = true := rfl

private theorem chk_klMinTree880_t2_b2_n882 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 197 klMinTree880_t2_b2_n882 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c879 chk_klMinTree880_t2_b2_c880 chk_klMinTree880_t2_b2_c881

private theorem chk_klMinTree880_t2_b2_c883 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 440 klMinTree880_t2_b2_c883 = true := rfl

private theorem chk_klMinTree880_t2_b2_c884 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1169 klMinTree880_t2_b2_c884 = true := rfl

private theorem chk_klMinTree880_t2_b2_c885 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1898 klMinTree880_t2_b2_c885 = true := rfl

private theorem chk_klMinTree880_t2_b2_n886 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 440 klMinTree880_t2_b2_n886 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c883 chk_klMinTree880_t2_b2_c884 chk_klMinTree880_t2_b2_c885

private theorem chk_klMinTree880_t2_b2_c887 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 683 klMinTree880_t2_b2_c887 = true := rfl

private theorem chk_klMinTree880_t2_b2_c888 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1412 klMinTree880_t2_b2_c888 = true := rfl

private theorem chk_klMinTree880_t2_b2_c889 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2141 klMinTree880_t2_b2_c889 = true := rfl

private theorem chk_klMinTree880_t2_b2_n890 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 683 klMinTree880_t2_b2_n890 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c887 chk_klMinTree880_t2_b2_c888 chk_klMinTree880_t2_b2_c889

private theorem chk_klMinTree880_t2_b2_n891 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 197 klMinTree880_t2_b2_n891 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n882 chk_klMinTree880_t2_b2_n886 chk_klMinTree880_t2_b2_n890

private theorem chk_klMinTree880_t2_b2_n892 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 35 klMinTree880_t2_b2_n892 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n862 chk_klMinTree880_t2_b2_n878 chk_klMinTree880_t2_b2_n891

private theorem chk_klMinTree880_t2_b2_c893 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 62 klMinTree880_t2_b2_c893 = true := rfl

private theorem chk_klMinTree880_t2_b2_c894 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 791 klMinTree880_t2_b2_c894 = true := rfl

private theorem chk_klMinTree880_t2_b2_c895 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2978 klMinTree880_t2_b2_c895 = true := rfl

private theorem chk_klMinTree880_t2_b2_c896 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5165 klMinTree880_t2_b2_c896 = true := rfl

private theorem chk_klMinTree880_t2_b2_n897 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 791 klMinTree880_t2_b2_n897 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c894 chk_klMinTree880_t2_b2_c895 chk_klMinTree880_t2_b2_c896

private theorem chk_klMinTree880_t2_b2_c898 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1520 klMinTree880_t2_b2_c898 = true := rfl

private theorem chk_klMinTree880_t2_b2_c899 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3707 klMinTree880_t2_b2_c899 = true := rfl

private theorem chk_klMinTree880_t2_b2_c900 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5894 klMinTree880_t2_b2_c900 = true := rfl

private theorem chk_klMinTree880_t2_b2_n901 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1520 klMinTree880_t2_b2_n901 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c898 chk_klMinTree880_t2_b2_c899 chk_klMinTree880_t2_b2_c900

private theorem chk_klMinTree880_t2_b2_n902 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 62 klMinTree880_t2_b2_n902 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c893 chk_klMinTree880_t2_b2_n897 chk_klMinTree880_t2_b2_n901

private theorem chk_klMinTree880_t2_b2_c903 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 305 klMinTree880_t2_b2_c903 = true := rfl

private theorem chk_klMinTree880_t2_b2_c904 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1034 klMinTree880_t2_b2_c904 = true := rfl

private theorem chk_klMinTree880_t2_b2_c905 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1763 klMinTree880_t2_b2_c905 = true := rfl

private theorem chk_klMinTree880_t2_b2_n906 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 305 klMinTree880_t2_b2_n906 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c903 chk_klMinTree880_t2_b2_c904 chk_klMinTree880_t2_b2_c905

private theorem chk_klMinTree880_t2_b2_c907 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 548 klMinTree880_t2_b2_c907 = true := rfl

private theorem chk_klMinTree880_t2_b2_c908 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1277 klMinTree880_t2_b2_c908 = true := rfl

private theorem chk_klMinTree880_t2_b2_c909 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2006 klMinTree880_t2_b2_c909 = true := rfl

private theorem chk_klMinTree880_t2_b2_n910 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 548 klMinTree880_t2_b2_n910 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c907 chk_klMinTree880_t2_b2_c908 chk_klMinTree880_t2_b2_c909

private theorem chk_klMinTree880_t2_b2_n911 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 62 klMinTree880_t2_b2_n911 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n902 chk_klMinTree880_t2_b2_n906 chk_klMinTree880_t2_b2_n910

private theorem chk_klMinTree880_t2_b2_c912 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 143 klMinTree880_t2_b2_c912 = true := rfl

private theorem chk_klMinTree880_t2_b2_c913 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 872 klMinTree880_t2_b2_c913 = true := rfl

private theorem chk_klMinTree880_t2_b2_c914 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1601 klMinTree880_t2_b2_c914 = true := rfl

private theorem chk_klMinTree880_t2_b2_n915 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 143 klMinTree880_t2_b2_n915 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c912 chk_klMinTree880_t2_b2_c913 chk_klMinTree880_t2_b2_c914

private theorem chk_klMinTree880_t2_b2_c916 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 386 klMinTree880_t2_b2_c916 = true := rfl

private theorem chk_klMinTree880_t2_b2_c917 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1115 klMinTree880_t2_b2_c917 = true := rfl

private theorem chk_klMinTree880_t2_b2_c918 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1844 klMinTree880_t2_b2_c918 = true := rfl

private theorem chk_klMinTree880_t2_b2_n919 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 386 klMinTree880_t2_b2_n919 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c916 chk_klMinTree880_t2_b2_c917 chk_klMinTree880_t2_b2_c918

private theorem chk_klMinTree880_t2_b2_c920 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 629 klMinTree880_t2_b2_c920 = true := rfl

private theorem chk_klMinTree880_t2_b2_c921 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1358 klMinTree880_t2_b2_c921 = true := rfl

private theorem chk_klMinTree880_t2_b2_c922 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2087 klMinTree880_t2_b2_c922 = true := rfl

private theorem chk_klMinTree880_t2_b2_n923 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 629 klMinTree880_t2_b2_n923 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c920 chk_klMinTree880_t2_b2_c921 chk_klMinTree880_t2_b2_c922

private theorem chk_klMinTree880_t2_b2_n924 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 143 klMinTree880_t2_b2_n924 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n915 chk_klMinTree880_t2_b2_n919 chk_klMinTree880_t2_b2_n923

private theorem chk_klMinTree880_t2_b2_c925 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 224 klMinTree880_t2_b2_c925 = true := rfl

private theorem chk_klMinTree880_t2_b2_c926 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 953 klMinTree880_t2_b2_c926 = true := rfl

private theorem chk_klMinTree880_t2_b2_c927 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1682 klMinTree880_t2_b2_c927 = true := rfl

private theorem chk_klMinTree880_t2_b2_n928 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 224 klMinTree880_t2_b2_n928 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c925 chk_klMinTree880_t2_b2_c926 chk_klMinTree880_t2_b2_c927

private theorem chk_klMinTree880_t2_b2_c929 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 467 klMinTree880_t2_b2_c929 = true := rfl

private theorem chk_klMinTree880_t2_b2_c930 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2654 klMinTree880_t2_b2_c930 = true := rfl

private theorem chk_klMinTree880_t2_b2_c931 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4841 klMinTree880_t2_b2_c931 = true := rfl

private theorem chk_klMinTree880_t2_b2_n932 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 467 klMinTree880_t2_b2_n932 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c929 chk_klMinTree880_t2_b2_c930 chk_klMinTree880_t2_b2_c931

private theorem chk_klMinTree880_t2_b2_c933 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1196 klMinTree880_t2_b2_c933 = true := rfl

private theorem chk_klMinTree880_t2_b2_c934 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1925 klMinTree880_t2_b2_c934 = true := rfl

private theorem chk_klMinTree880_t2_b2_n935 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 467 klMinTree880_t2_b2_n935 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n932 chk_klMinTree880_t2_b2_c933 chk_klMinTree880_t2_b2_c934

private theorem chk_klMinTree880_t2_b2_c936 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 710 klMinTree880_t2_b2_c936 = true := rfl

private theorem chk_klMinTree880_t2_b2_c937 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1439 klMinTree880_t2_b2_c937 = true := rfl

private theorem chk_klMinTree880_t2_b2_c938 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2168 klMinTree880_t2_b2_c938 = true := rfl

private theorem chk_klMinTree880_t2_b2_n939 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 710 klMinTree880_t2_b2_n939 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c936 chk_klMinTree880_t2_b2_c937 chk_klMinTree880_t2_b2_c938

private theorem chk_klMinTree880_t2_b2_n940 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 224 klMinTree880_t2_b2_n940 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n928 chk_klMinTree880_t2_b2_n935 chk_klMinTree880_t2_b2_n939

private theorem chk_klMinTree880_t2_b2_n941 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 62 klMinTree880_t2_b2_n941 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n911 chk_klMinTree880_t2_b2_n924 chk_klMinTree880_t2_b2_n940

private theorem chk_klMinTree880_t2_p220 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 8 klMinTree880_t2_p220 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n849 chk_klMinTree880_t2_b2_n892 chk_klMinTree880_t2_b2_n941

/-- Verified `klMinCheckSub2` certificate shard `TwoL` (`62,106` leaves). -/
theorem klMinTree880_checkTwoL :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 23 klMinTree880_t2_p212 = true ∧
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 8 klMinTree880_t2_p220 = true :=
  ⟨chk_klMinTree880_t2_p212, chk_klMinTree880_t2_p220⟩

end
