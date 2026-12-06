module

public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeZero
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeTwo

/-!
# Krasikov–Lagarias `γ = 22/25 = 0.880` Check Shard `ZeroD`

Kernel-verified `klMinCheckSub0` leaf-inequality shard covering `2` depth-3 subtrees
(`p020`, `p021`; `62,204` leaves) of `klMinTree880_t0`.
-/

@[expose] public section

private theorem chk_klMinTree880_t0_b0_c726 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 6 klMinTree880_t0_b0_c726 = true := rfl

private theorem chk_klMinTree880_t0_b0_c727 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 735 klMinTree880_t0_b0_c727 = true := rfl

private theorem chk_klMinTree880_t0_b0_c728 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1464 klMinTree880_t0_b0_c728 = true := rfl

private theorem chk_klMinTree880_t0_b0_n729 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 6 klMinTree880_t0_b0_n729 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c726 chk_klMinTree880_t0_b0_c727 chk_klMinTree880_t0_b0_c728

private theorem chk_klMinTree880_t0_b0_c730 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 249 klMinTree880_t0_b0_c730 = true := rfl

private theorem chk_klMinTree880_t0_b0_c731 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 978 klMinTree880_t0_b0_c731 = true := rfl

private theorem chk_klMinTree880_t0_b0_c732 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1707 klMinTree880_t0_b0_c732 = true := rfl

private theorem chk_klMinTree880_t0_b0_n733 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 249 klMinTree880_t0_b0_n733 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c730 chk_klMinTree880_t0_b0_c731 chk_klMinTree880_t0_b0_c732

private theorem chk_klMinTree880_t0_b0_c734 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 492 klMinTree880_t0_b0_c734 = true := rfl

private theorem chk_klMinTree880_t0_b0_c735 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1221 klMinTree880_t0_b0_c735 = true := rfl

private theorem chk_klMinTree880_t0_b0_c736 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1950 klMinTree880_t0_b0_c736 = true := rfl

private theorem chk_klMinTree880_t0_b0_n737 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 492 klMinTree880_t0_b0_n737 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c734 chk_klMinTree880_t0_b0_c735 chk_klMinTree880_t0_b0_c736

private theorem chk_klMinTree880_t0_b0_n738 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 6 klMinTree880_t0_b0_n738 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n729 chk_klMinTree880_t0_b0_n733 chk_klMinTree880_t0_b0_n737

private theorem chk_klMinTree880_t0_b0_c739 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 87 klMinTree880_t0_b0_c739 = true := rfl

private theorem chk_klMinTree880_t0_b0_c740 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 816 klMinTree880_t0_b0_c740 = true := rfl

private theorem chk_klMinTree880_t0_b0_c741 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1545 klMinTree880_t0_b0_c741 = true := rfl

private theorem chk_klMinTree880_t0_b0_n742 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 87 klMinTree880_t0_b0_n742 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c739 chk_klMinTree880_t0_b0_c740 chk_klMinTree880_t0_b0_c741

private theorem chk_klMinTree880_t0_b0_c743 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 330 klMinTree880_t0_b0_c743 = true := rfl

private theorem chk_klMinTree880_t0_b0_c744 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1059 klMinTree880_t0_b0_c744 = true := rfl

private theorem chk_klMinTree880_t0_b0_c745 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1788 klMinTree880_t0_b0_c745 = true := rfl

private theorem chk_klMinTree880_t0_b0_n746 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 330 klMinTree880_t0_b0_n746 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c743 chk_klMinTree880_t0_b0_c744 chk_klMinTree880_t0_b0_c745

private theorem chk_klMinTree880_t0_b0_c747 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 573 klMinTree880_t0_b0_c747 = true := rfl

private theorem chk_klMinTree880_t0_b0_c748 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1302 klMinTree880_t0_b0_c748 = true := rfl

private theorem chk_klMinTree880_t0_b0_c749 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2031 klMinTree880_t0_b0_c749 = true := rfl

private theorem chk_klMinTree880_t0_b0_n750 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 573 klMinTree880_t0_b0_n750 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c747 chk_klMinTree880_t0_b0_c748 chk_klMinTree880_t0_b0_c749

private theorem chk_klMinTree880_t0_b0_n751 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 87 klMinTree880_t0_b0_n751 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n742 chk_klMinTree880_t0_b0_n746 chk_klMinTree880_t0_b0_n750

private theorem chk_klMinTree880_t0_b0_c752 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 168 klMinTree880_t0_b0_c752 = true := rfl

private theorem chk_klMinTree880_t0_b0_c753 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 897 klMinTree880_t0_b0_c753 = true := rfl

private theorem chk_klMinTree880_t0_b0_c754 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1626 klMinTree880_t0_b0_c754 = true := rfl

private theorem chk_klMinTree880_t0_b0_n755 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 168 klMinTree880_t0_b0_n755 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c752 chk_klMinTree880_t0_b0_c753 chk_klMinTree880_t0_b0_c754

private theorem chk_klMinTree880_t0_b0_c756 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 411 klMinTree880_t0_b0_c756 = true := rfl

private theorem chk_klMinTree880_t0_b0_c757 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1140 klMinTree880_t0_b0_c757 = true := rfl

private theorem chk_klMinTree880_t0_b0_c758 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1869 klMinTree880_t0_b0_c758 = true := rfl

private theorem chk_klMinTree880_t0_b0_n759 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 411 klMinTree880_t0_b0_n759 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c756 chk_klMinTree880_t0_b0_c757 chk_klMinTree880_t0_b0_c758

private theorem chk_klMinTree880_t0_b0_c760 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 654 klMinTree880_t0_b0_c760 = true := rfl

private theorem chk_klMinTree880_t0_b0_c761 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1383 klMinTree880_t0_b0_c761 = true := rfl

private theorem chk_klMinTree880_t0_b0_c762 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2112 klMinTree880_t0_b0_c762 = true := rfl

private theorem chk_klMinTree880_t0_b0_n763 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 654 klMinTree880_t0_b0_n763 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c760 chk_klMinTree880_t0_b0_c761 chk_klMinTree880_t0_b0_c762

private theorem chk_klMinTree880_t0_b0_n764 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 168 klMinTree880_t0_b0_n764 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n755 chk_klMinTree880_t0_b0_n759 chk_klMinTree880_t0_b0_n763

private theorem chk_klMinTree880_t0_b0_n765 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 6 klMinTree880_t0_b0_n765 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n738 chk_klMinTree880_t0_b0_n751 chk_klMinTree880_t0_b0_n764

private theorem chk_klMinTree880_t0_b0_c766 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 33 klMinTree880_t0_b0_c766 = true := rfl

private theorem chk_klMinTree880_t0_b0_c767 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 762 klMinTree880_t0_b0_c767 = true := rfl

private theorem chk_klMinTree880_t0_b0_c768 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1491 klMinTree880_t0_b0_c768 = true := rfl

private theorem chk_klMinTree880_t0_b0_n769 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 33 klMinTree880_t0_b0_n769 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c766 chk_klMinTree880_t0_b0_c767 chk_klMinTree880_t0_b0_c768

private theorem chk_klMinTree880_t0_b0_c770 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 276 klMinTree880_t0_b0_c770 = true := rfl

private theorem chk_klMinTree880_t0_b0_c771 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1005 klMinTree880_t0_b0_c771 = true := rfl

private theorem chk_klMinTree880_t0_b0_c772 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1734 klMinTree880_t0_b0_c772 = true := rfl

private theorem chk_klMinTree880_t0_b0_n773 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 276 klMinTree880_t0_b0_n773 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c770 chk_klMinTree880_t0_b0_c771 chk_klMinTree880_t0_b0_c772

private theorem chk_klMinTree880_t0_b0_c774 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 519 klMinTree880_t0_b0_c774 = true := rfl

private theorem chk_klMinTree880_t0_b0_c775 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1248 klMinTree880_t0_b0_c775 = true := rfl

private theorem chk_klMinTree880_t0_b0_c776 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1977 klMinTree880_t0_b0_c776 = true := rfl

private theorem chk_klMinTree880_t0_b0_n777 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 519 klMinTree880_t0_b0_n777 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c774 chk_klMinTree880_t0_b0_c775 chk_klMinTree880_t0_b0_c776

private theorem chk_klMinTree880_t0_b0_n778 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 33 klMinTree880_t0_b0_n778 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n769 chk_klMinTree880_t0_b0_n773 chk_klMinTree880_t0_b0_n777

private theorem chk_klMinTree880_t0_b0_c779 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 114 klMinTree880_t0_b0_c779 = true := rfl

private theorem chk_klMinTree880_t0_b0_c780 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 843 klMinTree880_t0_b0_c780 = true := rfl

private theorem chk_klMinTree880_t0_b0_c781 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1572 klMinTree880_t0_b0_c781 = true := rfl

private theorem chk_klMinTree880_t0_b0_n782 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 114 klMinTree880_t0_b0_n782 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c779 chk_klMinTree880_t0_b0_c780 chk_klMinTree880_t0_b0_c781

private theorem chk_klMinTree880_t0_b0_c783 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 357 klMinTree880_t0_b0_c783 = true := rfl

private theorem chk_klMinTree880_t0_b0_c784 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1086 klMinTree880_t0_b0_c784 = true := rfl

private theorem chk_klMinTree880_t0_b0_c785 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1815 klMinTree880_t0_b0_c785 = true := rfl

private theorem chk_klMinTree880_t0_b0_n786 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 357 klMinTree880_t0_b0_n786 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c783 chk_klMinTree880_t0_b0_c784 chk_klMinTree880_t0_b0_c785

private theorem chk_klMinTree880_t0_b0_c787 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 600 klMinTree880_t0_b0_c787 = true := rfl

private theorem chk_klMinTree880_t0_b0_c788 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1329 klMinTree880_t0_b0_c788 = true := rfl

private theorem chk_klMinTree880_t0_b0_c789 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2058 klMinTree880_t0_b0_c789 = true := rfl

private theorem chk_klMinTree880_t0_b0_n790 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 600 klMinTree880_t0_b0_n790 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c787 chk_klMinTree880_t0_b0_c788 chk_klMinTree880_t0_b0_c789

private theorem chk_klMinTree880_t0_b0_n791 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 114 klMinTree880_t0_b0_n791 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n782 chk_klMinTree880_t0_b0_n786 chk_klMinTree880_t0_b0_n790

private theorem chk_klMinTree880_t0_b0_c792 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 195 klMinTree880_t0_b0_c792 = true := rfl

private theorem chk_klMinTree880_t0_b0_c793 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 924 klMinTree880_t0_b0_c793 = true := rfl

private theorem chk_klMinTree880_t0_b0_c794 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1653 klMinTree880_t0_b0_c794 = true := rfl

private theorem chk_klMinTree880_t0_b0_n795 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 195 klMinTree880_t0_b0_n795 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c792 chk_klMinTree880_t0_b0_c793 chk_klMinTree880_t0_b0_c794

private theorem chk_klMinTree880_t0_b0_c796 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 438 klMinTree880_t0_b0_c796 = true := rfl

private theorem chk_klMinTree880_t0_b0_c797 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 1167 klMinTree880_t0_b0_c797 = true := rfl

private theorem chk_klMinTree880_t0_b0_c798 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 3354 klMinTree880_t0_b0_c798 = true := rfl

private theorem chk_klMinTree880_t0_b0_c799 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 5541 klMinTree880_t0_b0_c799 = true := rfl

private theorem chk_klMinTree880_t0_b0_n800 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1167 klMinTree880_t0_b0_n800 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c797 chk_klMinTree880_t0_b0_c798 chk_klMinTree880_t0_b0_c799

private theorem chk_klMinTree880_t0_b0_c801 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1896 klMinTree880_t0_b0_c801 = true := rfl

private theorem chk_klMinTree880_t0_b0_n802 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 438 klMinTree880_t0_b0_n802 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c796 chk_klMinTree880_t0_b0_n800 chk_klMinTree880_t0_b0_c801

private theorem chk_klMinTree880_t0_b0_c803 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 681 klMinTree880_t0_b0_c803 = true := rfl

private theorem chk_klMinTree880_t0_b0_c804 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1410 klMinTree880_t0_b0_c804 = true := rfl

private theorem chk_klMinTree880_t0_b0_c805 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2139 klMinTree880_t0_b0_c805 = true := rfl

private theorem chk_klMinTree880_t0_b0_n806 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 681 klMinTree880_t0_b0_n806 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c803 chk_klMinTree880_t0_b0_c804 chk_klMinTree880_t0_b0_c805

private theorem chk_klMinTree880_t0_b0_n807 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 195 klMinTree880_t0_b0_n807 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n795 chk_klMinTree880_t0_b0_n802 chk_klMinTree880_t0_b0_n806

private theorem chk_klMinTree880_t0_b0_n808 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 33 klMinTree880_t0_b0_n808 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n778 chk_klMinTree880_t0_b0_n791 chk_klMinTree880_t0_b0_n807

private theorem chk_klMinTree880_t0_b0_c809 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 60 klMinTree880_t0_b0_c809 = true := rfl

private theorem chk_klMinTree880_t0_b0_c810 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 789 klMinTree880_t0_b0_c810 = true := rfl

private theorem chk_klMinTree880_t0_b0_c811 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1518 klMinTree880_t0_b0_c811 = true := rfl

private theorem chk_klMinTree880_t0_b0_n812 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 60 klMinTree880_t0_b0_n812 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c809 chk_klMinTree880_t0_b0_c810 chk_klMinTree880_t0_b0_c811

private theorem chk_klMinTree880_t0_b0_c813 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 303 klMinTree880_t0_b0_c813 = true := rfl

private theorem chk_klMinTree880_t0_b0_c814 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1032 klMinTree880_t0_b0_c814 = true := rfl

private theorem chk_klMinTree880_t0_b0_c815 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1761 klMinTree880_t0_b0_c815 = true := rfl

private theorem chk_klMinTree880_t0_b0_n816 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 303 klMinTree880_t0_b0_n816 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c813 chk_klMinTree880_t0_b0_c814 chk_klMinTree880_t0_b0_c815

private theorem chk_klMinTree880_t0_b0_c817 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 546 klMinTree880_t0_b0_c817 = true := rfl

private theorem chk_klMinTree880_t0_b0_c818 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1275 klMinTree880_t0_b0_c818 = true := rfl

private theorem chk_klMinTree880_t0_b0_c819 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2004 klMinTree880_t0_b0_c819 = true := rfl

private theorem chk_klMinTree880_t0_b0_n820 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 546 klMinTree880_t0_b0_n820 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c817 chk_klMinTree880_t0_b0_c818 chk_klMinTree880_t0_b0_c819

private theorem chk_klMinTree880_t0_b0_n821 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 60 klMinTree880_t0_b0_n821 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n812 chk_klMinTree880_t0_b0_n816 chk_klMinTree880_t0_b0_n820

private theorem chk_klMinTree880_t0_b0_c822 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 141 klMinTree880_t0_b0_c822 = true := rfl

private theorem chk_klMinTree880_t0_b0_c823 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 870 klMinTree880_t0_b0_c823 = true := rfl

private theorem chk_klMinTree880_t0_b0_c824 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1599 klMinTree880_t0_b0_c824 = true := rfl

private theorem chk_klMinTree880_t0_b0_n825 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 141 klMinTree880_t0_b0_n825 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c822 chk_klMinTree880_t0_b0_c823 chk_klMinTree880_t0_b0_c824

private theorem chk_klMinTree880_t0_b0_c826 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 384 klMinTree880_t0_b0_c826 = true := rfl

private theorem chk_klMinTree880_t0_b0_c827 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1113 klMinTree880_t0_b0_c827 = true := rfl

private theorem chk_klMinTree880_t0_b0_c828 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1842 klMinTree880_t0_b0_c828 = true := rfl

private theorem chk_klMinTree880_t0_b0_n829 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 384 klMinTree880_t0_b0_n829 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c826 chk_klMinTree880_t0_b0_c827 chk_klMinTree880_t0_b0_c828

private theorem chk_klMinTree880_t0_b0_c830 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 627 klMinTree880_t0_b0_c830 = true := rfl

private theorem chk_klMinTree880_t0_b0_c831 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1356 klMinTree880_t0_b0_c831 = true := rfl

private theorem chk_klMinTree880_t0_b0_c832 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2085 klMinTree880_t0_b0_c832 = true := rfl

private theorem chk_klMinTree880_t0_b0_n833 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 627 klMinTree880_t0_b0_n833 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c830 chk_klMinTree880_t0_b0_c831 chk_klMinTree880_t0_b0_c832

private theorem chk_klMinTree880_t0_b0_n834 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 141 klMinTree880_t0_b0_n834 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n825 chk_klMinTree880_t0_b0_n829 chk_klMinTree880_t0_b0_n833

private theorem chk_klMinTree880_t0_b0_c835 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 222 klMinTree880_t0_b0_c835 = true := rfl

private theorem chk_klMinTree880_t0_b0_c836 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 951 klMinTree880_t0_b0_c836 = true := rfl

private theorem chk_klMinTree880_t0_b0_c837 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1680 klMinTree880_t0_b0_c837 = true := rfl

private theorem chk_klMinTree880_t0_b0_n838 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 222 klMinTree880_t0_b0_n838 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c835 chk_klMinTree880_t0_b0_c836 chk_klMinTree880_t0_b0_c837

private theorem chk_klMinTree880_t0_b0_c839 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 465 klMinTree880_t0_b0_c839 = true := rfl

private theorem chk_klMinTree880_t0_b0_c840 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1194 klMinTree880_t0_b0_c840 = true := rfl

private theorem chk_klMinTree880_t0_b0_c841 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1923 klMinTree880_t0_b0_c841 = true := rfl

private theorem chk_klMinTree880_t0_b0_n842 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 465 klMinTree880_t0_b0_n842 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c839 chk_klMinTree880_t0_b0_c840 chk_klMinTree880_t0_b0_c841

private theorem chk_klMinTree880_t0_b0_c843 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 708 klMinTree880_t0_b0_c843 = true := rfl

private theorem chk_klMinTree880_t0_b0_c844 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1437 klMinTree880_t0_b0_c844 = true := rfl

private theorem chk_klMinTree880_t0_b0_c845 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2166 klMinTree880_t0_b0_c845 = true := rfl

private theorem chk_klMinTree880_t0_b0_n846 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 708 klMinTree880_t0_b0_n846 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c843 chk_klMinTree880_t0_b0_c844 chk_klMinTree880_t0_b0_c845

private theorem chk_klMinTree880_t0_b0_n847 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 222 klMinTree880_t0_b0_n847 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n838 chk_klMinTree880_t0_b0_n842 chk_klMinTree880_t0_b0_n846

private theorem chk_klMinTree880_t0_b0_n848 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 60 klMinTree880_t0_b0_n848 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n821 chk_klMinTree880_t0_b0_n834 chk_klMinTree880_t0_b0_n847

private theorem chk_klMinTree880_t0_p020 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 6 klMinTree880_t0_p020 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n765 chk_klMinTree880_t0_b0_n808 chk_klMinTree880_t0_b0_n848

private theorem chk_klMinTree880_t0_b0_c849 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 15 klMinTree880_t0_b0_c849 = true := rfl

private theorem chk_klMinTree880_t0_b0_c850 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 744 klMinTree880_t0_b0_c850 = true := rfl

private theorem chk_klMinTree880_t0_b0_c851 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1473 klMinTree880_t0_b0_c851 = true := rfl

private theorem chk_klMinTree880_t0_b0_n852 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 15 klMinTree880_t0_b0_n852 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c849 chk_klMinTree880_t0_b0_c850 chk_klMinTree880_t0_b0_c851

private theorem chk_klMinTree880_t0_b0_c853 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 258 klMinTree880_t0_b0_c853 = true := rfl

private theorem chk_klMinTree880_t0_b0_c854 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 987 klMinTree880_t0_b0_c854 = true := rfl

private theorem chk_klMinTree880_t0_b0_c855 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1716 klMinTree880_t0_b0_c855 = true := rfl

private theorem chk_klMinTree880_t0_b0_n856 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 258 klMinTree880_t0_b0_n856 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c853 chk_klMinTree880_t0_b0_c854 chk_klMinTree880_t0_b0_c855

private theorem chk_klMinTree880_t0_b0_c857 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 501 klMinTree880_t0_b0_c857 = true := rfl

private theorem chk_klMinTree880_t0_b0_c858 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1230 klMinTree880_t0_b0_c858 = true := rfl

private theorem chk_klMinTree880_t0_b0_c859 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1959 klMinTree880_t0_b0_c859 = true := rfl

private theorem chk_klMinTree880_t0_b0_n860 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 501 klMinTree880_t0_b0_n860 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c857 chk_klMinTree880_t0_b0_c858 chk_klMinTree880_t0_b0_c859

private theorem chk_klMinTree880_t0_b0_n861 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 15 klMinTree880_t0_b0_n861 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n852 chk_klMinTree880_t0_b0_n856 chk_klMinTree880_t0_b0_n860

private theorem chk_klMinTree880_t0_b0_c862 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 96 klMinTree880_t0_b0_c862 = true := rfl

private theorem chk_klMinTree880_t0_b0_c863 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 825 klMinTree880_t0_b0_c863 = true := rfl

private theorem chk_klMinTree880_t0_b0_c864 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1554 klMinTree880_t0_b0_c864 = true := rfl

private theorem chk_klMinTree880_t0_b0_n865 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 96 klMinTree880_t0_b0_n865 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c862 chk_klMinTree880_t0_b0_c863 chk_klMinTree880_t0_b0_c864

private theorem chk_klMinTree880_t0_b0_c866 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 339 klMinTree880_t0_b0_c866 = true := rfl

private theorem chk_klMinTree880_t0_b0_c867 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1068 klMinTree880_t0_b0_c867 = true := rfl

private theorem chk_klMinTree880_t0_b0_c868 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1797 klMinTree880_t0_b0_c868 = true := rfl

private theorem chk_klMinTree880_t0_b0_n869 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 339 klMinTree880_t0_b0_n869 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c866 chk_klMinTree880_t0_b0_c867 chk_klMinTree880_t0_b0_c868

private theorem chk_klMinTree880_t0_b0_c870 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 582 klMinTree880_t0_b0_c870 = true := rfl

private theorem chk_klMinTree880_t0_b0_c871 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1311 klMinTree880_t0_b0_c871 = true := rfl

private theorem chk_klMinTree880_t0_b0_c872 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2040 klMinTree880_t0_b0_c872 = true := rfl

private theorem chk_klMinTree880_t0_b0_n873 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 582 klMinTree880_t0_b0_n873 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c870 chk_klMinTree880_t0_b0_c871 chk_klMinTree880_t0_b0_c872

private theorem chk_klMinTree880_t0_b0_n874 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 96 klMinTree880_t0_b0_n874 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n865 chk_klMinTree880_t0_b0_n869 chk_klMinTree880_t0_b0_n873

private theorem chk_klMinTree880_t0_b0_c875 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 177 klMinTree880_t0_b0_c875 = true := rfl

private theorem chk_klMinTree880_t0_b0_c876 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 2364 klMinTree880_t0_b0_c876 = true := rfl

private theorem chk_klMinTree880_t0_b0_c877 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 4551 klMinTree880_t0_b0_c877 = true := rfl

private theorem chk_klMinTree880_t0_b0_n878 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 177 klMinTree880_t0_b0_n878 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c875 chk_klMinTree880_t0_b0_c876 chk_klMinTree880_t0_b0_c877

private theorem chk_klMinTree880_t0_b0_c879 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 906 klMinTree880_t0_b0_c879 = true := rfl

private theorem chk_klMinTree880_t0_b0_c880 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1635 klMinTree880_t0_b0_c880 = true := rfl

private theorem chk_klMinTree880_t0_b0_n881 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 177 klMinTree880_t0_b0_n881 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n878 chk_klMinTree880_t0_b0_c879 chk_klMinTree880_t0_b0_c880

private theorem chk_klMinTree880_t0_b0_c882 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 420 klMinTree880_t0_b0_c882 = true := rfl

private theorem chk_klMinTree880_t0_b0_c883 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1149 klMinTree880_t0_b0_c883 = true := rfl

private theorem chk_klMinTree880_t0_b0_c884 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1878 klMinTree880_t0_b0_c884 = true := rfl

private theorem chk_klMinTree880_t0_b0_n885 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 420 klMinTree880_t0_b0_n885 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c882 chk_klMinTree880_t0_b0_c883 chk_klMinTree880_t0_b0_c884

private theorem chk_klMinTree880_t0_b0_c886 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 663 klMinTree880_t0_b0_c886 = true := rfl

private theorem chk_klMinTree880_t0_b0_c887 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1392 klMinTree880_t0_b0_c887 = true := rfl

private theorem chk_klMinTree880_t0_b0_c888 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2121 klMinTree880_t0_b0_c888 = true := rfl

private theorem chk_klMinTree880_t0_b0_n889 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 663 klMinTree880_t0_b0_n889 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c886 chk_klMinTree880_t0_b0_c887 chk_klMinTree880_t0_b0_c888

private theorem chk_klMinTree880_t0_b0_n890 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 177 klMinTree880_t0_b0_n890 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n881 chk_klMinTree880_t0_b0_n885 chk_klMinTree880_t0_b0_n889

private theorem chk_klMinTree880_t0_b0_n891 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 15 klMinTree880_t0_b0_n891 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n861 chk_klMinTree880_t0_b0_n874 chk_klMinTree880_t0_b0_n890

private theorem chk_klMinTree880_t0_b0_c892 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 42 klMinTree880_t0_b0_c892 = true := rfl

private theorem chk_klMinTree880_t0_b0_c893 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 771 klMinTree880_t0_b0_c893 = true := rfl

private theorem chk_klMinTree880_t0_b0_c894 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1500 klMinTree880_t0_b0_c894 = true := rfl

private theorem chk_klMinTree880_t0_b0_n895 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 42 klMinTree880_t0_b0_n895 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c892 chk_klMinTree880_t0_b0_c893 chk_klMinTree880_t0_b0_c894

private theorem chk_klMinTree880_t0_b0_c896 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 285 klMinTree880_t0_b0_c896 = true := rfl

private theorem chk_klMinTree880_t0_b0_c897 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1014 klMinTree880_t0_b0_c897 = true := rfl

private theorem chk_klMinTree880_t0_b0_c898 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1743 klMinTree880_t0_b0_c898 = true := rfl

private theorem chk_klMinTree880_t0_b0_n899 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 285 klMinTree880_t0_b0_n899 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c896 chk_klMinTree880_t0_b0_c897 chk_klMinTree880_t0_b0_c898

private theorem chk_klMinTree880_t0_b0_c900 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 528 klMinTree880_t0_b0_c900 = true := rfl

private theorem chk_klMinTree880_t0_b0_c901 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1257 klMinTree880_t0_b0_c901 = true := rfl

private theorem chk_klMinTree880_t0_b0_c902 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1986 klMinTree880_t0_b0_c902 = true := rfl

private theorem chk_klMinTree880_t0_b0_n903 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 528 klMinTree880_t0_b0_n903 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c900 chk_klMinTree880_t0_b0_c901 chk_klMinTree880_t0_b0_c902

private theorem chk_klMinTree880_t0_b0_n904 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 42 klMinTree880_t0_b0_n904 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n895 chk_klMinTree880_t0_b0_n899 chk_klMinTree880_t0_b0_n903

private theorem chk_klMinTree880_t0_b0_c905 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 123 klMinTree880_t0_b0_c905 = true := rfl

private theorem chk_klMinTree880_t0_b0_c906 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 852 klMinTree880_t0_b0_c906 = true := rfl

private theorem chk_klMinTree880_t0_b0_c907 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1581 klMinTree880_t0_b0_c907 = true := rfl

private theorem chk_klMinTree880_t0_b0_n908 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 123 klMinTree880_t0_b0_n908 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c905 chk_klMinTree880_t0_b0_c906 chk_klMinTree880_t0_b0_c907

private theorem chk_klMinTree880_t0_b0_c909 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 366 klMinTree880_t0_b0_c909 = true := rfl

private theorem chk_klMinTree880_t0_b0_c910 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1095 klMinTree880_t0_b0_c910 = true := rfl

private theorem chk_klMinTree880_t0_b0_c911 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1824 klMinTree880_t0_b0_c911 = true := rfl

private theorem chk_klMinTree880_t0_b0_n912 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 366 klMinTree880_t0_b0_n912 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c909 chk_klMinTree880_t0_b0_c910 chk_klMinTree880_t0_b0_c911

private theorem chk_klMinTree880_t0_b0_c913 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 609 klMinTree880_t0_b0_c913 = true := rfl

private theorem chk_klMinTree880_t0_b0_c914 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1338 klMinTree880_t0_b0_c914 = true := rfl

private theorem chk_klMinTree880_t0_b0_c915 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2067 klMinTree880_t0_b0_c915 = true := rfl

private theorem chk_klMinTree880_t0_b0_n916 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 609 klMinTree880_t0_b0_n916 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c913 chk_klMinTree880_t0_b0_c914 chk_klMinTree880_t0_b0_c915

private theorem chk_klMinTree880_t0_b0_n917 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 123 klMinTree880_t0_b0_n917 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n908 chk_klMinTree880_t0_b0_n912 chk_klMinTree880_t0_b0_n916

private theorem chk_klMinTree880_t0_b0_c918 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 204 klMinTree880_t0_b0_c918 = true := rfl

private theorem chk_klMinTree880_t0_b0_c919 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 933 klMinTree880_t0_b0_c919 = true := rfl

private theorem chk_klMinTree880_t0_b0_c920 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 3120 klMinTree880_t0_b0_c920 = true := rfl

private theorem chk_klMinTree880_t0_b0_c921 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 5307 klMinTree880_t0_b0_c921 = true := rfl

private theorem chk_klMinTree880_t0_b0_n922 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 933 klMinTree880_t0_b0_n922 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c919 chk_klMinTree880_t0_b0_c920 chk_klMinTree880_t0_b0_c921

private theorem chk_klMinTree880_t0_b0_c923 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1662 klMinTree880_t0_b0_c923 = true := rfl

private theorem chk_klMinTree880_t0_b0_n924 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 204 klMinTree880_t0_b0_n924 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c918 chk_klMinTree880_t0_b0_n922 chk_klMinTree880_t0_b0_c923

private theorem chk_klMinTree880_t0_b0_c925 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 447 klMinTree880_t0_b0_c925 = true := rfl

private theorem chk_klMinTree880_t0_b0_c926 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 1176 klMinTree880_t0_b0_c926 = true := rfl

private theorem chk_klMinTree880_t0_b0_c927 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 3363 klMinTree880_t0_b0_c927 = true := rfl

private theorem chk_klMinTree880_t0_b0_c928 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 5550 klMinTree880_t0_b0_c928 = true := rfl

private theorem chk_klMinTree880_t0_b0_n929 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1176 klMinTree880_t0_b0_n929 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c926 chk_klMinTree880_t0_b0_c927 chk_klMinTree880_t0_b0_c928

private theorem chk_klMinTree880_t0_b0_c930 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1905 klMinTree880_t0_b0_c930 = true := rfl

private theorem chk_klMinTree880_t0_b0_n931 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 447 klMinTree880_t0_b0_n931 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c925 chk_klMinTree880_t0_b0_n929 chk_klMinTree880_t0_b0_c930

private theorem chk_klMinTree880_t0_b0_c932 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 690 klMinTree880_t0_b0_c932 = true := rfl

private theorem chk_klMinTree880_t0_b0_c933 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1419 klMinTree880_t0_b0_c933 = true := rfl

private theorem chk_klMinTree880_t0_b0_c934 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2148 klMinTree880_t0_b0_c934 = true := rfl

private theorem chk_klMinTree880_t0_b0_n935 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 690 klMinTree880_t0_b0_n935 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c932 chk_klMinTree880_t0_b0_c933 chk_klMinTree880_t0_b0_c934

private theorem chk_klMinTree880_t0_b0_n936 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 204 klMinTree880_t0_b0_n936 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n924 chk_klMinTree880_t0_b0_n931 chk_klMinTree880_t0_b0_n935

private theorem chk_klMinTree880_t0_b0_n937 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 42 klMinTree880_t0_b0_n937 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n904 chk_klMinTree880_t0_b0_n917 chk_klMinTree880_t0_b0_n936

private theorem chk_klMinTree880_t0_b0_c938 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 69 klMinTree880_t0_b0_c938 = true := rfl

private theorem chk_klMinTree880_t0_b0_c939 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 798 klMinTree880_t0_b0_c939 = true := rfl

private theorem chk_klMinTree880_t0_b0_c940 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1527 klMinTree880_t0_b0_c940 = true := rfl

private theorem chk_klMinTree880_t0_b0_n941 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 69 klMinTree880_t0_b0_n941 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c938 chk_klMinTree880_t0_b0_c939 chk_klMinTree880_t0_b0_c940

private theorem chk_klMinTree880_t0_b0_c942 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 312 klMinTree880_t0_b0_c942 = true := rfl

private theorem chk_klMinTree880_t0_b0_c943 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1041 klMinTree880_t0_b0_c943 = true := rfl

private theorem chk_klMinTree880_t0_b0_c944 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1770 klMinTree880_t0_b0_c944 = true := rfl

private theorem chk_klMinTree880_t0_b0_n945 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 312 klMinTree880_t0_b0_n945 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c942 chk_klMinTree880_t0_b0_c943 chk_klMinTree880_t0_b0_c944

private theorem chk_klMinTree880_t0_b0_c946 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 555 klMinTree880_t0_b0_c946 = true := rfl

private theorem chk_klMinTree880_t0_b0_c947 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1284 klMinTree880_t0_b0_c947 = true := rfl

private theorem chk_klMinTree880_t0_b0_c948 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2013 klMinTree880_t0_b0_c948 = true := rfl

private theorem chk_klMinTree880_t0_b0_n949 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 555 klMinTree880_t0_b0_n949 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c946 chk_klMinTree880_t0_b0_c947 chk_klMinTree880_t0_b0_c948

private theorem chk_klMinTree880_t0_b0_n950 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 69 klMinTree880_t0_b0_n950 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n941 chk_klMinTree880_t0_b0_n945 chk_klMinTree880_t0_b0_n949

private theorem chk_klMinTree880_t0_b0_c951 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 150 klMinTree880_t0_b0_c951 = true := rfl

private theorem chk_klMinTree880_t0_b0_c952 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 879 klMinTree880_t0_b0_c952 = true := rfl

private theorem chk_klMinTree880_t0_b0_c953 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1608 klMinTree880_t0_b0_c953 = true := rfl

private theorem chk_klMinTree880_t0_b0_n954 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 150 klMinTree880_t0_b0_n954 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c951 chk_klMinTree880_t0_b0_c952 chk_klMinTree880_t0_b0_c953

private theorem chk_klMinTree880_t0_b0_c955 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 393 klMinTree880_t0_b0_c955 = true := rfl

private theorem chk_klMinTree880_t0_b0_c956 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1122 klMinTree880_t0_b0_c956 = true := rfl

private theorem chk_klMinTree880_t0_b0_c957 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 1851 klMinTree880_t0_b0_c957 = true := rfl

private theorem chk_klMinTree880_t0_b0_c958 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 4038 klMinTree880_t0_b0_c958 = true := rfl

private theorem chk_klMinTree880_t0_b0_c959 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 6225 klMinTree880_t0_b0_c959 = true := rfl

private theorem chk_klMinTree880_t0_b0_n960 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1851 klMinTree880_t0_b0_n960 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c957 chk_klMinTree880_t0_b0_c958 chk_klMinTree880_t0_b0_c959

private theorem chk_klMinTree880_t0_b0_n961 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 393 klMinTree880_t0_b0_n961 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c955 chk_klMinTree880_t0_b0_c956 chk_klMinTree880_t0_b0_n960

private theorem chk_klMinTree880_t0_b0_c962 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 636 klMinTree880_t0_b0_c962 = true := rfl

private theorem chk_klMinTree880_t0_b0_c963 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1365 klMinTree880_t0_b0_c963 = true := rfl

private theorem chk_klMinTree880_t0_b0_c964 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2094 klMinTree880_t0_b0_c964 = true := rfl

private theorem chk_klMinTree880_t0_b0_n965 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 636 klMinTree880_t0_b0_n965 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c962 chk_klMinTree880_t0_b0_c963 chk_klMinTree880_t0_b0_c964

private theorem chk_klMinTree880_t0_b0_n966 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 150 klMinTree880_t0_b0_n966 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n954 chk_klMinTree880_t0_b0_n961 chk_klMinTree880_t0_b0_n965

private theorem chk_klMinTree880_t0_b0_c967 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 231 klMinTree880_t0_b0_c967 = true := rfl

private theorem chk_klMinTree880_t0_b0_c968 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 960 klMinTree880_t0_b0_c968 = true := rfl

private theorem chk_klMinTree880_t0_b0_c969 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1689 klMinTree880_t0_b0_c969 = true := rfl

private theorem chk_klMinTree880_t0_b0_n970 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 231 klMinTree880_t0_b0_n970 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c967 chk_klMinTree880_t0_b0_c968 chk_klMinTree880_t0_b0_c969

private theorem chk_klMinTree880_t0_b0_c971 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 474 klMinTree880_t0_b0_c971 = true := rfl

private theorem chk_klMinTree880_t0_b0_c972 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1203 klMinTree880_t0_b0_c972 = true := rfl

private theorem chk_klMinTree880_t0_b0_c973 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1932 klMinTree880_t0_b0_c973 = true := rfl

private theorem chk_klMinTree880_t0_b0_n974 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 474 klMinTree880_t0_b0_n974 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c971 chk_klMinTree880_t0_b0_c972 chk_klMinTree880_t0_b0_c973

private theorem chk_klMinTree880_t0_b0_c975 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 717 klMinTree880_t0_b0_c975 = true := rfl

private theorem chk_klMinTree880_t0_b0_c976 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1446 klMinTree880_t0_b0_c976 = true := rfl

private theorem chk_klMinTree880_t0_b0_c977 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2175 klMinTree880_t0_b0_c977 = true := rfl

private theorem chk_klMinTree880_t0_b0_n978 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 717 klMinTree880_t0_b0_n978 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c975 chk_klMinTree880_t0_b0_c976 chk_klMinTree880_t0_b0_c977

private theorem chk_klMinTree880_t0_b0_n979 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 231 klMinTree880_t0_b0_n979 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n970 chk_klMinTree880_t0_b0_n974 chk_klMinTree880_t0_b0_n978

private theorem chk_klMinTree880_t0_b0_n980 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 69 klMinTree880_t0_b0_n980 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n950 chk_klMinTree880_t0_b0_n966 chk_klMinTree880_t0_b0_n979

private theorem chk_klMinTree880_t0_p021 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 15 klMinTree880_t0_p021 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n891 chk_klMinTree880_t0_b0_n937 chk_klMinTree880_t0_b0_n980

/-- Verified `klMinCheckSub0` certificate shard `ZeroD` (`62,204` leaves). -/
theorem klMinTree880_checkZeroD :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 6 klMinTree880_t0_p020 = true ∧
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 15 klMinTree880_t0_p021 = true :=
  ⟨chk_klMinTree880_t0_p020, chk_klMinTree880_t0_p021⟩

end
