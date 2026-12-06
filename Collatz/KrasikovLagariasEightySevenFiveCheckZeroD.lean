module

public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightySevenFiveTreeZero
public import Collatz.KrasikovLagariasEightySevenFiveTreeTwo

/-!
# Krasikov–Lagarias `γ = 7/8` (`0.875`) Check Shard `ZeroD`

Kernel-verified `klMinCheckSub0` leaf-inequality shard covering `4` depth-3 subtrees
(`p110`, `p111`, `p112`, `p120`; `65,338` leaves) of `klMinTree875_t0`.
-/

@[expose] public section

private theorem chk_klMinTree875_t0_c696 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 4 klMinTree875_t0_c696 = true := rfl

private theorem chk_klMinTree875_t0_c697 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 247 klMinTree875_t0_c697 = true := rfl

private theorem chk_klMinTree875_t0_c698 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 490 klMinTree875_t0_c698 = true := rfl

private theorem chk_klMinTree875_t0_n699 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 4 klMinTree875_t0_n699 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c696 chk_klMinTree875_t0_c697 chk_klMinTree875_t0_c698

private theorem chk_klMinTree875_t0_c700 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 85 klMinTree875_t0_c700 = true := rfl

private theorem chk_klMinTree875_t0_c701 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 328 klMinTree875_t0_c701 = true := rfl

private theorem chk_klMinTree875_t0_c702 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 571 klMinTree875_t0_c702 = true := rfl

private theorem chk_klMinTree875_t0_n703 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 85 klMinTree875_t0_n703 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c700 chk_klMinTree875_t0_c701 chk_klMinTree875_t0_c702

private theorem chk_klMinTree875_t0_c704 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 166 klMinTree875_t0_c704 = true := rfl

private theorem chk_klMinTree875_t0_c705 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 409 klMinTree875_t0_c705 = true := rfl

private theorem chk_klMinTree875_t0_c706 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 652 klMinTree875_t0_c706 = true := rfl

private theorem chk_klMinTree875_t0_n707 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 166 klMinTree875_t0_n707 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c704 chk_klMinTree875_t0_c705 chk_klMinTree875_t0_c706

private theorem chk_klMinTree875_t0_n708 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 4 klMinTree875_t0_n708 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n699 chk_klMinTree875_t0_n703 chk_klMinTree875_t0_n707

private theorem chk_klMinTree875_t0_c709 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 31 klMinTree875_t0_c709 = true := rfl

private theorem chk_klMinTree875_t0_c710 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 274 klMinTree875_t0_c710 = true := rfl

private theorem chk_klMinTree875_t0_c711 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 517 klMinTree875_t0_c711 = true := rfl

private theorem chk_klMinTree875_t0_n712 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 31 klMinTree875_t0_n712 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c709 chk_klMinTree875_t0_c710 chk_klMinTree875_t0_c711

private theorem chk_klMinTree875_t0_c713 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 112 klMinTree875_t0_c713 = true := rfl

private theorem chk_klMinTree875_t0_c714 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 355 klMinTree875_t0_c714 = true := rfl

private theorem chk_klMinTree875_t0_c715 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 598 klMinTree875_t0_c715 = true := rfl

private theorem chk_klMinTree875_t0_n716 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 112 klMinTree875_t0_n716 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c713 chk_klMinTree875_t0_c714 chk_klMinTree875_t0_c715

private theorem chk_klMinTree875_t0_c717 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 193 klMinTree875_t0_c717 = true := rfl

private theorem chk_klMinTree875_t0_c718 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 436 klMinTree875_t0_c718 = true := rfl

private theorem chk_klMinTree875_t0_c719 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 679 klMinTree875_t0_c719 = true := rfl

private theorem chk_klMinTree875_t0_n720 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 193 klMinTree875_t0_n720 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c717 chk_klMinTree875_t0_c718 chk_klMinTree875_t0_c719

private theorem chk_klMinTree875_t0_n721 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 31 klMinTree875_t0_n721 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n712 chk_klMinTree875_t0_n716 chk_klMinTree875_t0_n720

private theorem chk_klMinTree875_t0_c722 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 58 klMinTree875_t0_c722 = true := rfl

private theorem chk_klMinTree875_t0_c723 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 787 klMinTree875_t0_c723 = true := rfl

private theorem chk_klMinTree875_t0_c724 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1516 klMinTree875_t0_c724 = true := rfl

private theorem chk_klMinTree875_t0_n725 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 58 klMinTree875_t0_n725 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c722 chk_klMinTree875_t0_c723 chk_klMinTree875_t0_c724

private theorem chk_klMinTree875_t0_c726 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 301 klMinTree875_t0_c726 = true := rfl

private theorem chk_klMinTree875_t0_c727 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1030 klMinTree875_t0_c727 = true := rfl

private theorem chk_klMinTree875_t0_c728 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1759 klMinTree875_t0_c728 = true := rfl

private theorem chk_klMinTree875_t0_n729 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 301 klMinTree875_t0_n729 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c726 chk_klMinTree875_t0_c727 chk_klMinTree875_t0_c728

private theorem chk_klMinTree875_t0_c730 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 544 klMinTree875_t0_c730 = true := rfl

private theorem chk_klMinTree875_t0_n731 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 58 klMinTree875_t0_n731 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n725 chk_klMinTree875_t0_n729 chk_klMinTree875_t0_c730

private theorem chk_klMinTree875_t0_c732 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 139 klMinTree875_t0_c732 = true := rfl

private theorem chk_klMinTree875_t0_c733 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 382 klMinTree875_t0_c733 = true := rfl

private theorem chk_klMinTree875_t0_c734 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 625 klMinTree875_t0_c734 = true := rfl

private theorem chk_klMinTree875_t0_n735 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 139 klMinTree875_t0_n735 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c732 chk_klMinTree875_t0_c733 chk_klMinTree875_t0_c734

private theorem chk_klMinTree875_t0_c736 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 220 klMinTree875_t0_c736 = true := rfl

private theorem chk_klMinTree875_t0_c737 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 463 klMinTree875_t0_c737 = true := rfl

private theorem chk_klMinTree875_t0_c738 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 706 klMinTree875_t0_c738 = true := rfl

private theorem chk_klMinTree875_t0_n739 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 220 klMinTree875_t0_n739 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c736 chk_klMinTree875_t0_c737 chk_klMinTree875_t0_c738

private theorem chk_klMinTree875_t0_n740 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 58 klMinTree875_t0_n740 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n731 chk_klMinTree875_t0_n735 chk_klMinTree875_t0_n739

private theorem chk_klMinTree875_t0_p110 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 4 klMinTree875_t0_p110 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n708 chk_klMinTree875_t0_n721 chk_klMinTree875_t0_n740

private theorem chk_klMinTree875_t0_c741 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 13 klMinTree875_t0_c741 = true := rfl

private theorem chk_klMinTree875_t0_c742 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 256 klMinTree875_t0_c742 = true := rfl

private theorem chk_klMinTree875_t0_c743 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 985 klMinTree875_t0_c743 = true := rfl

private theorem chk_klMinTree875_t0_c744 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1714 klMinTree875_t0_c744 = true := rfl

private theorem chk_klMinTree875_t0_n745 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 256 klMinTree875_t0_n745 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c742 chk_klMinTree875_t0_c743 chk_klMinTree875_t0_c744

private theorem chk_klMinTree875_t0_c746 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 499 klMinTree875_t0_c746 = true := rfl

private theorem chk_klMinTree875_t0_n747 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 13 klMinTree875_t0_n747 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c741 chk_klMinTree875_t0_n745 chk_klMinTree875_t0_c746

private theorem chk_klMinTree875_t0_c748 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 94 klMinTree875_t0_c748 = true := rfl

private theorem chk_klMinTree875_t0_c749 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 337 klMinTree875_t0_c749 = true := rfl

private theorem chk_klMinTree875_t0_c750 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1066 klMinTree875_t0_c750 = true := rfl

private theorem chk_klMinTree875_t0_c751 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1795 klMinTree875_t0_c751 = true := rfl

private theorem chk_klMinTree875_t0_n752 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 337 klMinTree875_t0_n752 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c749 chk_klMinTree875_t0_c750 chk_klMinTree875_t0_c751

private theorem chk_klMinTree875_t0_c753 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 580 klMinTree875_t0_c753 = true := rfl

private theorem chk_klMinTree875_t0_n754 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 94 klMinTree875_t0_n754 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c748 chk_klMinTree875_t0_n752 chk_klMinTree875_t0_c753

private theorem chk_klMinTree875_t0_c755 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 175 klMinTree875_t0_c755 = true := rfl

private theorem chk_klMinTree875_t0_c756 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 418 klMinTree875_t0_c756 = true := rfl

private theorem chk_klMinTree875_t0_c757 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 661 klMinTree875_t0_c757 = true := rfl

private theorem chk_klMinTree875_t0_n758 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 175 klMinTree875_t0_n758 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c755 chk_klMinTree875_t0_c756 chk_klMinTree875_t0_c757

private theorem chk_klMinTree875_t0_n759 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 13 klMinTree875_t0_n759 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n747 chk_klMinTree875_t0_n754 chk_klMinTree875_t0_n758

private theorem chk_klMinTree875_t0_c760 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 40 klMinTree875_t0_c760 = true := rfl

private theorem chk_klMinTree875_t0_c761 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 283 klMinTree875_t0_c761 = true := rfl

private theorem chk_klMinTree875_t0_c762 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 526 klMinTree875_t0_c762 = true := rfl

private theorem chk_klMinTree875_t0_n763 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 40 klMinTree875_t0_n763 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c760 chk_klMinTree875_t0_c761 chk_klMinTree875_t0_c762

private theorem chk_klMinTree875_t0_c764 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 121 klMinTree875_t0_c764 = true := rfl

private theorem chk_klMinTree875_t0_c765 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 364 klMinTree875_t0_c765 = true := rfl

private theorem chk_klMinTree875_t0_c766 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 607 klMinTree875_t0_c766 = true := rfl

private theorem chk_klMinTree875_t0_n767 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 121 klMinTree875_t0_n767 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c764 chk_klMinTree875_t0_c765 chk_klMinTree875_t0_c766

private theorem chk_klMinTree875_t0_c768 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 202 klMinTree875_t0_c768 = true := rfl

private theorem chk_klMinTree875_t0_c769 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 931 klMinTree875_t0_c769 = true := rfl

private theorem chk_klMinTree875_t0_c770 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1660 klMinTree875_t0_c770 = true := rfl

private theorem chk_klMinTree875_t0_n771 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 202 klMinTree875_t0_n771 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c768 chk_klMinTree875_t0_c769 chk_klMinTree875_t0_c770

private theorem chk_klMinTree875_t0_c772 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 445 klMinTree875_t0_c772 = true := rfl

private theorem chk_klMinTree875_t0_c773 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 688 klMinTree875_t0_c773 = true := rfl

private theorem chk_klMinTree875_t0_c774 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1417 klMinTree875_t0_c774 = true := rfl

private theorem chk_klMinTree875_t0_c775 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 2146 klMinTree875_t0_c775 = true := rfl

private theorem chk_klMinTree875_t0_n776 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 688 klMinTree875_t0_n776 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c773 chk_klMinTree875_t0_c774 chk_klMinTree875_t0_c775

private theorem chk_klMinTree875_t0_n777 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 202 klMinTree875_t0_n777 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n771 chk_klMinTree875_t0_c772 chk_klMinTree875_t0_n776

private theorem chk_klMinTree875_t0_n778 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 40 klMinTree875_t0_n778 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n763 chk_klMinTree875_t0_n767 chk_klMinTree875_t0_n777

private theorem chk_klMinTree875_t0_c779 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 67 klMinTree875_t0_c779 = true := rfl

private theorem chk_klMinTree875_t0_c780 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 796 klMinTree875_t0_c780 = true := rfl

private theorem chk_klMinTree875_t0_c781 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1525 klMinTree875_t0_c781 = true := rfl

private theorem chk_klMinTree875_t0_n782 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 67 klMinTree875_t0_n782 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c779 chk_klMinTree875_t0_c780 chk_klMinTree875_t0_c781

private theorem chk_klMinTree875_t0_c783 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 310 klMinTree875_t0_c783 = true := rfl

private theorem chk_klMinTree875_t0_c784 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 553 klMinTree875_t0_c784 = true := rfl

private theorem chk_klMinTree875_t0_n785 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 67 klMinTree875_t0_n785 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n782 chk_klMinTree875_t0_c783 chk_klMinTree875_t0_c784

private theorem chk_klMinTree875_t0_c786 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 148 klMinTree875_t0_c786 = true := rfl

private theorem chk_klMinTree875_t0_c787 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 391 klMinTree875_t0_c787 = true := rfl

private theorem chk_klMinTree875_t0_c788 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 634 klMinTree875_t0_c788 = true := rfl

private theorem chk_klMinTree875_t0_n789 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 148 klMinTree875_t0_n789 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c786 chk_klMinTree875_t0_c787 chk_klMinTree875_t0_c788

private theorem chk_klMinTree875_t0_c790 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 229 klMinTree875_t0_c790 = true := rfl

private theorem chk_klMinTree875_t0_c791 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 472 klMinTree875_t0_c791 = true := rfl

private theorem chk_klMinTree875_t0_c792 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 715 klMinTree875_t0_c792 = true := rfl

private theorem chk_klMinTree875_t0_n793 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 229 klMinTree875_t0_n793 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c790 chk_klMinTree875_t0_c791 chk_klMinTree875_t0_c792

private theorem chk_klMinTree875_t0_n794 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 67 klMinTree875_t0_n794 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n785 chk_klMinTree875_t0_n789 chk_klMinTree875_t0_n793

private theorem chk_klMinTree875_t0_p111 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 13 klMinTree875_t0_p111 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n759 chk_klMinTree875_t0_n778 chk_klMinTree875_t0_n794

private theorem chk_klMinTree875_t0_c795 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 22 klMinTree875_t0_c795 = true := rfl

private theorem chk_klMinTree875_t0_c796 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 265 klMinTree875_t0_c796 = true := rfl

private theorem chk_klMinTree875_t0_c797 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 508 klMinTree875_t0_c797 = true := rfl

private theorem chk_klMinTree875_t0_n798 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 22 klMinTree875_t0_n798 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c795 chk_klMinTree875_t0_c796 chk_klMinTree875_t0_c797

private theorem chk_klMinTree875_t0_c799 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 103 klMinTree875_t0_c799 = true := rfl

private theorem chk_klMinTree875_t0_c800 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 346 klMinTree875_t0_c800 = true := rfl

private theorem chk_klMinTree875_t0_c801 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 589 klMinTree875_t0_c801 = true := rfl

private theorem chk_klMinTree875_t0_n802 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 103 klMinTree875_t0_n802 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c799 chk_klMinTree875_t0_c800 chk_klMinTree875_t0_c801

private theorem chk_klMinTree875_t0_c803 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 184 klMinTree875_t0_c803 = true := rfl

private theorem chk_klMinTree875_t0_c804 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 427 klMinTree875_t0_c804 = true := rfl

private theorem chk_klMinTree875_t0_c805 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 670 klMinTree875_t0_c805 = true := rfl

private theorem chk_klMinTree875_t0_n806 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 184 klMinTree875_t0_n806 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c803 chk_klMinTree875_t0_c804 chk_klMinTree875_t0_c805

private theorem chk_klMinTree875_t0_n807 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 22 klMinTree875_t0_n807 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n798 chk_klMinTree875_t0_n802 chk_klMinTree875_t0_n806

private theorem chk_klMinTree875_t0_c808 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 49 klMinTree875_t0_c808 = true := rfl

private theorem chk_klMinTree875_t0_c809 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 292 klMinTree875_t0_c809 = true := rfl

private theorem chk_klMinTree875_t0_c810 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 535 klMinTree875_t0_c810 = true := rfl

private theorem chk_klMinTree875_t0_n811 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 49 klMinTree875_t0_n811 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c808 chk_klMinTree875_t0_c809 chk_klMinTree875_t0_c810

private theorem chk_klMinTree875_t0_c812 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 130 klMinTree875_t0_c812 = true := rfl

private theorem chk_klMinTree875_t0_c813 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 859 klMinTree875_t0_c813 = true := rfl

private theorem chk_klMinTree875_t0_c814 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1588 klMinTree875_t0_c814 = true := rfl

private theorem chk_klMinTree875_t0_n815 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 130 klMinTree875_t0_n815 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c812 chk_klMinTree875_t0_c813 chk_klMinTree875_t0_c814

private theorem chk_klMinTree875_t0_c816 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 373 klMinTree875_t0_c816 = true := rfl

private theorem chk_klMinTree875_t0_c817 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 616 klMinTree875_t0_c817 = true := rfl

private theorem chk_klMinTree875_t0_n818 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 130 klMinTree875_t0_n818 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n815 chk_klMinTree875_t0_c816 chk_klMinTree875_t0_c817

private theorem chk_klMinTree875_t0_c819 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 211 klMinTree875_t0_c819 = true := rfl

private theorem chk_klMinTree875_t0_c820 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 454 klMinTree875_t0_c820 = true := rfl

private theorem chk_klMinTree875_t0_c821 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 697 klMinTree875_t0_c821 = true := rfl

private theorem chk_klMinTree875_t0_n822 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 211 klMinTree875_t0_n822 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c819 chk_klMinTree875_t0_c820 chk_klMinTree875_t0_c821

private theorem chk_klMinTree875_t0_n823 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 49 klMinTree875_t0_n823 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n811 chk_klMinTree875_t0_n818 chk_klMinTree875_t0_n822

private theorem chk_klMinTree875_t0_c824 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 76 klMinTree875_t0_c824 = true := rfl

private theorem chk_klMinTree875_t0_c825 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 319 klMinTree875_t0_c825 = true := rfl

private theorem chk_klMinTree875_t0_c826 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 562 klMinTree875_t0_c826 = true := rfl

private theorem chk_klMinTree875_t0_n827 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 76 klMinTree875_t0_n827 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c824 chk_klMinTree875_t0_c825 chk_klMinTree875_t0_c826

private theorem chk_klMinTree875_t0_c828 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 157 klMinTree875_t0_c828 = true := rfl

private theorem chk_klMinTree875_t0_c829 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 400 klMinTree875_t0_c829 = true := rfl

private theorem chk_klMinTree875_t0_c830 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 643 klMinTree875_t0_c830 = true := rfl

private theorem chk_klMinTree875_t0_n831 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 157 klMinTree875_t0_n831 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c828 chk_klMinTree875_t0_c829 chk_klMinTree875_t0_c830

private theorem chk_klMinTree875_t0_c832 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 238 klMinTree875_t0_c832 = true := rfl

private theorem chk_klMinTree875_t0_c833 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 481 klMinTree875_t0_c833 = true := rfl

private theorem chk_klMinTree875_t0_c834 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 724 klMinTree875_t0_c834 = true := rfl

private theorem chk_klMinTree875_t0_n835 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 238 klMinTree875_t0_n835 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c832 chk_klMinTree875_t0_c833 chk_klMinTree875_t0_c834

private theorem chk_klMinTree875_t0_n836 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 76 klMinTree875_t0_n836 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n827 chk_klMinTree875_t0_n831 chk_klMinTree875_t0_n835

private theorem chk_klMinTree875_t0_p112 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 22 klMinTree875_t0_p112 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n807 chk_klMinTree875_t0_n823 chk_klMinTree875_t0_n836

private theorem chk_klMinTree875_t0_c837 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 7 klMinTree875_t0_c837 = true := rfl

private theorem chk_klMinTree875_t0_c838 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 250 klMinTree875_t0_c838 = true := rfl

private theorem chk_klMinTree875_t0_c839 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 493 klMinTree875_t0_c839 = true := rfl

private theorem chk_klMinTree875_t0_n840 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 7 klMinTree875_t0_n840 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c837 chk_klMinTree875_t0_c838 chk_klMinTree875_t0_c839

private theorem chk_klMinTree875_t0_c841 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 88 klMinTree875_t0_c841 = true := rfl

private theorem chk_klMinTree875_t0_c842 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 331 klMinTree875_t0_c842 = true := rfl

private theorem chk_klMinTree875_t0_c843 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 574 klMinTree875_t0_c843 = true := rfl

private theorem chk_klMinTree875_t0_n844 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 88 klMinTree875_t0_n844 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c841 chk_klMinTree875_t0_c842 chk_klMinTree875_t0_c843

private theorem chk_klMinTree875_t0_c845 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 169 klMinTree875_t0_c845 = true := rfl

private theorem chk_klMinTree875_t0_c846 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 412 klMinTree875_t0_c846 = true := rfl

private theorem chk_klMinTree875_t0_c847 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 655 klMinTree875_t0_c847 = true := rfl

private theorem chk_klMinTree875_t0_n848 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 169 klMinTree875_t0_n848 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c845 chk_klMinTree875_t0_c846 chk_klMinTree875_t0_c847

private theorem chk_klMinTree875_t0_n849 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 7 klMinTree875_t0_n849 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n840 chk_klMinTree875_t0_n844 chk_klMinTree875_t0_n848

private theorem chk_klMinTree875_t0_c850 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 34 klMinTree875_t0_c850 = true := rfl

private theorem chk_klMinTree875_t0_c851 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 277 klMinTree875_t0_c851 = true := rfl

private theorem chk_klMinTree875_t0_c852 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 520 klMinTree875_t0_c852 = true := rfl

private theorem chk_klMinTree875_t0_n853 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 34 klMinTree875_t0_n853 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c850 chk_klMinTree875_t0_c851 chk_klMinTree875_t0_c852

private theorem chk_klMinTree875_t0_c854 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 115 klMinTree875_t0_c854 = true := rfl

private theorem chk_klMinTree875_t0_c855 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 844 klMinTree875_t0_c855 = true := rfl

private theorem chk_klMinTree875_t0_c856 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1573 klMinTree875_t0_c856 = true := rfl

private theorem chk_klMinTree875_t0_n857 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 115 klMinTree875_t0_n857 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c854 chk_klMinTree875_t0_c855 chk_klMinTree875_t0_c856

private theorem chk_klMinTree875_t0_c858 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 358 klMinTree875_t0_c858 = true := rfl

private theorem chk_klMinTree875_t0_c859 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 601 klMinTree875_t0_c859 = true := rfl

private theorem chk_klMinTree875_t0_c860 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1330 klMinTree875_t0_c860 = true := rfl

private theorem chk_klMinTree875_t0_c861 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 2059 klMinTree875_t0_c861 = true := rfl

private theorem chk_klMinTree875_t0_n862 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 601 klMinTree875_t0_n862 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c859 chk_klMinTree875_t0_c860 chk_klMinTree875_t0_c861

private theorem chk_klMinTree875_t0_n863 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 115 klMinTree875_t0_n863 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n857 chk_klMinTree875_t0_c858 chk_klMinTree875_t0_n862

private theorem chk_klMinTree875_t0_c864 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 196 klMinTree875_t0_c864 = true := rfl

private theorem chk_klMinTree875_t0_c865 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 439 klMinTree875_t0_c865 = true := rfl

private theorem chk_klMinTree875_t0_c866 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 682 klMinTree875_t0_c866 = true := rfl

private theorem chk_klMinTree875_t0_n867 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 196 klMinTree875_t0_n867 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c864 chk_klMinTree875_t0_c865 chk_klMinTree875_t0_c866

private theorem chk_klMinTree875_t0_n868 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 34 klMinTree875_t0_n868 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n853 chk_klMinTree875_t0_n863 chk_klMinTree875_t0_n867

private theorem chk_klMinTree875_t0_c869 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 61 klMinTree875_t0_c869 = true := rfl

private theorem chk_klMinTree875_t0_c870 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 304 klMinTree875_t0_c870 = true := rfl

private theorem chk_klMinTree875_t0_c871 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 547 klMinTree875_t0_c871 = true := rfl

private theorem chk_klMinTree875_t0_n872 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 61 klMinTree875_t0_n872 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c869 chk_klMinTree875_t0_c870 chk_klMinTree875_t0_c871

private theorem chk_klMinTree875_t0_c873 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 142 klMinTree875_t0_c873 = true := rfl

private theorem chk_klMinTree875_t0_c874 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 871 klMinTree875_t0_c874 = true := rfl

private theorem chk_klMinTree875_t0_c875 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1600 klMinTree875_t0_c875 = true := rfl

private theorem chk_klMinTree875_t0_n876 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 142 klMinTree875_t0_n876 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c873 chk_klMinTree875_t0_c874 chk_klMinTree875_t0_c875

private theorem chk_klMinTree875_t0_c877 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 385 klMinTree875_t0_c877 = true := rfl

private theorem chk_klMinTree875_t0_c878 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 628 klMinTree875_t0_c878 = true := rfl

private theorem chk_klMinTree875_t0_n879 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 142 klMinTree875_t0_n879 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n876 chk_klMinTree875_t0_c877 chk_klMinTree875_t0_c878

private theorem chk_klMinTree875_t0_c880 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 223 klMinTree875_t0_c880 = true := rfl

private theorem chk_klMinTree875_t0_c881 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 466 klMinTree875_t0_c881 = true := rfl

private theorem chk_klMinTree875_t0_c882 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 709 klMinTree875_t0_c882 = true := rfl

private theorem chk_klMinTree875_t0_n883 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 223 klMinTree875_t0_n883 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c880 chk_klMinTree875_t0_c881 chk_klMinTree875_t0_c882

private theorem chk_klMinTree875_t0_n884 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 61 klMinTree875_t0_n884 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n872 chk_klMinTree875_t0_n879 chk_klMinTree875_t0_n883

private theorem chk_klMinTree875_t0_p120 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 7 klMinTree875_t0_p120 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n849 chk_klMinTree875_t0_n868 chk_klMinTree875_t0_n884

/-- Verified `klMinCheckSub0` certificate shard `ZeroD` (`65,338` leaves). -/
theorem klMinTree875_checkZeroD :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 4 klMinTree875_t0_p110 = true ∧
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 13 klMinTree875_t0_p111 = true ∧
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 22 klMinTree875_t0_p112 = true ∧
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 7 klMinTree875_t0_p120 = true :=
  ⟨chk_klMinTree875_t0_p110, chk_klMinTree875_t0_p111, chk_klMinTree875_t0_p112, chk_klMinTree875_t0_p120⟩

end
