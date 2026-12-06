module

public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightySevenFiveTreeZero
public import Collatz.KrasikovLagariasEightySevenFiveTreeTwo

/-!
# Krasikov–Lagarias `γ = 7/8` (`0.875`) Check Shard `TwoD`

Kernel-verified `klMinCheckSub2` leaf-inequality shard covering `3` depth-3 subtrees
(`p110`, `p111`, `p112`; `61,151` leaves) of `klMinTree875_t2`.
-/

@[expose] public section

private theorem chk_klMinTree875_t2_c627 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 4 klMinTree875_t2_c627 = true := rfl

private theorem chk_klMinTree875_t2_c628 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 733 klMinTree875_t2_c628 = true := rfl

private theorem chk_klMinTree875_t2_c629 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1462 klMinTree875_t2_c629 = true := rfl

private theorem chk_klMinTree875_t2_n630 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 4 klMinTree875_t2_n630 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c627 chk_klMinTree875_t2_c628 chk_klMinTree875_t2_c629

private theorem chk_klMinTree875_t2_c631 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 247 klMinTree875_t2_c631 = true := rfl

private theorem chk_klMinTree875_t2_c632 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 490 klMinTree875_t2_c632 = true := rfl

private theorem chk_klMinTree875_t2_n633 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 4 klMinTree875_t2_n633 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n630 chk_klMinTree875_t2_c631 chk_klMinTree875_t2_c632

private theorem chk_klMinTree875_t2_c634 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 85 klMinTree875_t2_c634 = true := rfl

private theorem chk_klMinTree875_t2_c635 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 814 klMinTree875_t2_c635 = true := rfl

private theorem chk_klMinTree875_t2_c636 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1543 klMinTree875_t2_c636 = true := rfl

private theorem chk_klMinTree875_t2_n637 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 85 klMinTree875_t2_n637 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c634 chk_klMinTree875_t2_c635 chk_klMinTree875_t2_c636

private theorem chk_klMinTree875_t2_c638 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 328 klMinTree875_t2_c638 = true := rfl

private theorem chk_klMinTree875_t2_c639 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 571 klMinTree875_t2_c639 = true := rfl

private theorem chk_klMinTree875_t2_n640 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 85 klMinTree875_t2_n640 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n637 chk_klMinTree875_t2_c638 chk_klMinTree875_t2_c639

private theorem chk_klMinTree875_t2_c641 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 166 klMinTree875_t2_c641 = true := rfl

private theorem chk_klMinTree875_t2_c642 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 409 klMinTree875_t2_c642 = true := rfl

private theorem chk_klMinTree875_t2_c643 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 652 klMinTree875_t2_c643 = true := rfl

private theorem chk_klMinTree875_t2_c644 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1381 klMinTree875_t2_c644 = true := rfl

private theorem chk_klMinTree875_t2_c645 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2110 klMinTree875_t2_c645 = true := rfl

private theorem chk_klMinTree875_t2_n646 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 652 klMinTree875_t2_n646 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c643 chk_klMinTree875_t2_c644 chk_klMinTree875_t2_c645

private theorem chk_klMinTree875_t2_n647 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 166 klMinTree875_t2_n647 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c641 chk_klMinTree875_t2_c642 chk_klMinTree875_t2_n646

private theorem chk_klMinTree875_t2_n648 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 4 klMinTree875_t2_n648 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n633 chk_klMinTree875_t2_n640 chk_klMinTree875_t2_n647

private theorem chk_klMinTree875_t2_c649 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 31 klMinTree875_t2_c649 = true := rfl

private theorem chk_klMinTree875_t2_c650 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 274 klMinTree875_t2_c650 = true := rfl

private theorem chk_klMinTree875_t2_c651 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1003 klMinTree875_t2_c651 = true := rfl

private theorem chk_klMinTree875_t2_c652 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1732 klMinTree875_t2_c652 = true := rfl

private theorem chk_klMinTree875_t2_n653 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 274 klMinTree875_t2_n653 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c650 chk_klMinTree875_t2_c651 chk_klMinTree875_t2_c652

private theorem chk_klMinTree875_t2_c654 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 517 klMinTree875_t2_c654 = true := rfl

private theorem chk_klMinTree875_t2_n655 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 31 klMinTree875_t2_n655 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c649 chk_klMinTree875_t2_n653 chk_klMinTree875_t2_c654

private theorem chk_klMinTree875_t2_c656 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 112 klMinTree875_t2_c656 = true := rfl

private theorem chk_klMinTree875_t2_c657 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 841 klMinTree875_t2_c657 = true := rfl

private theorem chk_klMinTree875_t2_c658 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1570 klMinTree875_t2_c658 = true := rfl

private theorem chk_klMinTree875_t2_n659 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 112 klMinTree875_t2_n659 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c656 chk_klMinTree875_t2_c657 chk_klMinTree875_t2_c658

private theorem chk_klMinTree875_t2_c660 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 355 klMinTree875_t2_c660 = true := rfl

private theorem chk_klMinTree875_t2_c661 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 598 klMinTree875_t2_c661 = true := rfl

private theorem chk_klMinTree875_t2_c662 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1327 klMinTree875_t2_c662 = true := rfl

private theorem chk_klMinTree875_t2_c663 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2056 klMinTree875_t2_c663 = true := rfl

private theorem chk_klMinTree875_t2_n664 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 598 klMinTree875_t2_n664 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c661 chk_klMinTree875_t2_c662 chk_klMinTree875_t2_c663

private theorem chk_klMinTree875_t2_n665 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 112 klMinTree875_t2_n665 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n659 chk_klMinTree875_t2_c660 chk_klMinTree875_t2_n664

private theorem chk_klMinTree875_t2_c666 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 193 klMinTree875_t2_c666 = true := rfl

private theorem chk_klMinTree875_t2_c667 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 436 klMinTree875_t2_c667 = true := rfl

private theorem chk_klMinTree875_t2_c668 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1165 klMinTree875_t2_c668 = true := rfl

private theorem chk_klMinTree875_t2_c669 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1894 klMinTree875_t2_c669 = true := rfl

private theorem chk_klMinTree875_t2_n670 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 436 klMinTree875_t2_n670 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c667 chk_klMinTree875_t2_c668 chk_klMinTree875_t2_c669

private theorem chk_klMinTree875_t2_c671 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 679 klMinTree875_t2_c671 = true := rfl

private theorem chk_klMinTree875_t2_n672 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 193 klMinTree875_t2_n672 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c666 chk_klMinTree875_t2_n670 chk_klMinTree875_t2_c671

private theorem chk_klMinTree875_t2_n673 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 31 klMinTree875_t2_n673 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n655 chk_klMinTree875_t2_n665 chk_klMinTree875_t2_n672

private theorem chk_klMinTree875_t2_c674 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 58 klMinTree875_t2_c674 = true := rfl

private theorem chk_klMinTree875_t2_c675 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 787 klMinTree875_t2_c675 = true := rfl

private theorem chk_klMinTree875_t2_c676 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1516 klMinTree875_t2_c676 = true := rfl

private theorem chk_klMinTree875_t2_n677 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 58 klMinTree875_t2_n677 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c674 chk_klMinTree875_t2_c675 chk_klMinTree875_t2_c676

private theorem chk_klMinTree875_t2_c678 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 301 klMinTree875_t2_c678 = true := rfl

private theorem chk_klMinTree875_t2_c679 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 544 klMinTree875_t2_c679 = true := rfl

private theorem chk_klMinTree875_t2_n680 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 58 klMinTree875_t2_n680 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n677 chk_klMinTree875_t2_c678 chk_klMinTree875_t2_c679

private theorem chk_klMinTree875_t2_c681 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 139 klMinTree875_t2_c681 = true := rfl

private theorem chk_klMinTree875_t2_c682 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 382 klMinTree875_t2_c682 = true := rfl

private theorem chk_klMinTree875_t2_c683 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 625 klMinTree875_t2_c683 = true := rfl

private theorem chk_klMinTree875_t2_n684 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 139 klMinTree875_t2_n684 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c681 chk_klMinTree875_t2_c682 chk_klMinTree875_t2_c683

private theorem chk_klMinTree875_t2_c685 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 220 klMinTree875_t2_c685 = true := rfl

private theorem chk_klMinTree875_t2_c686 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 463 klMinTree875_t2_c686 = true := rfl

private theorem chk_klMinTree875_t2_c687 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1192 klMinTree875_t2_c687 = true := rfl

private theorem chk_klMinTree875_t2_c688 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1921 klMinTree875_t2_c688 = true := rfl

private theorem chk_klMinTree875_t2_n689 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 463 klMinTree875_t2_n689 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c686 chk_klMinTree875_t2_c687 chk_klMinTree875_t2_c688

private theorem chk_klMinTree875_t2_c690 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 706 klMinTree875_t2_c690 = true := rfl

private theorem chk_klMinTree875_t2_n691 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 220 klMinTree875_t2_n691 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c685 chk_klMinTree875_t2_n689 chk_klMinTree875_t2_c690

private theorem chk_klMinTree875_t2_n692 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 58 klMinTree875_t2_n692 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n680 chk_klMinTree875_t2_n684 chk_klMinTree875_t2_n691

private theorem chk_klMinTree875_t2_p110 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 4 klMinTree875_t2_p110 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n648 chk_klMinTree875_t2_n673 chk_klMinTree875_t2_n692

private theorem chk_klMinTree875_t2_c693 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 13 klMinTree875_t2_c693 = true := rfl

private theorem chk_klMinTree875_t2_c694 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 742 klMinTree875_t2_c694 = true := rfl

private theorem chk_klMinTree875_t2_c695 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1471 klMinTree875_t2_c695 = true := rfl

private theorem chk_klMinTree875_t2_n696 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 13 klMinTree875_t2_n696 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c693 chk_klMinTree875_t2_c694 chk_klMinTree875_t2_c695

private theorem chk_klMinTree875_t2_c697 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 256 klMinTree875_t2_c697 = true := rfl

private theorem chk_klMinTree875_t2_c698 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 985 klMinTree875_t2_c698 = true := rfl

private theorem chk_klMinTree875_t2_c699 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1714 klMinTree875_t2_c699 = true := rfl

private theorem chk_klMinTree875_t2_n700 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 256 klMinTree875_t2_n700 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c697 chk_klMinTree875_t2_c698 chk_klMinTree875_t2_c699

private theorem chk_klMinTree875_t2_c701 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 499 klMinTree875_t2_c701 = true := rfl

private theorem chk_klMinTree875_t2_n702 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 13 klMinTree875_t2_n702 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n696 chk_klMinTree875_t2_n700 chk_klMinTree875_t2_c701

private theorem chk_klMinTree875_t2_c703 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 94 klMinTree875_t2_c703 = true := rfl

private theorem chk_klMinTree875_t2_c704 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 337 klMinTree875_t2_c704 = true := rfl

private theorem chk_klMinTree875_t2_c705 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1066 klMinTree875_t2_c705 = true := rfl

private theorem chk_klMinTree875_t2_c706 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1795 klMinTree875_t2_c706 = true := rfl

private theorem chk_klMinTree875_t2_n707 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 337 klMinTree875_t2_n707 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c704 chk_klMinTree875_t2_c705 chk_klMinTree875_t2_c706

private theorem chk_klMinTree875_t2_c708 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 580 klMinTree875_t2_c708 = true := rfl

private theorem chk_klMinTree875_t2_n709 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 94 klMinTree875_t2_n709 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c703 chk_klMinTree875_t2_n707 chk_klMinTree875_t2_c708

private theorem chk_klMinTree875_t2_c710 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 175 klMinTree875_t2_c710 = true := rfl

private theorem chk_klMinTree875_t2_c711 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 904 klMinTree875_t2_c711 = true := rfl

private theorem chk_klMinTree875_t2_c712 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1633 klMinTree875_t2_c712 = true := rfl

private theorem chk_klMinTree875_t2_n713 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 175 klMinTree875_t2_n713 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c710 chk_klMinTree875_t2_c711 chk_klMinTree875_t2_c712

private theorem chk_klMinTree875_t2_c714 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 418 klMinTree875_t2_c714 = true := rfl

private theorem chk_klMinTree875_t2_c715 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 661 klMinTree875_t2_c715 = true := rfl

private theorem chk_klMinTree875_t2_c716 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1390 klMinTree875_t2_c716 = true := rfl

private theorem chk_klMinTree875_t2_c717 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2119 klMinTree875_t2_c717 = true := rfl

private theorem chk_klMinTree875_t2_n718 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 661 klMinTree875_t2_n718 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c715 chk_klMinTree875_t2_c716 chk_klMinTree875_t2_c717

private theorem chk_klMinTree875_t2_n719 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 175 klMinTree875_t2_n719 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n713 chk_klMinTree875_t2_c714 chk_klMinTree875_t2_n718

private theorem chk_klMinTree875_t2_n720 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 13 klMinTree875_t2_n720 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n702 chk_klMinTree875_t2_n709 chk_klMinTree875_t2_n719

private theorem chk_klMinTree875_t2_c721 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 40 klMinTree875_t2_c721 = true := rfl

private theorem chk_klMinTree875_t2_c722 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 769 klMinTree875_t2_c722 = true := rfl

private theorem chk_klMinTree875_t2_c723 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1498 klMinTree875_t2_c723 = true := rfl

private theorem chk_klMinTree875_t2_n724 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 40 klMinTree875_t2_n724 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c721 chk_klMinTree875_t2_c722 chk_klMinTree875_t2_c723

private theorem chk_klMinTree875_t2_c725 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 283 klMinTree875_t2_c725 = true := rfl

private theorem chk_klMinTree875_t2_c726 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1012 klMinTree875_t2_c726 = true := rfl

private theorem chk_klMinTree875_t2_c727 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1741 klMinTree875_t2_c727 = true := rfl

private theorem chk_klMinTree875_t2_n728 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 283 klMinTree875_t2_n728 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c725 chk_klMinTree875_t2_c726 chk_klMinTree875_t2_c727

private theorem chk_klMinTree875_t2_c729 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 526 klMinTree875_t2_c729 = true := rfl

private theorem chk_klMinTree875_t2_n730 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 40 klMinTree875_t2_n730 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n724 chk_klMinTree875_t2_n728 chk_klMinTree875_t2_c729

private theorem chk_klMinTree875_t2_c731 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 121 klMinTree875_t2_c731 = true := rfl

private theorem chk_klMinTree875_t2_c732 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 850 klMinTree875_t2_c732 = true := rfl

private theorem chk_klMinTree875_t2_c733 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1579 klMinTree875_t2_c733 = true := rfl

private theorem chk_klMinTree875_t2_n734 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 121 klMinTree875_t2_n734 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c731 chk_klMinTree875_t2_c732 chk_klMinTree875_t2_c733

private theorem chk_klMinTree875_t2_c735 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 364 klMinTree875_t2_c735 = true := rfl

private theorem chk_klMinTree875_t2_c736 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 607 klMinTree875_t2_c736 = true := rfl

private theorem chk_klMinTree875_t2_n737 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 121 klMinTree875_t2_n737 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n734 chk_klMinTree875_t2_c735 chk_klMinTree875_t2_c736

private theorem chk_klMinTree875_t2_c738 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 202 klMinTree875_t2_c738 = true := rfl

private theorem chk_klMinTree875_t2_c739 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 931 klMinTree875_t2_c739 = true := rfl

private theorem chk_klMinTree875_t2_c740 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1660 klMinTree875_t2_c740 = true := rfl

private theorem chk_klMinTree875_t2_n741 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 202 klMinTree875_t2_n741 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c738 chk_klMinTree875_t2_c739 chk_klMinTree875_t2_c740

private theorem chk_klMinTree875_t2_c742 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 445 klMinTree875_t2_c742 = true := rfl

private theorem chk_klMinTree875_t2_c743 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1174 klMinTree875_t2_c743 = true := rfl

private theorem chk_klMinTree875_t2_c744 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1903 klMinTree875_t2_c744 = true := rfl

private theorem chk_klMinTree875_t2_n745 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 445 klMinTree875_t2_n745 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c742 chk_klMinTree875_t2_c743 chk_klMinTree875_t2_c744

private theorem chk_klMinTree875_t2_c746 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 688 klMinTree875_t2_c746 = true := rfl

private theorem chk_klMinTree875_t2_n747 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 202 klMinTree875_t2_n747 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n741 chk_klMinTree875_t2_n745 chk_klMinTree875_t2_c746

private theorem chk_klMinTree875_t2_n748 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 40 klMinTree875_t2_n748 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n730 chk_klMinTree875_t2_n737 chk_klMinTree875_t2_n747

private theorem chk_klMinTree875_t2_c749 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 67 klMinTree875_t2_c749 = true := rfl

private theorem chk_klMinTree875_t2_c750 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 796 klMinTree875_t2_c750 = true := rfl

private theorem chk_klMinTree875_t2_c751 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1525 klMinTree875_t2_c751 = true := rfl

private theorem chk_klMinTree875_t2_n752 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 67 klMinTree875_t2_n752 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c749 chk_klMinTree875_t2_c750 chk_klMinTree875_t2_c751

private theorem chk_klMinTree875_t2_c753 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 310 klMinTree875_t2_c753 = true := rfl

private theorem chk_klMinTree875_t2_c754 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1039 klMinTree875_t2_c754 = true := rfl

private theorem chk_klMinTree875_t2_c755 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1768 klMinTree875_t2_c755 = true := rfl

private theorem chk_klMinTree875_t2_n756 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 310 klMinTree875_t2_n756 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c753 chk_klMinTree875_t2_c754 chk_klMinTree875_t2_c755

private theorem chk_klMinTree875_t2_c757 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 553 klMinTree875_t2_c757 = true := rfl

private theorem chk_klMinTree875_t2_c758 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1282 klMinTree875_t2_c758 = true := rfl

private theorem chk_klMinTree875_t2_c759 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2011 klMinTree875_t2_c759 = true := rfl

private theorem chk_klMinTree875_t2_n760 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 553 klMinTree875_t2_n760 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c757 chk_klMinTree875_t2_c758 chk_klMinTree875_t2_c759

private theorem chk_klMinTree875_t2_n761 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 67 klMinTree875_t2_n761 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n752 chk_klMinTree875_t2_n756 chk_klMinTree875_t2_n760

private theorem chk_klMinTree875_t2_c762 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 148 klMinTree875_t2_c762 = true := rfl

private theorem chk_klMinTree875_t2_c763 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 877 klMinTree875_t2_c763 = true := rfl

private theorem chk_klMinTree875_t2_c764 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1606 klMinTree875_t2_c764 = true := rfl

private theorem chk_klMinTree875_t2_n765 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 148 klMinTree875_t2_n765 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c762 chk_klMinTree875_t2_c763 chk_klMinTree875_t2_c764

private theorem chk_klMinTree875_t2_c766 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 391 klMinTree875_t2_c766 = true := rfl

private theorem chk_klMinTree875_t2_c767 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1120 klMinTree875_t2_c767 = true := rfl

private theorem chk_klMinTree875_t2_c768 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1849 klMinTree875_t2_c768 = true := rfl

private theorem chk_klMinTree875_t2_n769 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 391 klMinTree875_t2_n769 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c766 chk_klMinTree875_t2_c767 chk_klMinTree875_t2_c768

private theorem chk_klMinTree875_t2_c770 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 634 klMinTree875_t2_c770 = true := rfl

private theorem chk_klMinTree875_t2_n771 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 148 klMinTree875_t2_n771 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n765 chk_klMinTree875_t2_n769 chk_klMinTree875_t2_c770

private theorem chk_klMinTree875_t2_c772 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 229 klMinTree875_t2_c772 = true := rfl

private theorem chk_klMinTree875_t2_c773 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 958 klMinTree875_t2_c773 = true := rfl

private theorem chk_klMinTree875_t2_c774 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1687 klMinTree875_t2_c774 = true := rfl

private theorem chk_klMinTree875_t2_n775 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 229 klMinTree875_t2_n775 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c772 chk_klMinTree875_t2_c773 chk_klMinTree875_t2_c774

private theorem chk_klMinTree875_t2_c776 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 472 klMinTree875_t2_c776 = true := rfl

private theorem chk_klMinTree875_t2_c777 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1201 klMinTree875_t2_c777 = true := rfl

private theorem chk_klMinTree875_t2_c778 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1930 klMinTree875_t2_c778 = true := rfl

private theorem chk_klMinTree875_t2_n779 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 472 klMinTree875_t2_n779 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c776 chk_klMinTree875_t2_c777 chk_klMinTree875_t2_c778

private theorem chk_klMinTree875_t2_c780 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 715 klMinTree875_t2_c780 = true := rfl

private theorem chk_klMinTree875_t2_n781 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 229 klMinTree875_t2_n781 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n775 chk_klMinTree875_t2_n779 chk_klMinTree875_t2_c780

private theorem chk_klMinTree875_t2_n782 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 67 klMinTree875_t2_n782 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n761 chk_klMinTree875_t2_n771 chk_klMinTree875_t2_n781

private theorem chk_klMinTree875_t2_p111 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 13 klMinTree875_t2_p111 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n720 chk_klMinTree875_t2_n748 chk_klMinTree875_t2_n782

private theorem chk_klMinTree875_t2_c783 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 22 klMinTree875_t2_c783 = true := rfl

private theorem chk_klMinTree875_t2_c784 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 265 klMinTree875_t2_c784 = true := rfl

private theorem chk_klMinTree875_t2_c785 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 994 klMinTree875_t2_c785 = true := rfl

private theorem chk_klMinTree875_t2_c786 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1723 klMinTree875_t2_c786 = true := rfl

private theorem chk_klMinTree875_t2_n787 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 265 klMinTree875_t2_n787 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c784 chk_klMinTree875_t2_c785 chk_klMinTree875_t2_c786

private theorem chk_klMinTree875_t2_c788 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 508 klMinTree875_t2_c788 = true := rfl

private theorem chk_klMinTree875_t2_c789 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1237 klMinTree875_t2_c789 = true := rfl

private theorem chk_klMinTree875_t2_c790 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1966 klMinTree875_t2_c790 = true := rfl

private theorem chk_klMinTree875_t2_n791 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 508 klMinTree875_t2_n791 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c788 chk_klMinTree875_t2_c789 chk_klMinTree875_t2_c790

private theorem chk_klMinTree875_t2_n792 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 22 klMinTree875_t2_n792 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c783 chk_klMinTree875_t2_n787 chk_klMinTree875_t2_n791

private theorem chk_klMinTree875_t2_c793 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 103 klMinTree875_t2_c793 = true := rfl

private theorem chk_klMinTree875_t2_c794 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 832 klMinTree875_t2_c794 = true := rfl

private theorem chk_klMinTree875_t2_c795 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1561 klMinTree875_t2_c795 = true := rfl

private theorem chk_klMinTree875_t2_n796 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 103 klMinTree875_t2_n796 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c793 chk_klMinTree875_t2_c794 chk_klMinTree875_t2_c795

private theorem chk_klMinTree875_t2_c797 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 346 klMinTree875_t2_c797 = true := rfl

private theorem chk_klMinTree875_t2_c798 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1075 klMinTree875_t2_c798 = true := rfl

private theorem chk_klMinTree875_t2_c799 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1804 klMinTree875_t2_c799 = true := rfl

private theorem chk_klMinTree875_t2_n800 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 346 klMinTree875_t2_n800 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c797 chk_klMinTree875_t2_c798 chk_klMinTree875_t2_c799

private theorem chk_klMinTree875_t2_c801 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 589 klMinTree875_t2_c801 = true := rfl

private theorem chk_klMinTree875_t2_c802 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1318 klMinTree875_t2_c802 = true := rfl

private theorem chk_klMinTree875_t2_c803 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2047 klMinTree875_t2_c803 = true := rfl

private theorem chk_klMinTree875_t2_n804 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 589 klMinTree875_t2_n804 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c801 chk_klMinTree875_t2_c802 chk_klMinTree875_t2_c803

private theorem chk_klMinTree875_t2_n805 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 103 klMinTree875_t2_n805 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n796 chk_klMinTree875_t2_n800 chk_klMinTree875_t2_n804

private theorem chk_klMinTree875_t2_c806 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 184 klMinTree875_t2_c806 = true := rfl

private theorem chk_klMinTree875_t2_c807 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 913 klMinTree875_t2_c807 = true := rfl

private theorem chk_klMinTree875_t2_c808 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1642 klMinTree875_t2_c808 = true := rfl

private theorem chk_klMinTree875_t2_n809 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 184 klMinTree875_t2_n809 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c806 chk_klMinTree875_t2_c807 chk_klMinTree875_t2_c808

private theorem chk_klMinTree875_t2_c810 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 427 klMinTree875_t2_c810 = true := rfl

private theorem chk_klMinTree875_t2_c811 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1156 klMinTree875_t2_c811 = true := rfl

private theorem chk_klMinTree875_t2_c812 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1885 klMinTree875_t2_c812 = true := rfl

private theorem chk_klMinTree875_t2_n813 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 427 klMinTree875_t2_n813 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c810 chk_klMinTree875_t2_c811 chk_klMinTree875_t2_c812

private theorem chk_klMinTree875_t2_c814 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 670 klMinTree875_t2_c814 = true := rfl

private theorem chk_klMinTree875_t2_n815 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 184 klMinTree875_t2_n815 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n809 chk_klMinTree875_t2_n813 chk_klMinTree875_t2_c814

private theorem chk_klMinTree875_t2_n816 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 22 klMinTree875_t2_n816 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n792 chk_klMinTree875_t2_n805 chk_klMinTree875_t2_n815

private theorem chk_klMinTree875_t2_c817 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 49 klMinTree875_t2_c817 = true := rfl

private theorem chk_klMinTree875_t2_c818 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 778 klMinTree875_t2_c818 = true := rfl

private theorem chk_klMinTree875_t2_c819 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1507 klMinTree875_t2_c819 = true := rfl

private theorem chk_klMinTree875_t2_n820 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 49 klMinTree875_t2_n820 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c817 chk_klMinTree875_t2_c818 chk_klMinTree875_t2_c819

private theorem chk_klMinTree875_t2_c821 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 292 klMinTree875_t2_c821 = true := rfl

private theorem chk_klMinTree875_t2_c822 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1021 klMinTree875_t2_c822 = true := rfl

private theorem chk_klMinTree875_t2_c823 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1750 klMinTree875_t2_c823 = true := rfl

private theorem chk_klMinTree875_t2_n824 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 292 klMinTree875_t2_n824 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c821 chk_klMinTree875_t2_c822 chk_klMinTree875_t2_c823

private theorem chk_klMinTree875_t2_c825 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 535 klMinTree875_t2_c825 = true := rfl

private theorem chk_klMinTree875_t2_n826 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 49 klMinTree875_t2_n826 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n820 chk_klMinTree875_t2_n824 chk_klMinTree875_t2_c825

private theorem chk_klMinTree875_t2_c827 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 130 klMinTree875_t2_c827 = true := rfl

private theorem chk_klMinTree875_t2_c828 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 859 klMinTree875_t2_c828 = true := rfl

private theorem chk_klMinTree875_t2_c829 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1588 klMinTree875_t2_c829 = true := rfl

private theorem chk_klMinTree875_t2_n830 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 130 klMinTree875_t2_n830 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c827 chk_klMinTree875_t2_c828 chk_klMinTree875_t2_c829

private theorem chk_klMinTree875_t2_c831 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 373 klMinTree875_t2_c831 = true := rfl

private theorem chk_klMinTree875_t2_c832 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1102 klMinTree875_t2_c832 = true := rfl

private theorem chk_klMinTree875_t2_c833 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1831 klMinTree875_t2_c833 = true := rfl

private theorem chk_klMinTree875_t2_n834 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 373 klMinTree875_t2_n834 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c831 chk_klMinTree875_t2_c832 chk_klMinTree875_t2_c833

private theorem chk_klMinTree875_t2_c835 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 616 klMinTree875_t2_c835 = true := rfl

private theorem chk_klMinTree875_t2_c836 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1345 klMinTree875_t2_c836 = true := rfl

private theorem chk_klMinTree875_t2_c837 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2074 klMinTree875_t2_c837 = true := rfl

private theorem chk_klMinTree875_t2_n838 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 616 klMinTree875_t2_n838 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c835 chk_klMinTree875_t2_c836 chk_klMinTree875_t2_c837

private theorem chk_klMinTree875_t2_n839 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 130 klMinTree875_t2_n839 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n830 chk_klMinTree875_t2_n834 chk_klMinTree875_t2_n838

private theorem chk_klMinTree875_t2_c840 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 211 klMinTree875_t2_c840 = true := rfl

private theorem chk_klMinTree875_t2_c841 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 454 klMinTree875_t2_c841 = true := rfl

private theorem chk_klMinTree875_t2_c842 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1183 klMinTree875_t2_c842 = true := rfl

private theorem chk_klMinTree875_t2_c843 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1912 klMinTree875_t2_c843 = true := rfl

private theorem chk_klMinTree875_t2_n844 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 454 klMinTree875_t2_n844 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c841 chk_klMinTree875_t2_c842 chk_klMinTree875_t2_c843

private theorem chk_klMinTree875_t2_c845 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 697 klMinTree875_t2_c845 = true := rfl

private theorem chk_klMinTree875_t2_n846 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 211 klMinTree875_t2_n846 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c840 chk_klMinTree875_t2_n844 chk_klMinTree875_t2_c845

private theorem chk_klMinTree875_t2_n847 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 49 klMinTree875_t2_n847 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n826 chk_klMinTree875_t2_n839 chk_klMinTree875_t2_n846

private theorem chk_klMinTree875_t2_c848 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 76 klMinTree875_t2_c848 = true := rfl

private theorem chk_klMinTree875_t2_c849 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 805 klMinTree875_t2_c849 = true := rfl

private theorem chk_klMinTree875_t2_c850 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1534 klMinTree875_t2_c850 = true := rfl

private theorem chk_klMinTree875_t2_n851 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 76 klMinTree875_t2_n851 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c848 chk_klMinTree875_t2_c849 chk_klMinTree875_t2_c850

private theorem chk_klMinTree875_t2_c852 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 319 klMinTree875_t2_c852 = true := rfl

private theorem chk_klMinTree875_t2_c853 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1048 klMinTree875_t2_c853 = true := rfl

private theorem chk_klMinTree875_t2_c854 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1777 klMinTree875_t2_c854 = true := rfl

private theorem chk_klMinTree875_t2_n855 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 319 klMinTree875_t2_n855 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c852 chk_klMinTree875_t2_c853 chk_klMinTree875_t2_c854

private theorem chk_klMinTree875_t2_c856 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 562 klMinTree875_t2_c856 = true := rfl

private theorem chk_klMinTree875_t2_c857 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1291 klMinTree875_t2_c857 = true := rfl

private theorem chk_klMinTree875_t2_c858 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2020 klMinTree875_t2_c858 = true := rfl

private theorem chk_klMinTree875_t2_n859 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 562 klMinTree875_t2_n859 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c856 chk_klMinTree875_t2_c857 chk_klMinTree875_t2_c858

private theorem chk_klMinTree875_t2_n860 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 76 klMinTree875_t2_n860 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n851 chk_klMinTree875_t2_n855 chk_klMinTree875_t2_n859

private theorem chk_klMinTree875_t2_c861 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 157 klMinTree875_t2_c861 = true := rfl

private theorem chk_klMinTree875_t2_c862 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 886 klMinTree875_t2_c862 = true := rfl

private theorem chk_klMinTree875_t2_c863 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1615 klMinTree875_t2_c863 = true := rfl

private theorem chk_klMinTree875_t2_n864 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 157 klMinTree875_t2_n864 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c861 chk_klMinTree875_t2_c862 chk_klMinTree875_t2_c863

private theorem chk_klMinTree875_t2_c865 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 400 klMinTree875_t2_c865 = true := rfl

private theorem chk_klMinTree875_t2_c866 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1129 klMinTree875_t2_c866 = true := rfl

private theorem chk_klMinTree875_t2_c867 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1858 klMinTree875_t2_c867 = true := rfl

private theorem chk_klMinTree875_t2_n868 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 400 klMinTree875_t2_n868 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c865 chk_klMinTree875_t2_c866 chk_klMinTree875_t2_c867

private theorem chk_klMinTree875_t2_c869 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 643 klMinTree875_t2_c869 = true := rfl

private theorem chk_klMinTree875_t2_c870 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1372 klMinTree875_t2_c870 = true := rfl

private theorem chk_klMinTree875_t2_c871 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2101 klMinTree875_t2_c871 = true := rfl

private theorem chk_klMinTree875_t2_n872 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 643 klMinTree875_t2_n872 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c869 chk_klMinTree875_t2_c870 chk_klMinTree875_t2_c871

private theorem chk_klMinTree875_t2_n873 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 157 klMinTree875_t2_n873 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n864 chk_klMinTree875_t2_n868 chk_klMinTree875_t2_n872

private theorem chk_klMinTree875_t2_c874 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 238 klMinTree875_t2_c874 = true := rfl

private theorem chk_klMinTree875_t2_c875 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 967 klMinTree875_t2_c875 = true := rfl

private theorem chk_klMinTree875_t2_c876 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1696 klMinTree875_t2_c876 = true := rfl

private theorem chk_klMinTree875_t2_n877 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 238 klMinTree875_t2_n877 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c874 chk_klMinTree875_t2_c875 chk_klMinTree875_t2_c876

private theorem chk_klMinTree875_t2_c878 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 481 klMinTree875_t2_c878 = true := rfl

private theorem chk_klMinTree875_t2_c879 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 724 klMinTree875_t2_c879 = true := rfl

private theorem chk_klMinTree875_t2_n880 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 238 klMinTree875_t2_n880 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n877 chk_klMinTree875_t2_c878 chk_klMinTree875_t2_c879

private theorem chk_klMinTree875_t2_n881 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 76 klMinTree875_t2_n881 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n860 chk_klMinTree875_t2_n873 chk_klMinTree875_t2_n880

private theorem chk_klMinTree875_t2_p112 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 22 klMinTree875_t2_p112 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n816 chk_klMinTree875_t2_n847 chk_klMinTree875_t2_n881

/-- Verified `klMinCheckSub2` certificate shard `TwoD` (`61,151` leaves). -/
theorem klMinTree875_checkTwoD :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 4 klMinTree875_t2_p110 = true ∧
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 13 klMinTree875_t2_p111 = true ∧
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 22 klMinTree875_t2_p112 = true :=
  ⟨chk_klMinTree875_t2_p110, chk_klMinTree875_t2_p111, chk_klMinTree875_t2_p112⟩

end
