module

public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeZero
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeTwo

/-!
# Krasikov–Lagarias `γ = 22/25 = 0.880` Check Shard `TwoH`

Kernel-verified `klMinCheckSub2` leaf-inequality shard covering `2` depth-3 subtrees
(`p120`, `p121`; `65,730` leaves) of `klMinTree880_t2`.
-/

@[expose] public section

private theorem chk_klMinTree880_t2_b1_c768 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 7 klMinTree880_t2_b1_c768 = true := rfl

private theorem chk_klMinTree880_t2_b1_c769 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 736 klMinTree880_t2_b1_c769 = true := rfl

private theorem chk_klMinTree880_t2_b1_c770 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1465 klMinTree880_t2_b1_c770 = true := rfl

private theorem chk_klMinTree880_t2_b1_n771 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 7 klMinTree880_t2_b1_n771 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c768 chk_klMinTree880_t2_b1_c769 chk_klMinTree880_t2_b1_c770

private theorem chk_klMinTree880_t2_b1_c772 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 250 klMinTree880_t2_b1_c772 = true := rfl

private theorem chk_klMinTree880_t2_b1_c773 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 979 klMinTree880_t2_b1_c773 = true := rfl

private theorem chk_klMinTree880_t2_b1_c774 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1708 klMinTree880_t2_b1_c774 = true := rfl

private theorem chk_klMinTree880_t2_b1_n775 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 250 klMinTree880_t2_b1_n775 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c772 chk_klMinTree880_t2_b1_c773 chk_klMinTree880_t2_b1_c774

private theorem chk_klMinTree880_t2_b1_c776 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 493 klMinTree880_t2_b1_c776 = true := rfl

private theorem chk_klMinTree880_t2_b1_c777 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1222 klMinTree880_t2_b1_c777 = true := rfl

private theorem chk_klMinTree880_t2_b1_c778 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1951 klMinTree880_t2_b1_c778 = true := rfl

private theorem chk_klMinTree880_t2_b1_n779 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 493 klMinTree880_t2_b1_n779 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c776 chk_klMinTree880_t2_b1_c777 chk_klMinTree880_t2_b1_c778

private theorem chk_klMinTree880_t2_b1_n780 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 7 klMinTree880_t2_b1_n780 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n771 chk_klMinTree880_t2_b1_n775 chk_klMinTree880_t2_b1_n779

private theorem chk_klMinTree880_t2_b1_c781 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 88 klMinTree880_t2_b1_c781 = true := rfl

private theorem chk_klMinTree880_t2_b1_c782 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 817 klMinTree880_t2_b1_c782 = true := rfl

private theorem chk_klMinTree880_t2_b1_c783 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1546 klMinTree880_t2_b1_c783 = true := rfl

private theorem chk_klMinTree880_t2_b1_n784 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 88 klMinTree880_t2_b1_n784 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c781 chk_klMinTree880_t2_b1_c782 chk_klMinTree880_t2_b1_c783

private theorem chk_klMinTree880_t2_b1_c785 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 331 klMinTree880_t2_b1_c785 = true := rfl

private theorem chk_klMinTree880_t2_b1_c786 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1060 klMinTree880_t2_b1_c786 = true := rfl

private theorem chk_klMinTree880_t2_b1_c787 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1789 klMinTree880_t2_b1_c787 = true := rfl

private theorem chk_klMinTree880_t2_b1_n788 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 331 klMinTree880_t2_b1_n788 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c785 chk_klMinTree880_t2_b1_c786 chk_klMinTree880_t2_b1_c787

private theorem chk_klMinTree880_t2_b1_c789 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 574 klMinTree880_t2_b1_c789 = true := rfl

private theorem chk_klMinTree880_t2_b1_c790 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1303 klMinTree880_t2_b1_c790 = true := rfl

private theorem chk_klMinTree880_t2_b1_c791 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3490 klMinTree880_t2_b1_c791 = true := rfl

private theorem chk_klMinTree880_t2_b1_c792 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5677 klMinTree880_t2_b1_c792 = true := rfl

private theorem chk_klMinTree880_t2_b1_n793 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1303 klMinTree880_t2_b1_n793 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c790 chk_klMinTree880_t2_b1_c791 chk_klMinTree880_t2_b1_c792

private theorem chk_klMinTree880_t2_b1_c794 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2032 klMinTree880_t2_b1_c794 = true := rfl

private theorem chk_klMinTree880_t2_b1_n795 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 574 klMinTree880_t2_b1_n795 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c789 chk_klMinTree880_t2_b1_n793 chk_klMinTree880_t2_b1_c794

private theorem chk_klMinTree880_t2_b1_n796 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 88 klMinTree880_t2_b1_n796 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n784 chk_klMinTree880_t2_b1_n788 chk_klMinTree880_t2_b1_n795

private theorem chk_klMinTree880_t2_b1_c797 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 169 klMinTree880_t2_b1_c797 = true := rfl

private theorem chk_klMinTree880_t2_b1_c798 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 898 klMinTree880_t2_b1_c798 = true := rfl

private theorem chk_klMinTree880_t2_b1_c799 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1627 klMinTree880_t2_b1_c799 = true := rfl

private theorem chk_klMinTree880_t2_b1_n800 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 169 klMinTree880_t2_b1_n800 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c797 chk_klMinTree880_t2_b1_c798 chk_klMinTree880_t2_b1_c799

private theorem chk_klMinTree880_t2_b1_c801 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 412 klMinTree880_t2_b1_c801 = true := rfl

private theorem chk_klMinTree880_t2_b1_c802 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1141 klMinTree880_t2_b1_c802 = true := rfl

private theorem chk_klMinTree880_t2_b1_c803 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1870 klMinTree880_t2_b1_c803 = true := rfl

private theorem chk_klMinTree880_t2_b1_n804 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 412 klMinTree880_t2_b1_n804 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c801 chk_klMinTree880_t2_b1_c802 chk_klMinTree880_t2_b1_c803

private theorem chk_klMinTree880_t2_b1_c805 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 655 klMinTree880_t2_b1_c805 = true := rfl

private theorem chk_klMinTree880_t2_b1_c806 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1384 klMinTree880_t2_b1_c806 = true := rfl

private theorem chk_klMinTree880_t2_b1_c807 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2113 klMinTree880_t2_b1_c807 = true := rfl

private theorem chk_klMinTree880_t2_b1_n808 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 655 klMinTree880_t2_b1_n808 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c805 chk_klMinTree880_t2_b1_c806 chk_klMinTree880_t2_b1_c807

private theorem chk_klMinTree880_t2_b1_n809 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 169 klMinTree880_t2_b1_n809 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n800 chk_klMinTree880_t2_b1_n804 chk_klMinTree880_t2_b1_n808

private theorem chk_klMinTree880_t2_b1_n810 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 7 klMinTree880_t2_b1_n810 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n780 chk_klMinTree880_t2_b1_n796 chk_klMinTree880_t2_b1_n809

private theorem chk_klMinTree880_t2_b1_c811 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 34 klMinTree880_t2_b1_c811 = true := rfl

private theorem chk_klMinTree880_t2_b1_c812 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 763 klMinTree880_t2_b1_c812 = true := rfl

private theorem chk_klMinTree880_t2_b1_c813 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1492 klMinTree880_t2_b1_c813 = true := rfl

private theorem chk_klMinTree880_t2_b1_n814 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 34 klMinTree880_t2_b1_n814 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c811 chk_klMinTree880_t2_b1_c812 chk_klMinTree880_t2_b1_c813

private theorem chk_klMinTree880_t2_b1_c815 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 277 klMinTree880_t2_b1_c815 = true := rfl

private theorem chk_klMinTree880_t2_b1_c816 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1006 klMinTree880_t2_b1_c816 = true := rfl

private theorem chk_klMinTree880_t2_b1_c817 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1735 klMinTree880_t2_b1_c817 = true := rfl

private theorem chk_klMinTree880_t2_b1_n818 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 277 klMinTree880_t2_b1_n818 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c815 chk_klMinTree880_t2_b1_c816 chk_klMinTree880_t2_b1_c817

private theorem chk_klMinTree880_t2_b1_c819 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 520 klMinTree880_t2_b1_c819 = true := rfl

private theorem chk_klMinTree880_t2_b1_c820 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1249 klMinTree880_t2_b1_c820 = true := rfl

private theorem chk_klMinTree880_t2_b1_c821 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1978 klMinTree880_t2_b1_c821 = true := rfl

private theorem chk_klMinTree880_t2_b1_n822 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 520 klMinTree880_t2_b1_n822 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c819 chk_klMinTree880_t2_b1_c820 chk_klMinTree880_t2_b1_c821

private theorem chk_klMinTree880_t2_b1_n823 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 34 klMinTree880_t2_b1_n823 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n814 chk_klMinTree880_t2_b1_n818 chk_klMinTree880_t2_b1_n822

private theorem chk_klMinTree880_t2_b1_c824 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 115 klMinTree880_t2_b1_c824 = true := rfl

private theorem chk_klMinTree880_t2_b1_c825 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 844 klMinTree880_t2_b1_c825 = true := rfl

private theorem chk_klMinTree880_t2_b1_c826 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3031 klMinTree880_t2_b1_c826 = true := rfl

private theorem chk_klMinTree880_t2_b1_c827 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5218 klMinTree880_t2_b1_c827 = true := rfl

private theorem chk_klMinTree880_t2_b1_n828 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 844 klMinTree880_t2_b1_n828 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c825 chk_klMinTree880_t2_b1_c826 chk_klMinTree880_t2_b1_c827

private theorem chk_klMinTree880_t2_b1_c829 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1573 klMinTree880_t2_b1_c829 = true := rfl

private theorem chk_klMinTree880_t2_b1_n830 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 115 klMinTree880_t2_b1_n830 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c824 chk_klMinTree880_t2_b1_n828 chk_klMinTree880_t2_b1_c829

private theorem chk_klMinTree880_t2_b1_c831 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 358 klMinTree880_t2_b1_c831 = true := rfl

private theorem chk_klMinTree880_t2_b1_c832 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2545 klMinTree880_t2_b1_c832 = true := rfl

private theorem chk_klMinTree880_t2_b1_c833 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4732 klMinTree880_t2_b1_c833 = true := rfl

private theorem chk_klMinTree880_t2_b1_n834 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 358 klMinTree880_t2_b1_n834 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c831 chk_klMinTree880_t2_b1_c832 chk_klMinTree880_t2_b1_c833

private theorem chk_klMinTree880_t2_b1_c835 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1087 klMinTree880_t2_b1_c835 = true := rfl

private theorem chk_klMinTree880_t2_b1_c836 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1816 klMinTree880_t2_b1_c836 = true := rfl

private theorem chk_klMinTree880_t2_b1_n837 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 358 klMinTree880_t2_b1_n837 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n834 chk_klMinTree880_t2_b1_c835 chk_klMinTree880_t2_b1_c836

private theorem chk_klMinTree880_t2_b1_c838 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 601 klMinTree880_t2_b1_c838 = true := rfl

private theorem chk_klMinTree880_t2_b1_c839 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1330 klMinTree880_t2_b1_c839 = true := rfl

private theorem chk_klMinTree880_t2_b1_c840 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2059 klMinTree880_t2_b1_c840 = true := rfl

private theorem chk_klMinTree880_t2_b1_n841 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 601 klMinTree880_t2_b1_n841 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c838 chk_klMinTree880_t2_b1_c839 chk_klMinTree880_t2_b1_c840

private theorem chk_klMinTree880_t2_b1_n842 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 115 klMinTree880_t2_b1_n842 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n830 chk_klMinTree880_t2_b1_n837 chk_klMinTree880_t2_b1_n841

private theorem chk_klMinTree880_t2_b1_c843 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 196 klMinTree880_t2_b1_c843 = true := rfl

private theorem chk_klMinTree880_t2_b1_c844 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 925 klMinTree880_t2_b1_c844 = true := rfl

private theorem chk_klMinTree880_t2_b1_c845 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1654 klMinTree880_t2_b1_c845 = true := rfl

private theorem chk_klMinTree880_t2_b1_n846 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 196 klMinTree880_t2_b1_n846 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c843 chk_klMinTree880_t2_b1_c844 chk_klMinTree880_t2_b1_c845

private theorem chk_klMinTree880_t2_b1_c847 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 439 klMinTree880_t2_b1_c847 = true := rfl

private theorem chk_klMinTree880_t2_b1_c848 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1168 klMinTree880_t2_b1_c848 = true := rfl

private theorem chk_klMinTree880_t2_b1_c849 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1897 klMinTree880_t2_b1_c849 = true := rfl

private theorem chk_klMinTree880_t2_b1_n850 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 439 klMinTree880_t2_b1_n850 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c847 chk_klMinTree880_t2_b1_c848 chk_klMinTree880_t2_b1_c849

private theorem chk_klMinTree880_t2_b1_c851 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 682 klMinTree880_t2_b1_c851 = true := rfl

private theorem chk_klMinTree880_t2_b1_c852 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1411 klMinTree880_t2_b1_c852 = true := rfl

private theorem chk_klMinTree880_t2_b1_c853 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2140 klMinTree880_t2_b1_c853 = true := rfl

private theorem chk_klMinTree880_t2_b1_n854 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 682 klMinTree880_t2_b1_n854 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c851 chk_klMinTree880_t2_b1_c852 chk_klMinTree880_t2_b1_c853

private theorem chk_klMinTree880_t2_b1_n855 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 196 klMinTree880_t2_b1_n855 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n846 chk_klMinTree880_t2_b1_n850 chk_klMinTree880_t2_b1_n854

private theorem chk_klMinTree880_t2_b1_n856 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 34 klMinTree880_t2_b1_n856 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n823 chk_klMinTree880_t2_b1_n842 chk_klMinTree880_t2_b1_n855

private theorem chk_klMinTree880_t2_b1_c857 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 61 klMinTree880_t2_b1_c857 = true := rfl

private theorem chk_klMinTree880_t2_b1_c858 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 790 klMinTree880_t2_b1_c858 = true := rfl

private theorem chk_klMinTree880_t2_b1_c859 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1519 klMinTree880_t2_b1_c859 = true := rfl

private theorem chk_klMinTree880_t2_b1_n860 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 61 klMinTree880_t2_b1_n860 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c857 chk_klMinTree880_t2_b1_c858 chk_klMinTree880_t2_b1_c859

private theorem chk_klMinTree880_t2_b1_c861 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 304 klMinTree880_t2_b1_c861 = true := rfl

private theorem chk_klMinTree880_t2_b1_c862 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1033 klMinTree880_t2_b1_c862 = true := rfl

private theorem chk_klMinTree880_t2_b1_c863 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1762 klMinTree880_t2_b1_c863 = true := rfl

private theorem chk_klMinTree880_t2_b1_n864 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 304 klMinTree880_t2_b1_n864 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c861 chk_klMinTree880_t2_b1_c862 chk_klMinTree880_t2_b1_c863

private theorem chk_klMinTree880_t2_b1_c865 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 547 klMinTree880_t2_b1_c865 = true := rfl

private theorem chk_klMinTree880_t2_b1_c866 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1276 klMinTree880_t2_b1_c866 = true := rfl

private theorem chk_klMinTree880_t2_b1_c867 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2005 klMinTree880_t2_b1_c867 = true := rfl

private theorem chk_klMinTree880_t2_b1_n868 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 547 klMinTree880_t2_b1_n868 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c865 chk_klMinTree880_t2_b1_c866 chk_klMinTree880_t2_b1_c867

private theorem chk_klMinTree880_t2_b1_n869 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 61 klMinTree880_t2_b1_n869 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n860 chk_klMinTree880_t2_b1_n864 chk_klMinTree880_t2_b1_n868

private theorem chk_klMinTree880_t2_b1_c870 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 142 klMinTree880_t2_b1_c870 = true := rfl

private theorem chk_klMinTree880_t2_b1_c871 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 871 klMinTree880_t2_b1_c871 = true := rfl

private theorem chk_klMinTree880_t2_b1_c872 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1600 klMinTree880_t2_b1_c872 = true := rfl

private theorem chk_klMinTree880_t2_b1_n873 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 142 klMinTree880_t2_b1_n873 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c870 chk_klMinTree880_t2_b1_c871 chk_klMinTree880_t2_b1_c872

private theorem chk_klMinTree880_t2_b1_c874 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 385 klMinTree880_t2_b1_c874 = true := rfl

private theorem chk_klMinTree880_t2_b1_c875 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1114 klMinTree880_t2_b1_c875 = true := rfl

private theorem chk_klMinTree880_t2_b1_c876 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1843 klMinTree880_t2_b1_c876 = true := rfl

private theorem chk_klMinTree880_t2_b1_n877 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 385 klMinTree880_t2_b1_n877 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c874 chk_klMinTree880_t2_b1_c875 chk_klMinTree880_t2_b1_c876

private theorem chk_klMinTree880_t2_b1_c878 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 628 klMinTree880_t2_b1_c878 = true := rfl

private theorem chk_klMinTree880_t2_b1_c879 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1357 klMinTree880_t2_b1_c879 = true := rfl

private theorem chk_klMinTree880_t2_b1_c880 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2086 klMinTree880_t2_b1_c880 = true := rfl

private theorem chk_klMinTree880_t2_b1_n881 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 628 klMinTree880_t2_b1_n881 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c878 chk_klMinTree880_t2_b1_c879 chk_klMinTree880_t2_b1_c880

private theorem chk_klMinTree880_t2_b1_n882 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 142 klMinTree880_t2_b1_n882 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n873 chk_klMinTree880_t2_b1_n877 chk_klMinTree880_t2_b1_n881

private theorem chk_klMinTree880_t2_b1_c883 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 223 klMinTree880_t2_b1_c883 = true := rfl

private theorem chk_klMinTree880_t2_b1_c884 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 952 klMinTree880_t2_b1_c884 = true := rfl

private theorem chk_klMinTree880_t2_b1_c885 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1681 klMinTree880_t2_b1_c885 = true := rfl

private theorem chk_klMinTree880_t2_b1_n886 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 223 klMinTree880_t2_b1_n886 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c883 chk_klMinTree880_t2_b1_c884 chk_klMinTree880_t2_b1_c885

private theorem chk_klMinTree880_t2_b1_c887 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 466 klMinTree880_t2_b1_c887 = true := rfl

private theorem chk_klMinTree880_t2_b1_c888 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1195 klMinTree880_t2_b1_c888 = true := rfl

private theorem chk_klMinTree880_t2_b1_c889 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1924 klMinTree880_t2_b1_c889 = true := rfl

private theorem chk_klMinTree880_t2_b1_n890 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 466 klMinTree880_t2_b1_n890 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c887 chk_klMinTree880_t2_b1_c888 chk_klMinTree880_t2_b1_c889

private theorem chk_klMinTree880_t2_b1_c891 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 709 klMinTree880_t2_b1_c891 = true := rfl

private theorem chk_klMinTree880_t2_b1_c892 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1438 klMinTree880_t2_b1_c892 = true := rfl

private theorem chk_klMinTree880_t2_b1_c893 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2167 klMinTree880_t2_b1_c893 = true := rfl

private theorem chk_klMinTree880_t2_b1_n894 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 709 klMinTree880_t2_b1_n894 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c891 chk_klMinTree880_t2_b1_c892 chk_klMinTree880_t2_b1_c893

private theorem chk_klMinTree880_t2_b1_n895 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 223 klMinTree880_t2_b1_n895 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n886 chk_klMinTree880_t2_b1_n890 chk_klMinTree880_t2_b1_n894

private theorem chk_klMinTree880_t2_b1_n896 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 61 klMinTree880_t2_b1_n896 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n869 chk_klMinTree880_t2_b1_n882 chk_klMinTree880_t2_b1_n895

private theorem chk_klMinTree880_t2_p120 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 7 klMinTree880_t2_p120 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n810 chk_klMinTree880_t2_b1_n856 chk_klMinTree880_t2_b1_n896

private theorem chk_klMinTree880_t2_b1_c897 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 16 klMinTree880_t2_b1_c897 = true := rfl

private theorem chk_klMinTree880_t2_b1_c898 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 745 klMinTree880_t2_b1_c898 = true := rfl

private theorem chk_klMinTree880_t2_b1_c899 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1474 klMinTree880_t2_b1_c899 = true := rfl

private theorem chk_klMinTree880_t2_b1_n900 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 16 klMinTree880_t2_b1_n900 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c897 chk_klMinTree880_t2_b1_c898 chk_klMinTree880_t2_b1_c899

private theorem chk_klMinTree880_t2_b1_c901 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 259 klMinTree880_t2_b1_c901 = true := rfl

private theorem chk_klMinTree880_t2_b1_c902 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 988 klMinTree880_t2_b1_c902 = true := rfl

private theorem chk_klMinTree880_t2_b1_c903 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1717 klMinTree880_t2_b1_c903 = true := rfl

private theorem chk_klMinTree880_t2_b1_n904 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 259 klMinTree880_t2_b1_n904 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c901 chk_klMinTree880_t2_b1_c902 chk_klMinTree880_t2_b1_c903

private theorem chk_klMinTree880_t2_b1_c905 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 502 klMinTree880_t2_b1_c905 = true := rfl

private theorem chk_klMinTree880_t2_b1_c906 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1231 klMinTree880_t2_b1_c906 = true := rfl

private theorem chk_klMinTree880_t2_b1_c907 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1960 klMinTree880_t2_b1_c907 = true := rfl

private theorem chk_klMinTree880_t2_b1_n908 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 502 klMinTree880_t2_b1_n908 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c905 chk_klMinTree880_t2_b1_c906 chk_klMinTree880_t2_b1_c907

private theorem chk_klMinTree880_t2_b1_n909 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 16 klMinTree880_t2_b1_n909 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n900 chk_klMinTree880_t2_b1_n904 chk_klMinTree880_t2_b1_n908

private theorem chk_klMinTree880_t2_b1_c910 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 97 klMinTree880_t2_b1_c910 = true := rfl

private theorem chk_klMinTree880_t2_b1_c911 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 826 klMinTree880_t2_b1_c911 = true := rfl

private theorem chk_klMinTree880_t2_b1_c912 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1555 klMinTree880_t2_b1_c912 = true := rfl

private theorem chk_klMinTree880_t2_b1_n913 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 97 klMinTree880_t2_b1_n913 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c910 chk_klMinTree880_t2_b1_c911 chk_klMinTree880_t2_b1_c912

private theorem chk_klMinTree880_t2_b1_c914 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 340 klMinTree880_t2_b1_c914 = true := rfl

private theorem chk_klMinTree880_t2_b1_c915 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1069 klMinTree880_t2_b1_c915 = true := rfl

private theorem chk_klMinTree880_t2_b1_c916 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1798 klMinTree880_t2_b1_c916 = true := rfl

private theorem chk_klMinTree880_t2_b1_n917 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 340 klMinTree880_t2_b1_n917 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c914 chk_klMinTree880_t2_b1_c915 chk_klMinTree880_t2_b1_c916

private theorem chk_klMinTree880_t2_b1_c918 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 583 klMinTree880_t2_b1_c918 = true := rfl

private theorem chk_klMinTree880_t2_b1_c919 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1312 klMinTree880_t2_b1_c919 = true := rfl

private theorem chk_klMinTree880_t2_b1_c920 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2041 klMinTree880_t2_b1_c920 = true := rfl

private theorem chk_klMinTree880_t2_b1_n921 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 583 klMinTree880_t2_b1_n921 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c918 chk_klMinTree880_t2_b1_c919 chk_klMinTree880_t2_b1_c920

private theorem chk_klMinTree880_t2_b1_n922 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 97 klMinTree880_t2_b1_n922 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n913 chk_klMinTree880_t2_b1_n917 chk_klMinTree880_t2_b1_n921

private theorem chk_klMinTree880_t2_b1_c923 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 178 klMinTree880_t2_b1_c923 = true := rfl

private theorem chk_klMinTree880_t2_b1_c924 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 907 klMinTree880_t2_b1_c924 = true := rfl

private theorem chk_klMinTree880_t2_b1_c925 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1636 klMinTree880_t2_b1_c925 = true := rfl

private theorem chk_klMinTree880_t2_b1_n926 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 178 klMinTree880_t2_b1_n926 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c923 chk_klMinTree880_t2_b1_c924 chk_klMinTree880_t2_b1_c925

private theorem chk_klMinTree880_t2_b1_c927 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 421 klMinTree880_t2_b1_c927 = true := rfl

private theorem chk_klMinTree880_t2_b1_c928 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1150 klMinTree880_t2_b1_c928 = true := rfl

private theorem chk_klMinTree880_t2_b1_c929 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1879 klMinTree880_t2_b1_c929 = true := rfl

private theorem chk_klMinTree880_t2_b1_n930 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 421 klMinTree880_t2_b1_n930 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c927 chk_klMinTree880_t2_b1_c928 chk_klMinTree880_t2_b1_c929

private theorem chk_klMinTree880_t2_b1_c931 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 664 klMinTree880_t2_b1_c931 = true := rfl

private theorem chk_klMinTree880_t2_b1_c932 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1393 klMinTree880_t2_b1_c932 = true := rfl

private theorem chk_klMinTree880_t2_b1_c933 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3580 klMinTree880_t2_b1_c933 = true := rfl

private theorem chk_klMinTree880_t2_b1_c934 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5767 klMinTree880_t2_b1_c934 = true := rfl

private theorem chk_klMinTree880_t2_b1_n935 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1393 klMinTree880_t2_b1_n935 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c932 chk_klMinTree880_t2_b1_c933 chk_klMinTree880_t2_b1_c934

private theorem chk_klMinTree880_t2_b1_c936 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2122 klMinTree880_t2_b1_c936 = true := rfl

private theorem chk_klMinTree880_t2_b1_n937 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 664 klMinTree880_t2_b1_n937 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c931 chk_klMinTree880_t2_b1_n935 chk_klMinTree880_t2_b1_c936

private theorem chk_klMinTree880_t2_b1_n938 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 178 klMinTree880_t2_b1_n938 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n926 chk_klMinTree880_t2_b1_n930 chk_klMinTree880_t2_b1_n937

private theorem chk_klMinTree880_t2_b1_n939 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 16 klMinTree880_t2_b1_n939 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n909 chk_klMinTree880_t2_b1_n922 chk_klMinTree880_t2_b1_n938

private theorem chk_klMinTree880_t2_b1_c940 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 43 klMinTree880_t2_b1_c940 = true := rfl

private theorem chk_klMinTree880_t2_b1_c941 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 772 klMinTree880_t2_b1_c941 = true := rfl

private theorem chk_klMinTree880_t2_b1_c942 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1501 klMinTree880_t2_b1_c942 = true := rfl

private theorem chk_klMinTree880_t2_b1_n943 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 43 klMinTree880_t2_b1_n943 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c940 chk_klMinTree880_t2_b1_c941 chk_klMinTree880_t2_b1_c942

private theorem chk_klMinTree880_t2_b1_c944 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 286 klMinTree880_t2_b1_c944 = true := rfl

private theorem chk_klMinTree880_t2_b1_c945 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1015 klMinTree880_t2_b1_c945 = true := rfl

private theorem chk_klMinTree880_t2_b1_c946 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1744 klMinTree880_t2_b1_c946 = true := rfl

private theorem chk_klMinTree880_t2_b1_n947 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 286 klMinTree880_t2_b1_n947 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c944 chk_klMinTree880_t2_b1_c945 chk_klMinTree880_t2_b1_c946

private theorem chk_klMinTree880_t2_b1_c948 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 529 klMinTree880_t2_b1_c948 = true := rfl

private theorem chk_klMinTree880_t2_b1_c949 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1258 klMinTree880_t2_b1_c949 = true := rfl

private theorem chk_klMinTree880_t2_b1_c950 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1987 klMinTree880_t2_b1_c950 = true := rfl

private theorem chk_klMinTree880_t2_b1_n951 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 529 klMinTree880_t2_b1_n951 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c948 chk_klMinTree880_t2_b1_c949 chk_klMinTree880_t2_b1_c950

private theorem chk_klMinTree880_t2_b1_n952 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 43 klMinTree880_t2_b1_n952 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n943 chk_klMinTree880_t2_b1_n947 chk_klMinTree880_t2_b1_n951

private theorem chk_klMinTree880_t2_b1_c953 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 124 klMinTree880_t2_b1_c953 = true := rfl

private theorem chk_klMinTree880_t2_b1_c954 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 853 klMinTree880_t2_b1_c954 = true := rfl

private theorem chk_klMinTree880_t2_b1_c955 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1582 klMinTree880_t2_b1_c955 = true := rfl

private theorem chk_klMinTree880_t2_b1_n956 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 124 klMinTree880_t2_b1_n956 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c953 chk_klMinTree880_t2_b1_c954 chk_klMinTree880_t2_b1_c955

private theorem chk_klMinTree880_t2_b1_c957 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 367 klMinTree880_t2_b1_c957 = true := rfl

private theorem chk_klMinTree880_t2_b1_c958 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1096 klMinTree880_t2_b1_c958 = true := rfl

private theorem chk_klMinTree880_t2_b1_c959 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1825 klMinTree880_t2_b1_c959 = true := rfl

private theorem chk_klMinTree880_t2_b1_n960 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 367 klMinTree880_t2_b1_n960 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c957 chk_klMinTree880_t2_b1_c958 chk_klMinTree880_t2_b1_c959

private theorem chk_klMinTree880_t2_b1_c961 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 610 klMinTree880_t2_b1_c961 = true := rfl

private theorem chk_klMinTree880_t2_b1_c962 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1339 klMinTree880_t2_b1_c962 = true := rfl

private theorem chk_klMinTree880_t2_b1_c963 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2068 klMinTree880_t2_b1_c963 = true := rfl

private theorem chk_klMinTree880_t2_b1_n964 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 610 klMinTree880_t2_b1_n964 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c961 chk_klMinTree880_t2_b1_c962 chk_klMinTree880_t2_b1_c963

private theorem chk_klMinTree880_t2_b1_n965 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 124 klMinTree880_t2_b1_n965 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n956 chk_klMinTree880_t2_b1_n960 chk_klMinTree880_t2_b1_n964

private theorem chk_klMinTree880_t2_b1_c966 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 205 klMinTree880_t2_b1_c966 = true := rfl

private theorem chk_klMinTree880_t2_b1_c967 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 934 klMinTree880_t2_b1_c967 = true := rfl

private theorem chk_klMinTree880_t2_b1_c968 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1663 klMinTree880_t2_b1_c968 = true := rfl

private theorem chk_klMinTree880_t2_b1_c969 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3850 klMinTree880_t2_b1_c969 = true := rfl

private theorem chk_klMinTree880_t2_b1_c970 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 6037 klMinTree880_t2_b1_c970 = true := rfl

private theorem chk_klMinTree880_t2_b1_n971 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1663 klMinTree880_t2_b1_n971 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c968 chk_klMinTree880_t2_b1_c969 chk_klMinTree880_t2_b1_c970

private theorem chk_klMinTree880_t2_b1_n972 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 205 klMinTree880_t2_b1_n972 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c966 chk_klMinTree880_t2_b1_c967 chk_klMinTree880_t2_b1_n971

private theorem chk_klMinTree880_t2_b1_c973 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 448 klMinTree880_t2_b1_c973 = true := rfl

private theorem chk_klMinTree880_t2_b1_c974 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1177 klMinTree880_t2_b1_c974 = true := rfl

private theorem chk_klMinTree880_t2_b1_c975 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1906 klMinTree880_t2_b1_c975 = true := rfl

private theorem chk_klMinTree880_t2_b1_n976 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 448 klMinTree880_t2_b1_n976 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c973 chk_klMinTree880_t2_b1_c974 chk_klMinTree880_t2_b1_c975

private theorem chk_klMinTree880_t2_b1_c977 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 691 klMinTree880_t2_b1_c977 = true := rfl

private theorem chk_klMinTree880_t2_b1_c978 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1420 klMinTree880_t2_b1_c978 = true := rfl

private theorem chk_klMinTree880_t2_b1_c979 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2149 klMinTree880_t2_b1_c979 = true := rfl

private theorem chk_klMinTree880_t2_b1_n980 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 691 klMinTree880_t2_b1_n980 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c977 chk_klMinTree880_t2_b1_c978 chk_klMinTree880_t2_b1_c979

private theorem chk_klMinTree880_t2_b1_n981 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 205 klMinTree880_t2_b1_n981 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n972 chk_klMinTree880_t2_b1_n976 chk_klMinTree880_t2_b1_n980

private theorem chk_klMinTree880_t2_b1_n982 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 43 klMinTree880_t2_b1_n982 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n952 chk_klMinTree880_t2_b1_n965 chk_klMinTree880_t2_b1_n981

private theorem chk_klMinTree880_t2_b1_c983 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 70 klMinTree880_t2_b1_c983 = true := rfl

private theorem chk_klMinTree880_t2_b1_c984 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 799 klMinTree880_t2_b1_c984 = true := rfl

private theorem chk_klMinTree880_t2_b1_c985 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1528 klMinTree880_t2_b1_c985 = true := rfl

private theorem chk_klMinTree880_t2_b1_c986 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3715 klMinTree880_t2_b1_c986 = true := rfl

private theorem chk_klMinTree880_t2_b1_c987 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5902 klMinTree880_t2_b1_c987 = true := rfl

private theorem chk_klMinTree880_t2_b1_n988 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1528 klMinTree880_t2_b1_n988 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c985 chk_klMinTree880_t2_b1_c986 chk_klMinTree880_t2_b1_c987

private theorem chk_klMinTree880_t2_b1_n989 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 70 klMinTree880_t2_b1_n989 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c983 chk_klMinTree880_t2_b1_c984 chk_klMinTree880_t2_b1_n988

private theorem chk_klMinTree880_t2_b1_c990 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 313 klMinTree880_t2_b1_c990 = true := rfl

private theorem chk_klMinTree880_t2_b1_c991 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1042 klMinTree880_t2_b1_c991 = true := rfl

private theorem chk_klMinTree880_t2_b1_c992 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1771 klMinTree880_t2_b1_c992 = true := rfl

private theorem chk_klMinTree880_t2_b1_n993 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 313 klMinTree880_t2_b1_n993 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c990 chk_klMinTree880_t2_b1_c991 chk_klMinTree880_t2_b1_c992

private theorem chk_klMinTree880_t2_b1_c994 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 556 klMinTree880_t2_b1_c994 = true := rfl

private theorem chk_klMinTree880_t2_b1_c995 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1285 klMinTree880_t2_b1_c995 = true := rfl

private theorem chk_klMinTree880_t2_b1_c996 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2014 klMinTree880_t2_b1_c996 = true := rfl

private theorem chk_klMinTree880_t2_b1_n997 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 556 klMinTree880_t2_b1_n997 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c994 chk_klMinTree880_t2_b1_c995 chk_klMinTree880_t2_b1_c996

private theorem chk_klMinTree880_t2_b1_n998 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 70 klMinTree880_t2_b1_n998 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n989 chk_klMinTree880_t2_b1_n993 chk_klMinTree880_t2_b1_n997

private theorem chk_klMinTree880_t2_b1_c999 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 151 klMinTree880_t2_b1_c999 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1000 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2338 klMinTree880_t2_b1_c1000 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1001 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4525 klMinTree880_t2_b1_c1001 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1002 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 151 klMinTree880_t2_b1_n1002 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c999 chk_klMinTree880_t2_b1_c1000 chk_klMinTree880_t2_b1_c1001

private theorem chk_klMinTree880_t2_b1_c1003 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 880 klMinTree880_t2_b1_c1003 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1004 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3067 klMinTree880_t2_b1_c1004 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1005 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5254 klMinTree880_t2_b1_c1005 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1006 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 880 klMinTree880_t2_b1_n1006 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c1003 chk_klMinTree880_t2_b1_c1004 chk_klMinTree880_t2_b1_c1005

private theorem chk_klMinTree880_t2_b1_c1007 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1609 klMinTree880_t2_b1_c1007 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1008 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 151 klMinTree880_t2_b1_n1008 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n1002 chk_klMinTree880_t2_b1_n1006 chk_klMinTree880_t2_b1_c1007

private theorem chk_klMinTree880_t2_b1_c1009 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 394 klMinTree880_t2_b1_c1009 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1010 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1123 klMinTree880_t2_b1_c1010 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1011 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1852 klMinTree880_t2_b1_c1011 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1012 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 394 klMinTree880_t2_b1_n1012 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c1009 chk_klMinTree880_t2_b1_c1010 chk_klMinTree880_t2_b1_c1011

private theorem chk_klMinTree880_t2_b1_c1013 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 637 klMinTree880_t2_b1_c1013 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1014 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2824 klMinTree880_t2_b1_c1014 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1015 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5011 klMinTree880_t2_b1_c1015 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1016 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 637 klMinTree880_t2_b1_n1016 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c1013 chk_klMinTree880_t2_b1_c1014 chk_klMinTree880_t2_b1_c1015

private theorem chk_klMinTree880_t2_b1_c1017 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1366 klMinTree880_t2_b1_c1017 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1018 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2095 klMinTree880_t2_b1_c1018 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1019 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 637 klMinTree880_t2_b1_n1019 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n1016 chk_klMinTree880_t2_b1_c1017 chk_klMinTree880_t2_b1_c1018

private theorem chk_klMinTree880_t2_b1_n1020 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 151 klMinTree880_t2_b1_n1020 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n1008 chk_klMinTree880_t2_b1_n1012 chk_klMinTree880_t2_b1_n1019

private theorem chk_klMinTree880_t2_b1_c1021 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 232 klMinTree880_t2_b1_c1021 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1022 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 961 klMinTree880_t2_b1_c1022 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1023 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1690 klMinTree880_t2_b1_c1023 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1024 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 232 klMinTree880_t2_b1_n1024 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c1021 chk_klMinTree880_t2_b1_c1022 chk_klMinTree880_t2_b1_c1023

private theorem chk_klMinTree880_t2_b1_c1025 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 475 klMinTree880_t2_b1_c1025 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1026 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2662 klMinTree880_t2_b1_c1026 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1027 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4849 klMinTree880_t2_b1_c1027 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1028 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 475 klMinTree880_t2_b1_n1028 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c1025 chk_klMinTree880_t2_b1_c1026 chk_klMinTree880_t2_b1_c1027

private theorem chk_klMinTree880_t2_b1_c1029 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1204 klMinTree880_t2_b1_c1029 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1030 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3391 klMinTree880_t2_b1_c1030 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1031 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5578 klMinTree880_t2_b1_c1031 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1032 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1204 klMinTree880_t2_b1_n1032 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c1029 chk_klMinTree880_t2_b1_c1030 chk_klMinTree880_t2_b1_c1031

private theorem chk_klMinTree880_t2_b1_c1033 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1933 klMinTree880_t2_b1_c1033 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1034 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 475 klMinTree880_t2_b1_n1034 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n1028 chk_klMinTree880_t2_b1_n1032 chk_klMinTree880_t2_b1_c1033

private theorem chk_klMinTree880_t2_b1_c1035 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 718 klMinTree880_t2_b1_c1035 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1036 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1447 klMinTree880_t2_b1_c1036 = true := rfl

private theorem chk_klMinTree880_t2_b1_c1037 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2176 klMinTree880_t2_b1_c1037 = true := rfl

private theorem chk_klMinTree880_t2_b1_n1038 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 718 klMinTree880_t2_b1_n1038 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c1035 chk_klMinTree880_t2_b1_c1036 chk_klMinTree880_t2_b1_c1037

private theorem chk_klMinTree880_t2_b1_n1039 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 232 klMinTree880_t2_b1_n1039 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n1024 chk_klMinTree880_t2_b1_n1034 chk_klMinTree880_t2_b1_n1038

private theorem chk_klMinTree880_t2_b1_n1040 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 70 klMinTree880_t2_b1_n1040 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n998 chk_klMinTree880_t2_b1_n1020 chk_klMinTree880_t2_b1_n1039

private theorem chk_klMinTree880_t2_p121 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 16 klMinTree880_t2_p121 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n939 chk_klMinTree880_t2_b1_n982 chk_klMinTree880_t2_b1_n1040

/-- Verified `klMinCheckSub2` certificate shard `TwoH` (`65,730` leaves). -/
theorem klMinTree880_checkTwoH :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 7 klMinTree880_t2_p120 = true ∧
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 16 klMinTree880_t2_p121 = true :=
  ⟨chk_klMinTree880_t2_p120, chk_klMinTree880_t2_p121⟩

end
