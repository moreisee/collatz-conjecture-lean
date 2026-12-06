module

public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeZero
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeTwo

/-!
# Krasikov–Lagarias `γ = 22/25 = 0.880` Check Shard `ZeroM`

Kernel-verified `klMinCheckSub0` leaf-inequality shard covering `2` depth-3 subtrees
(`p220`, `p221`; `61,460` leaves) of `klMinTree880_t0`.
-/

@[expose] public section

private theorem chk_klMinTree880_t0_b2_c789 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 8 klMinTree880_t0_b2_c789 = true := rfl

private theorem chk_klMinTree880_t0_b2_c790 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 737 klMinTree880_t0_b2_c790 = true := rfl

private theorem chk_klMinTree880_t0_b2_c791 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1466 klMinTree880_t0_b2_c791 = true := rfl

private theorem chk_klMinTree880_t0_b2_n792 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 8 klMinTree880_t0_b2_n792 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c789 chk_klMinTree880_t0_b2_c790 chk_klMinTree880_t0_b2_c791

private theorem chk_klMinTree880_t0_b2_c793 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 251 klMinTree880_t0_b2_c793 = true := rfl

private theorem chk_klMinTree880_t0_b2_c794 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 980 klMinTree880_t0_b2_c794 = true := rfl

private theorem chk_klMinTree880_t0_b2_c795 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1709 klMinTree880_t0_b2_c795 = true := rfl

private theorem chk_klMinTree880_t0_b2_n796 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 251 klMinTree880_t0_b2_n796 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c793 chk_klMinTree880_t0_b2_c794 chk_klMinTree880_t0_b2_c795

private theorem chk_klMinTree880_t0_b2_c797 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 494 klMinTree880_t0_b2_c797 = true := rfl

private theorem chk_klMinTree880_t0_b2_c798 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1223 klMinTree880_t0_b2_c798 = true := rfl

private theorem chk_klMinTree880_t0_b2_c799 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1952 klMinTree880_t0_b2_c799 = true := rfl

private theorem chk_klMinTree880_t0_b2_n800 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 494 klMinTree880_t0_b2_n800 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c797 chk_klMinTree880_t0_b2_c798 chk_klMinTree880_t0_b2_c799

private theorem chk_klMinTree880_t0_b2_n801 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 8 klMinTree880_t0_b2_n801 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n792 chk_klMinTree880_t0_b2_n796 chk_klMinTree880_t0_b2_n800

private theorem chk_klMinTree880_t0_b2_c802 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 89 klMinTree880_t0_b2_c802 = true := rfl

private theorem chk_klMinTree880_t0_b2_c803 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 818 klMinTree880_t0_b2_c803 = true := rfl

private theorem chk_klMinTree880_t0_b2_c804 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1547 klMinTree880_t0_b2_c804 = true := rfl

private theorem chk_klMinTree880_t0_b2_n805 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 89 klMinTree880_t0_b2_n805 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c802 chk_klMinTree880_t0_b2_c803 chk_klMinTree880_t0_b2_c804

private theorem chk_klMinTree880_t0_b2_c806 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 332 klMinTree880_t0_b2_c806 = true := rfl

private theorem chk_klMinTree880_t0_b2_c807 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1061 klMinTree880_t0_b2_c807 = true := rfl

private theorem chk_klMinTree880_t0_b2_c808 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 1790 klMinTree880_t0_b2_c808 = true := rfl

private theorem chk_klMinTree880_t0_b2_c809 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 3977 klMinTree880_t0_b2_c809 = true := rfl

private theorem chk_klMinTree880_t0_b2_c810 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 6164 klMinTree880_t0_b2_c810 = true := rfl

private theorem chk_klMinTree880_t0_b2_n811 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1790 klMinTree880_t0_b2_n811 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c808 chk_klMinTree880_t0_b2_c809 chk_klMinTree880_t0_b2_c810

private theorem chk_klMinTree880_t0_b2_n812 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 332 klMinTree880_t0_b2_n812 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c806 chk_klMinTree880_t0_b2_c807 chk_klMinTree880_t0_b2_n811

private theorem chk_klMinTree880_t0_b2_c813 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 575 klMinTree880_t0_b2_c813 = true := rfl

private theorem chk_klMinTree880_t0_b2_c814 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1304 klMinTree880_t0_b2_c814 = true := rfl

private theorem chk_klMinTree880_t0_b2_c815 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2033 klMinTree880_t0_b2_c815 = true := rfl

private theorem chk_klMinTree880_t0_b2_n816 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 575 klMinTree880_t0_b2_n816 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c813 chk_klMinTree880_t0_b2_c814 chk_klMinTree880_t0_b2_c815

private theorem chk_klMinTree880_t0_b2_n817 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 89 klMinTree880_t0_b2_n817 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n805 chk_klMinTree880_t0_b2_n812 chk_klMinTree880_t0_b2_n816

private theorem chk_klMinTree880_t0_b2_c818 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 170 klMinTree880_t0_b2_c818 = true := rfl

private theorem chk_klMinTree880_t0_b2_c819 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 899 klMinTree880_t0_b2_c819 = true := rfl

private theorem chk_klMinTree880_t0_b2_c820 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1628 klMinTree880_t0_b2_c820 = true := rfl

private theorem chk_klMinTree880_t0_b2_n821 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 170 klMinTree880_t0_b2_n821 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c818 chk_klMinTree880_t0_b2_c819 chk_klMinTree880_t0_b2_c820

private theorem chk_klMinTree880_t0_b2_c822 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 413 klMinTree880_t0_b2_c822 = true := rfl

private theorem chk_klMinTree880_t0_b2_c823 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1142 klMinTree880_t0_b2_c823 = true := rfl

private theorem chk_klMinTree880_t0_b2_c824 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1871 klMinTree880_t0_b2_c824 = true := rfl

private theorem chk_klMinTree880_t0_b2_n825 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 413 klMinTree880_t0_b2_n825 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c822 chk_klMinTree880_t0_b2_c823 chk_klMinTree880_t0_b2_c824

private theorem chk_klMinTree880_t0_b2_c826 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 656 klMinTree880_t0_b2_c826 = true := rfl

private theorem chk_klMinTree880_t0_b2_c827 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1385 klMinTree880_t0_b2_c827 = true := rfl

private theorem chk_klMinTree880_t0_b2_c828 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2114 klMinTree880_t0_b2_c828 = true := rfl

private theorem chk_klMinTree880_t0_b2_n829 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 656 klMinTree880_t0_b2_n829 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c826 chk_klMinTree880_t0_b2_c827 chk_klMinTree880_t0_b2_c828

private theorem chk_klMinTree880_t0_b2_n830 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 170 klMinTree880_t0_b2_n830 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n821 chk_klMinTree880_t0_b2_n825 chk_klMinTree880_t0_b2_n829

private theorem chk_klMinTree880_t0_b2_n831 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 8 klMinTree880_t0_b2_n831 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n801 chk_klMinTree880_t0_b2_n817 chk_klMinTree880_t0_b2_n830

private theorem chk_klMinTree880_t0_b2_c832 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 35 klMinTree880_t0_b2_c832 = true := rfl

private theorem chk_klMinTree880_t0_b2_c833 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 764 klMinTree880_t0_b2_c833 = true := rfl

private theorem chk_klMinTree880_t0_b2_c834 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1493 klMinTree880_t0_b2_c834 = true := rfl

private theorem chk_klMinTree880_t0_b2_n835 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 35 klMinTree880_t0_b2_n835 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c832 chk_klMinTree880_t0_b2_c833 chk_klMinTree880_t0_b2_c834

private theorem chk_klMinTree880_t0_b2_c836 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 278 klMinTree880_t0_b2_c836 = true := rfl

private theorem chk_klMinTree880_t0_b2_c837 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1007 klMinTree880_t0_b2_c837 = true := rfl

private theorem chk_klMinTree880_t0_b2_c838 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1736 klMinTree880_t0_b2_c838 = true := rfl

private theorem chk_klMinTree880_t0_b2_n839 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 278 klMinTree880_t0_b2_n839 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c836 chk_klMinTree880_t0_b2_c837 chk_klMinTree880_t0_b2_c838

private theorem chk_klMinTree880_t0_b2_c840 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 521 klMinTree880_t0_b2_c840 = true := rfl

private theorem chk_klMinTree880_t0_b2_c841 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1250 klMinTree880_t0_b2_c841 = true := rfl

private theorem chk_klMinTree880_t0_b2_c842 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1979 klMinTree880_t0_b2_c842 = true := rfl

private theorem chk_klMinTree880_t0_b2_n843 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 521 klMinTree880_t0_b2_n843 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c840 chk_klMinTree880_t0_b2_c841 chk_klMinTree880_t0_b2_c842

private theorem chk_klMinTree880_t0_b2_n844 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 35 klMinTree880_t0_b2_n844 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n835 chk_klMinTree880_t0_b2_n839 chk_klMinTree880_t0_b2_n843

private theorem chk_klMinTree880_t0_b2_c845 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 116 klMinTree880_t0_b2_c845 = true := rfl

private theorem chk_klMinTree880_t0_b2_c846 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 845 klMinTree880_t0_b2_c846 = true := rfl

private theorem chk_klMinTree880_t0_b2_c847 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1574 klMinTree880_t0_b2_c847 = true := rfl

private theorem chk_klMinTree880_t0_b2_n848 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 116 klMinTree880_t0_b2_n848 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c845 chk_klMinTree880_t0_b2_c846 chk_klMinTree880_t0_b2_c847

private theorem chk_klMinTree880_t0_b2_c849 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 359 klMinTree880_t0_b2_c849 = true := rfl

private theorem chk_klMinTree880_t0_b2_c850 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1088 klMinTree880_t0_b2_c850 = true := rfl

private theorem chk_klMinTree880_t0_b2_c851 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1817 klMinTree880_t0_b2_c851 = true := rfl

private theorem chk_klMinTree880_t0_b2_n852 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 359 klMinTree880_t0_b2_n852 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c849 chk_klMinTree880_t0_b2_c850 chk_klMinTree880_t0_b2_c851

private theorem chk_klMinTree880_t0_b2_c853 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 602 klMinTree880_t0_b2_c853 = true := rfl

private theorem chk_klMinTree880_t0_b2_c854 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1331 klMinTree880_t0_b2_c854 = true := rfl

private theorem chk_klMinTree880_t0_b2_c855 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2060 klMinTree880_t0_b2_c855 = true := rfl

private theorem chk_klMinTree880_t0_b2_n856 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 602 klMinTree880_t0_b2_n856 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c853 chk_klMinTree880_t0_b2_c854 chk_klMinTree880_t0_b2_c855

private theorem chk_klMinTree880_t0_b2_n857 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 116 klMinTree880_t0_b2_n857 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n848 chk_klMinTree880_t0_b2_n852 chk_klMinTree880_t0_b2_n856

private theorem chk_klMinTree880_t0_b2_c858 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 197 klMinTree880_t0_b2_c858 = true := rfl

private theorem chk_klMinTree880_t0_b2_c859 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 2384 klMinTree880_t0_b2_c859 = true := rfl

private theorem chk_klMinTree880_t0_b2_c860 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 4571 klMinTree880_t0_b2_c860 = true := rfl

private theorem chk_klMinTree880_t0_b2_n861 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 197 klMinTree880_t0_b2_n861 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c858 chk_klMinTree880_t0_b2_c859 chk_klMinTree880_t0_b2_c860

private theorem chk_klMinTree880_t0_b2_c862 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 926 klMinTree880_t0_b2_c862 = true := rfl

private theorem chk_klMinTree880_t0_b2_c863 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1655 klMinTree880_t0_b2_c863 = true := rfl

private theorem chk_klMinTree880_t0_b2_n864 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 197 klMinTree880_t0_b2_n864 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n861 chk_klMinTree880_t0_b2_c862 chk_klMinTree880_t0_b2_c863

private theorem chk_klMinTree880_t0_b2_c865 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 440 klMinTree880_t0_b2_c865 = true := rfl

private theorem chk_klMinTree880_t0_b2_c866 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1169 klMinTree880_t0_b2_c866 = true := rfl

private theorem chk_klMinTree880_t0_b2_c867 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1898 klMinTree880_t0_b2_c867 = true := rfl

private theorem chk_klMinTree880_t0_b2_n868 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 440 klMinTree880_t0_b2_n868 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c865 chk_klMinTree880_t0_b2_c866 chk_klMinTree880_t0_b2_c867

private theorem chk_klMinTree880_t0_b2_c869 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 683 klMinTree880_t0_b2_c869 = true := rfl

private theorem chk_klMinTree880_t0_b2_c870 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1412 klMinTree880_t0_b2_c870 = true := rfl

private theorem chk_klMinTree880_t0_b2_c871 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2141 klMinTree880_t0_b2_c871 = true := rfl

private theorem chk_klMinTree880_t0_b2_n872 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 683 klMinTree880_t0_b2_n872 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c869 chk_klMinTree880_t0_b2_c870 chk_klMinTree880_t0_b2_c871

private theorem chk_klMinTree880_t0_b2_n873 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 197 klMinTree880_t0_b2_n873 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n864 chk_klMinTree880_t0_b2_n868 chk_klMinTree880_t0_b2_n872

private theorem chk_klMinTree880_t0_b2_n874 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 35 klMinTree880_t0_b2_n874 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n844 chk_klMinTree880_t0_b2_n857 chk_klMinTree880_t0_b2_n873

private theorem chk_klMinTree880_t0_b2_c875 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 62 klMinTree880_t0_b2_c875 = true := rfl

private theorem chk_klMinTree880_t0_b2_c876 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 791 klMinTree880_t0_b2_c876 = true := rfl

private theorem chk_klMinTree880_t0_b2_c877 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1520 klMinTree880_t0_b2_c877 = true := rfl

private theorem chk_klMinTree880_t0_b2_n878 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 62 klMinTree880_t0_b2_n878 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c875 chk_klMinTree880_t0_b2_c876 chk_klMinTree880_t0_b2_c877

private theorem chk_klMinTree880_t0_b2_c879 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 305 klMinTree880_t0_b2_c879 = true := rfl

private theorem chk_klMinTree880_t0_b2_c880 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1034 klMinTree880_t0_b2_c880 = true := rfl

private theorem chk_klMinTree880_t0_b2_c881 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1763 klMinTree880_t0_b2_c881 = true := rfl

private theorem chk_klMinTree880_t0_b2_n882 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 305 klMinTree880_t0_b2_n882 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c879 chk_klMinTree880_t0_b2_c880 chk_klMinTree880_t0_b2_c881

private theorem chk_klMinTree880_t0_b2_c883 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 548 klMinTree880_t0_b2_c883 = true := rfl

private theorem chk_klMinTree880_t0_b2_c884 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1277 klMinTree880_t0_b2_c884 = true := rfl

private theorem chk_klMinTree880_t0_b2_c885 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2006 klMinTree880_t0_b2_c885 = true := rfl

private theorem chk_klMinTree880_t0_b2_n886 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 548 klMinTree880_t0_b2_n886 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c883 chk_klMinTree880_t0_b2_c884 chk_klMinTree880_t0_b2_c885

private theorem chk_klMinTree880_t0_b2_n887 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 62 klMinTree880_t0_b2_n887 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n878 chk_klMinTree880_t0_b2_n882 chk_klMinTree880_t0_b2_n886

private theorem chk_klMinTree880_t0_b2_c888 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 143 klMinTree880_t0_b2_c888 = true := rfl

private theorem chk_klMinTree880_t0_b2_c889 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 872 klMinTree880_t0_b2_c889 = true := rfl

private theorem chk_klMinTree880_t0_b2_c890 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1601 klMinTree880_t0_b2_c890 = true := rfl

private theorem chk_klMinTree880_t0_b2_n891 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 143 klMinTree880_t0_b2_n891 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c888 chk_klMinTree880_t0_b2_c889 chk_klMinTree880_t0_b2_c890

private theorem chk_klMinTree880_t0_b2_c892 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 386 klMinTree880_t0_b2_c892 = true := rfl

private theorem chk_klMinTree880_t0_b2_c893 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1115 klMinTree880_t0_b2_c893 = true := rfl

private theorem chk_klMinTree880_t0_b2_c894 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1844 klMinTree880_t0_b2_c894 = true := rfl

private theorem chk_klMinTree880_t0_b2_n895 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 386 klMinTree880_t0_b2_n895 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c892 chk_klMinTree880_t0_b2_c893 chk_klMinTree880_t0_b2_c894

private theorem chk_klMinTree880_t0_b2_c896 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 629 klMinTree880_t0_b2_c896 = true := rfl

private theorem chk_klMinTree880_t0_b2_c897 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1358 klMinTree880_t0_b2_c897 = true := rfl

private theorem chk_klMinTree880_t0_b2_c898 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2087 klMinTree880_t0_b2_c898 = true := rfl

private theorem chk_klMinTree880_t0_b2_n899 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 629 klMinTree880_t0_b2_n899 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c896 chk_klMinTree880_t0_b2_c897 chk_klMinTree880_t0_b2_c898

private theorem chk_klMinTree880_t0_b2_n900 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 143 klMinTree880_t0_b2_n900 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n891 chk_klMinTree880_t0_b2_n895 chk_klMinTree880_t0_b2_n899

private theorem chk_klMinTree880_t0_b2_c901 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 224 klMinTree880_t0_b2_c901 = true := rfl

private theorem chk_klMinTree880_t0_b2_c902 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 953 klMinTree880_t0_b2_c902 = true := rfl

private theorem chk_klMinTree880_t0_b2_c903 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1682 klMinTree880_t0_b2_c903 = true := rfl

private theorem chk_klMinTree880_t0_b2_n904 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 224 klMinTree880_t0_b2_n904 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c901 chk_klMinTree880_t0_b2_c902 chk_klMinTree880_t0_b2_c903

private theorem chk_klMinTree880_t0_b2_c905 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 467 klMinTree880_t0_b2_c905 = true := rfl

private theorem chk_klMinTree880_t0_b2_c906 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1196 klMinTree880_t0_b2_c906 = true := rfl

private theorem chk_klMinTree880_t0_b2_c907 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1925 klMinTree880_t0_b2_c907 = true := rfl

private theorem chk_klMinTree880_t0_b2_n908 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 467 klMinTree880_t0_b2_n908 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c905 chk_klMinTree880_t0_b2_c906 chk_klMinTree880_t0_b2_c907

private theorem chk_klMinTree880_t0_b2_c909 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 710 klMinTree880_t0_b2_c909 = true := rfl

private theorem chk_klMinTree880_t0_b2_c910 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1439 klMinTree880_t0_b2_c910 = true := rfl

private theorem chk_klMinTree880_t0_b2_c911 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2168 klMinTree880_t0_b2_c911 = true := rfl

private theorem chk_klMinTree880_t0_b2_n912 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 710 klMinTree880_t0_b2_n912 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c909 chk_klMinTree880_t0_b2_c910 chk_klMinTree880_t0_b2_c911

private theorem chk_klMinTree880_t0_b2_n913 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 224 klMinTree880_t0_b2_n913 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n904 chk_klMinTree880_t0_b2_n908 chk_klMinTree880_t0_b2_n912

private theorem chk_klMinTree880_t0_b2_n914 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 62 klMinTree880_t0_b2_n914 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n887 chk_klMinTree880_t0_b2_n900 chk_klMinTree880_t0_b2_n913

private theorem chk_klMinTree880_t0_p220 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 8 klMinTree880_t0_p220 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n831 chk_klMinTree880_t0_b2_n874 chk_klMinTree880_t0_b2_n914

private theorem chk_klMinTree880_t0_b2_c915 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 17 klMinTree880_t0_b2_c915 = true := rfl

private theorem chk_klMinTree880_t0_b2_c916 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 746 klMinTree880_t0_b2_c916 = true := rfl

private theorem chk_klMinTree880_t0_b2_c917 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 2933 klMinTree880_t0_b2_c917 = true := rfl

private theorem chk_klMinTree880_t0_b2_c918 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 5120 klMinTree880_t0_b2_c918 = true := rfl

private theorem chk_klMinTree880_t0_b2_n919 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 746 klMinTree880_t0_b2_n919 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c916 chk_klMinTree880_t0_b2_c917 chk_klMinTree880_t0_b2_c918

private theorem chk_klMinTree880_t0_b2_c920 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1475 klMinTree880_t0_b2_c920 = true := rfl

private theorem chk_klMinTree880_t0_b2_n921 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 17 klMinTree880_t0_b2_n921 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c915 chk_klMinTree880_t0_b2_n919 chk_klMinTree880_t0_b2_c920

private theorem chk_klMinTree880_t0_b2_c922 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 260 klMinTree880_t0_b2_c922 = true := rfl

private theorem chk_klMinTree880_t0_b2_c923 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 989 klMinTree880_t0_b2_c923 = true := rfl

private theorem chk_klMinTree880_t0_b2_c924 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1718 klMinTree880_t0_b2_c924 = true := rfl

private theorem chk_klMinTree880_t0_b2_n925 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 260 klMinTree880_t0_b2_n925 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c922 chk_klMinTree880_t0_b2_c923 chk_klMinTree880_t0_b2_c924

private theorem chk_klMinTree880_t0_b2_c926 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 503 klMinTree880_t0_b2_c926 = true := rfl

private theorem chk_klMinTree880_t0_b2_c927 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1232 klMinTree880_t0_b2_c927 = true := rfl

private theorem chk_klMinTree880_t0_b2_c928 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1961 klMinTree880_t0_b2_c928 = true := rfl

private theorem chk_klMinTree880_t0_b2_n929 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 503 klMinTree880_t0_b2_n929 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c926 chk_klMinTree880_t0_b2_c927 chk_klMinTree880_t0_b2_c928

private theorem chk_klMinTree880_t0_b2_n930 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 17 klMinTree880_t0_b2_n930 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n921 chk_klMinTree880_t0_b2_n925 chk_klMinTree880_t0_b2_n929

private theorem chk_klMinTree880_t0_b2_c931 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 98 klMinTree880_t0_b2_c931 = true := rfl

private theorem chk_klMinTree880_t0_b2_c932 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 827 klMinTree880_t0_b2_c932 = true := rfl

private theorem chk_klMinTree880_t0_b2_c933 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1556 klMinTree880_t0_b2_c933 = true := rfl

private theorem chk_klMinTree880_t0_b2_n934 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 98 klMinTree880_t0_b2_n934 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c931 chk_klMinTree880_t0_b2_c932 chk_klMinTree880_t0_b2_c933

private theorem chk_klMinTree880_t0_b2_c935 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 341 klMinTree880_t0_b2_c935 = true := rfl

private theorem chk_klMinTree880_t0_b2_c936 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1070 klMinTree880_t0_b2_c936 = true := rfl

private theorem chk_klMinTree880_t0_b2_c937 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1799 klMinTree880_t0_b2_c937 = true := rfl

private theorem chk_klMinTree880_t0_b2_n938 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 341 klMinTree880_t0_b2_n938 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c935 chk_klMinTree880_t0_b2_c936 chk_klMinTree880_t0_b2_c937

private theorem chk_klMinTree880_t0_b2_c939 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 584 klMinTree880_t0_b2_c939 = true := rfl

private theorem chk_klMinTree880_t0_b2_c940 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1313 klMinTree880_t0_b2_c940 = true := rfl

private theorem chk_klMinTree880_t0_b2_c941 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2042 klMinTree880_t0_b2_c941 = true := rfl

private theorem chk_klMinTree880_t0_b2_n942 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 584 klMinTree880_t0_b2_n942 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c939 chk_klMinTree880_t0_b2_c940 chk_klMinTree880_t0_b2_c941

private theorem chk_klMinTree880_t0_b2_n943 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 98 klMinTree880_t0_b2_n943 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n934 chk_klMinTree880_t0_b2_n938 chk_klMinTree880_t0_b2_n942

private theorem chk_klMinTree880_t0_b2_c944 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 179 klMinTree880_t0_b2_c944 = true := rfl

private theorem chk_klMinTree880_t0_b2_c945 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 908 klMinTree880_t0_b2_c945 = true := rfl

private theorem chk_klMinTree880_t0_b2_c946 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 3095 klMinTree880_t0_b2_c946 = true := rfl

private theorem chk_klMinTree880_t0_b2_c947 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 5282 klMinTree880_t0_b2_c947 = true := rfl

private theorem chk_klMinTree880_t0_b2_n948 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 908 klMinTree880_t0_b2_n948 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c945 chk_klMinTree880_t0_b2_c946 chk_klMinTree880_t0_b2_c947

private theorem chk_klMinTree880_t0_b2_c949 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1637 klMinTree880_t0_b2_c949 = true := rfl

private theorem chk_klMinTree880_t0_b2_n950 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 179 klMinTree880_t0_b2_n950 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c944 chk_klMinTree880_t0_b2_n948 chk_klMinTree880_t0_b2_c949

private theorem chk_klMinTree880_t0_b2_c951 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 422 klMinTree880_t0_b2_c951 = true := rfl

private theorem chk_klMinTree880_t0_b2_c952 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1151 klMinTree880_t0_b2_c952 = true := rfl

private theorem chk_klMinTree880_t0_b2_c953 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1880 klMinTree880_t0_b2_c953 = true := rfl

private theorem chk_klMinTree880_t0_b2_n954 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 422 klMinTree880_t0_b2_n954 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c951 chk_klMinTree880_t0_b2_c952 chk_klMinTree880_t0_b2_c953

private theorem chk_klMinTree880_t0_b2_c955 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 665 klMinTree880_t0_b2_c955 = true := rfl

private theorem chk_klMinTree880_t0_b2_c956 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1394 klMinTree880_t0_b2_c956 = true := rfl

private theorem chk_klMinTree880_t0_b2_c957 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2123 klMinTree880_t0_b2_c957 = true := rfl

private theorem chk_klMinTree880_t0_b2_n958 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 665 klMinTree880_t0_b2_n958 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c955 chk_klMinTree880_t0_b2_c956 chk_klMinTree880_t0_b2_c957

private theorem chk_klMinTree880_t0_b2_n959 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 179 klMinTree880_t0_b2_n959 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n950 chk_klMinTree880_t0_b2_n954 chk_klMinTree880_t0_b2_n958

private theorem chk_klMinTree880_t0_b2_n960 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 17 klMinTree880_t0_b2_n960 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n930 chk_klMinTree880_t0_b2_n943 chk_klMinTree880_t0_b2_n959

private theorem chk_klMinTree880_t0_b2_c961 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 44 klMinTree880_t0_b2_c961 = true := rfl

private theorem chk_klMinTree880_t0_b2_c962 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 773 klMinTree880_t0_b2_c962 = true := rfl

private theorem chk_klMinTree880_t0_b2_c963 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1502 klMinTree880_t0_b2_c963 = true := rfl

private theorem chk_klMinTree880_t0_b2_n964 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 44 klMinTree880_t0_b2_n964 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c961 chk_klMinTree880_t0_b2_c962 chk_klMinTree880_t0_b2_c963

private theorem chk_klMinTree880_t0_b2_c965 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 287 klMinTree880_t0_b2_c965 = true := rfl

private theorem chk_klMinTree880_t0_b2_c966 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1016 klMinTree880_t0_b2_c966 = true := rfl

private theorem chk_klMinTree880_t0_b2_c967 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1745 klMinTree880_t0_b2_c967 = true := rfl

private theorem chk_klMinTree880_t0_b2_n968 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 287 klMinTree880_t0_b2_n968 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c965 chk_klMinTree880_t0_b2_c966 chk_klMinTree880_t0_b2_c967

private theorem chk_klMinTree880_t0_b2_c969 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 530 klMinTree880_t0_b2_c969 = true := rfl

private theorem chk_klMinTree880_t0_b2_c970 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1259 klMinTree880_t0_b2_c970 = true := rfl

private theorem chk_klMinTree880_t0_b2_c971 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1988 klMinTree880_t0_b2_c971 = true := rfl

private theorem chk_klMinTree880_t0_b2_n972 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 530 klMinTree880_t0_b2_n972 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c969 chk_klMinTree880_t0_b2_c970 chk_klMinTree880_t0_b2_c971

private theorem chk_klMinTree880_t0_b2_n973 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 44 klMinTree880_t0_b2_n973 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n964 chk_klMinTree880_t0_b2_n968 chk_klMinTree880_t0_b2_n972

private theorem chk_klMinTree880_t0_b2_c974 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 125 klMinTree880_t0_b2_c974 = true := rfl

private theorem chk_klMinTree880_t0_b2_c975 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 854 klMinTree880_t0_b2_c975 = true := rfl

private theorem chk_klMinTree880_t0_b2_c976 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1583 klMinTree880_t0_b2_c976 = true := rfl

private theorem chk_klMinTree880_t0_b2_n977 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 125 klMinTree880_t0_b2_n977 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c974 chk_klMinTree880_t0_b2_c975 chk_klMinTree880_t0_b2_c976

private theorem chk_klMinTree880_t0_b2_c978 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 368 klMinTree880_t0_b2_c978 = true := rfl

private theorem chk_klMinTree880_t0_b2_c979 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1097 klMinTree880_t0_b2_c979 = true := rfl

private theorem chk_klMinTree880_t0_b2_c980 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1826 klMinTree880_t0_b2_c980 = true := rfl

private theorem chk_klMinTree880_t0_b2_n981 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 368 klMinTree880_t0_b2_n981 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c978 chk_klMinTree880_t0_b2_c979 chk_klMinTree880_t0_b2_c980

private theorem chk_klMinTree880_t0_b2_c982 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 611 klMinTree880_t0_b2_c982 = true := rfl

private theorem chk_klMinTree880_t0_b2_c983 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1340 klMinTree880_t0_b2_c983 = true := rfl

private theorem chk_klMinTree880_t0_b2_c984 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2069 klMinTree880_t0_b2_c984 = true := rfl

private theorem chk_klMinTree880_t0_b2_n985 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 611 klMinTree880_t0_b2_n985 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c982 chk_klMinTree880_t0_b2_c983 chk_klMinTree880_t0_b2_c984

private theorem chk_klMinTree880_t0_b2_n986 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 125 klMinTree880_t0_b2_n986 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n977 chk_klMinTree880_t0_b2_n981 chk_klMinTree880_t0_b2_n985

private theorem chk_klMinTree880_t0_b2_c987 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 206 klMinTree880_t0_b2_c987 = true := rfl

private theorem chk_klMinTree880_t0_b2_c988 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 935 klMinTree880_t0_b2_c988 = true := rfl

private theorem chk_klMinTree880_t0_b2_c989 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1664 klMinTree880_t0_b2_c989 = true := rfl

private theorem chk_klMinTree880_t0_b2_n990 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 206 klMinTree880_t0_b2_n990 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c987 chk_klMinTree880_t0_b2_c988 chk_klMinTree880_t0_b2_c989

private theorem chk_klMinTree880_t0_b2_c991 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 449 klMinTree880_t0_b2_c991 = true := rfl

private theorem chk_klMinTree880_t0_b2_c992 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1178 klMinTree880_t0_b2_c992 = true := rfl

private theorem chk_klMinTree880_t0_b2_c993 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1907 klMinTree880_t0_b2_c993 = true := rfl

private theorem chk_klMinTree880_t0_b2_n994 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 449 klMinTree880_t0_b2_n994 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c991 chk_klMinTree880_t0_b2_c992 chk_klMinTree880_t0_b2_c993

private theorem chk_klMinTree880_t0_b2_c995 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 692 klMinTree880_t0_b2_c995 = true := rfl

private theorem chk_klMinTree880_t0_b2_c996 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1421 klMinTree880_t0_b2_c996 = true := rfl

private theorem chk_klMinTree880_t0_b2_c997 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2150 klMinTree880_t0_b2_c997 = true := rfl

private theorem chk_klMinTree880_t0_b2_n998 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 692 klMinTree880_t0_b2_n998 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c995 chk_klMinTree880_t0_b2_c996 chk_klMinTree880_t0_b2_c997

private theorem chk_klMinTree880_t0_b2_n999 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 206 klMinTree880_t0_b2_n999 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n990 chk_klMinTree880_t0_b2_n994 chk_klMinTree880_t0_b2_n998

private theorem chk_klMinTree880_t0_b2_n1000 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 44 klMinTree880_t0_b2_n1000 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n973 chk_klMinTree880_t0_b2_n986 chk_klMinTree880_t0_b2_n999

private theorem chk_klMinTree880_t0_b2_c1001 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 71 klMinTree880_t0_b2_c1001 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1002 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 800 klMinTree880_t0_b2_c1002 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1003 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1529 klMinTree880_t0_b2_c1003 = true := rfl

private theorem chk_klMinTree880_t0_b2_n1004 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 71 klMinTree880_t0_b2_n1004 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c1001 chk_klMinTree880_t0_b2_c1002 chk_klMinTree880_t0_b2_c1003

private theorem chk_klMinTree880_t0_b2_c1005 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 314 klMinTree880_t0_b2_c1005 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1006 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1043 klMinTree880_t0_b2_c1006 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1007 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1772 klMinTree880_t0_b2_c1007 = true := rfl

private theorem chk_klMinTree880_t0_b2_n1008 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 314 klMinTree880_t0_b2_n1008 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c1005 chk_klMinTree880_t0_b2_c1006 chk_klMinTree880_t0_b2_c1007

private theorem chk_klMinTree880_t0_b2_c1009 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 557 klMinTree880_t0_b2_c1009 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1010 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1286 klMinTree880_t0_b2_c1010 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1011 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2015 klMinTree880_t0_b2_c1011 = true := rfl

private theorem chk_klMinTree880_t0_b2_n1012 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 557 klMinTree880_t0_b2_n1012 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c1009 chk_klMinTree880_t0_b2_c1010 chk_klMinTree880_t0_b2_c1011

private theorem chk_klMinTree880_t0_b2_n1013 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 71 klMinTree880_t0_b2_n1013 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n1004 chk_klMinTree880_t0_b2_n1008 chk_klMinTree880_t0_b2_n1012

private theorem chk_klMinTree880_t0_b2_c1014 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 152 klMinTree880_t0_b2_c1014 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1015 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 881 klMinTree880_t0_b2_c1015 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1016 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1610 klMinTree880_t0_b2_c1016 = true := rfl

private theorem chk_klMinTree880_t0_b2_n1017 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 152 klMinTree880_t0_b2_n1017 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c1014 chk_klMinTree880_t0_b2_c1015 chk_klMinTree880_t0_b2_c1016

private theorem chk_klMinTree880_t0_b2_c1018 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 395 klMinTree880_t0_b2_c1018 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1019 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 1124 klMinTree880_t0_b2_c1019 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1020 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 3311 klMinTree880_t0_b2_c1020 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1021 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 5498 klMinTree880_t0_b2_c1021 = true := rfl

private theorem chk_klMinTree880_t0_b2_n1022 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1124 klMinTree880_t0_b2_n1022 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c1019 chk_klMinTree880_t0_b2_c1020 chk_klMinTree880_t0_b2_c1021

private theorem chk_klMinTree880_t0_b2_c1023 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1853 klMinTree880_t0_b2_c1023 = true := rfl

private theorem chk_klMinTree880_t0_b2_n1024 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 395 klMinTree880_t0_b2_n1024 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c1018 chk_klMinTree880_t0_b2_n1022 chk_klMinTree880_t0_b2_c1023

private theorem chk_klMinTree880_t0_b2_c1025 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 638 klMinTree880_t0_b2_c1025 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1026 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1367 klMinTree880_t0_b2_c1026 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1027 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2096 klMinTree880_t0_b2_c1027 = true := rfl

private theorem chk_klMinTree880_t0_b2_n1028 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 638 klMinTree880_t0_b2_n1028 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c1025 chk_klMinTree880_t0_b2_c1026 chk_klMinTree880_t0_b2_c1027

private theorem chk_klMinTree880_t0_b2_n1029 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 152 klMinTree880_t0_b2_n1029 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n1017 chk_klMinTree880_t0_b2_n1024 chk_klMinTree880_t0_b2_n1028

private theorem chk_klMinTree880_t0_b2_c1030 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 233 klMinTree880_t0_b2_c1030 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1031 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 962 klMinTree880_t0_b2_c1031 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1032 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1691 klMinTree880_t0_b2_c1032 = true := rfl

private theorem chk_klMinTree880_t0_b2_n1033 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 233 klMinTree880_t0_b2_n1033 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c1030 chk_klMinTree880_t0_b2_c1031 chk_klMinTree880_t0_b2_c1032

private theorem chk_klMinTree880_t0_b2_c1034 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 476 klMinTree880_t0_b2_c1034 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1035 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1205 klMinTree880_t0_b2_c1035 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1036 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1934 klMinTree880_t0_b2_c1036 = true := rfl

private theorem chk_klMinTree880_t0_b2_n1037 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 476 klMinTree880_t0_b2_n1037 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c1034 chk_klMinTree880_t0_b2_c1035 chk_klMinTree880_t0_b2_c1036

private theorem chk_klMinTree880_t0_b2_c1038 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 719 klMinTree880_t0_b2_c1038 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1039 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1448 klMinTree880_t0_b2_c1039 = true := rfl

private theorem chk_klMinTree880_t0_b2_c1040 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2177 klMinTree880_t0_b2_c1040 = true := rfl

private theorem chk_klMinTree880_t0_b2_n1041 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 719 klMinTree880_t0_b2_n1041 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c1038 chk_klMinTree880_t0_b2_c1039 chk_klMinTree880_t0_b2_c1040

private theorem chk_klMinTree880_t0_b2_n1042 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 233 klMinTree880_t0_b2_n1042 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n1033 chk_klMinTree880_t0_b2_n1037 chk_klMinTree880_t0_b2_n1041

private theorem chk_klMinTree880_t0_b2_n1043 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 71 klMinTree880_t0_b2_n1043 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n1013 chk_klMinTree880_t0_b2_n1029 chk_klMinTree880_t0_b2_n1042

private theorem chk_klMinTree880_t0_p221 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 17 klMinTree880_t0_p221 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n960 chk_klMinTree880_t0_b2_n1000 chk_klMinTree880_t0_b2_n1043

/-- Verified `klMinCheckSub0` certificate shard `ZeroM` (`61,460` leaves). -/
theorem klMinTree880_checkZeroM :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 8 klMinTree880_t0_p220 = true ∧
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 17 klMinTree880_t0_p221 = true :=
  ⟨chk_klMinTree880_t0_p220, chk_klMinTree880_t0_p221⟩

end
