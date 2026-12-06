module

public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeZero
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeTwo

/-!
# Krasikov–Lagarias `γ = 22/25 = 0.880` Check Shard `TwoD`

Kernel-verified `klMinCheckSub2` leaf-inequality shard covering `2` depth-3 subtrees
(`p021`, `p022`; `55,940` leaves) of `klMinTree880_t2`.
-/

@[expose] public section

private theorem chk_klMinTree880_t2_b0_c855 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 15 klMinTree880_t2_b0_c855 = true := rfl

private theorem chk_klMinTree880_t2_b0_c856 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 744 klMinTree880_t2_b0_c856 = true := rfl

private theorem chk_klMinTree880_t2_b0_c857 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1473 klMinTree880_t2_b0_c857 = true := rfl

private theorem chk_klMinTree880_t2_b0_n858 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 15 klMinTree880_t2_b0_n858 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c855 chk_klMinTree880_t2_b0_c856 chk_klMinTree880_t2_b0_c857

private theorem chk_klMinTree880_t2_b0_c859 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 258 klMinTree880_t2_b0_c859 = true := rfl

private theorem chk_klMinTree880_t2_b0_c860 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 987 klMinTree880_t2_b0_c860 = true := rfl

private theorem chk_klMinTree880_t2_b0_c861 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1716 klMinTree880_t2_b0_c861 = true := rfl

private theorem chk_klMinTree880_t2_b0_n862 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 258 klMinTree880_t2_b0_n862 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c859 chk_klMinTree880_t2_b0_c860 chk_klMinTree880_t2_b0_c861

private theorem chk_klMinTree880_t2_b0_c863 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 501 klMinTree880_t2_b0_c863 = true := rfl

private theorem chk_klMinTree880_t2_b0_c864 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1230 klMinTree880_t2_b0_c864 = true := rfl

private theorem chk_klMinTree880_t2_b0_c865 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1959 klMinTree880_t2_b0_c865 = true := rfl

private theorem chk_klMinTree880_t2_b0_n866 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 501 klMinTree880_t2_b0_n866 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c863 chk_klMinTree880_t2_b0_c864 chk_klMinTree880_t2_b0_c865

private theorem chk_klMinTree880_t2_b0_n867 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 15 klMinTree880_t2_b0_n867 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n858 chk_klMinTree880_t2_b0_n862 chk_klMinTree880_t2_b0_n866

private theorem chk_klMinTree880_t2_b0_c868 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 96 klMinTree880_t2_b0_c868 = true := rfl

private theorem chk_klMinTree880_t2_b0_c869 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 825 klMinTree880_t2_b0_c869 = true := rfl

private theorem chk_klMinTree880_t2_b0_c870 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1554 klMinTree880_t2_b0_c870 = true := rfl

private theorem chk_klMinTree880_t2_b0_n871 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 96 klMinTree880_t2_b0_n871 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c868 chk_klMinTree880_t2_b0_c869 chk_klMinTree880_t2_b0_c870

private theorem chk_klMinTree880_t2_b0_c872 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 339 klMinTree880_t2_b0_c872 = true := rfl

private theorem chk_klMinTree880_t2_b0_c873 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1068 klMinTree880_t2_b0_c873 = true := rfl

private theorem chk_klMinTree880_t2_b0_c874 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1797 klMinTree880_t2_b0_c874 = true := rfl

private theorem chk_klMinTree880_t2_b0_n875 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 339 klMinTree880_t2_b0_n875 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c872 chk_klMinTree880_t2_b0_c873 chk_klMinTree880_t2_b0_c874

private theorem chk_klMinTree880_t2_b0_c876 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 582 klMinTree880_t2_b0_c876 = true := rfl

private theorem chk_klMinTree880_t2_b0_c877 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1311 klMinTree880_t2_b0_c877 = true := rfl

private theorem chk_klMinTree880_t2_b0_c878 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2040 klMinTree880_t2_b0_c878 = true := rfl

private theorem chk_klMinTree880_t2_b0_n879 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 582 klMinTree880_t2_b0_n879 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c876 chk_klMinTree880_t2_b0_c877 chk_klMinTree880_t2_b0_c878

private theorem chk_klMinTree880_t2_b0_n880 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 96 klMinTree880_t2_b0_n880 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n871 chk_klMinTree880_t2_b0_n875 chk_klMinTree880_t2_b0_n879

private theorem chk_klMinTree880_t2_b0_c881 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 177 klMinTree880_t2_b0_c881 = true := rfl

private theorem chk_klMinTree880_t2_b0_c882 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 906 klMinTree880_t2_b0_c882 = true := rfl

private theorem chk_klMinTree880_t2_b0_c883 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1635 klMinTree880_t2_b0_c883 = true := rfl

private theorem chk_klMinTree880_t2_b0_n884 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 177 klMinTree880_t2_b0_n884 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c881 chk_klMinTree880_t2_b0_c882 chk_klMinTree880_t2_b0_c883

private theorem chk_klMinTree880_t2_b0_c885 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 420 klMinTree880_t2_b0_c885 = true := rfl

private theorem chk_klMinTree880_t2_b0_c886 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1149 klMinTree880_t2_b0_c886 = true := rfl

private theorem chk_klMinTree880_t2_b0_c887 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1878 klMinTree880_t2_b0_c887 = true := rfl

private theorem chk_klMinTree880_t2_b0_n888 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 420 klMinTree880_t2_b0_n888 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c885 chk_klMinTree880_t2_b0_c886 chk_klMinTree880_t2_b0_c887

private theorem chk_klMinTree880_t2_b0_c889 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 663 klMinTree880_t2_b0_c889 = true := rfl

private theorem chk_klMinTree880_t2_b0_c890 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1392 klMinTree880_t2_b0_c890 = true := rfl

private theorem chk_klMinTree880_t2_b0_c891 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2121 klMinTree880_t2_b0_c891 = true := rfl

private theorem chk_klMinTree880_t2_b0_n892 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 663 klMinTree880_t2_b0_n892 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c889 chk_klMinTree880_t2_b0_c890 chk_klMinTree880_t2_b0_c891

private theorem chk_klMinTree880_t2_b0_n893 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 177 klMinTree880_t2_b0_n893 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n884 chk_klMinTree880_t2_b0_n888 chk_klMinTree880_t2_b0_n892

private theorem chk_klMinTree880_t2_b0_n894 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 15 klMinTree880_t2_b0_n894 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n867 chk_klMinTree880_t2_b0_n880 chk_klMinTree880_t2_b0_n893

private theorem chk_klMinTree880_t2_b0_c895 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 42 klMinTree880_t2_b0_c895 = true := rfl

private theorem chk_klMinTree880_t2_b0_c896 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 771 klMinTree880_t2_b0_c896 = true := rfl

private theorem chk_klMinTree880_t2_b0_c897 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1500 klMinTree880_t2_b0_c897 = true := rfl

private theorem chk_klMinTree880_t2_b0_n898 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 42 klMinTree880_t2_b0_n898 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c895 chk_klMinTree880_t2_b0_c896 chk_klMinTree880_t2_b0_c897

private theorem chk_klMinTree880_t2_b0_c899 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 285 klMinTree880_t2_b0_c899 = true := rfl

private theorem chk_klMinTree880_t2_b0_c900 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1014 klMinTree880_t2_b0_c900 = true := rfl

private theorem chk_klMinTree880_t2_b0_c901 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1743 klMinTree880_t2_b0_c901 = true := rfl

private theorem chk_klMinTree880_t2_b0_n902 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 285 klMinTree880_t2_b0_n902 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c899 chk_klMinTree880_t2_b0_c900 chk_klMinTree880_t2_b0_c901

private theorem chk_klMinTree880_t2_b0_c903 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 528 klMinTree880_t2_b0_c903 = true := rfl

private theorem chk_klMinTree880_t2_b0_c904 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1257 klMinTree880_t2_b0_c904 = true := rfl

private theorem chk_klMinTree880_t2_b0_c905 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1986 klMinTree880_t2_b0_c905 = true := rfl

private theorem chk_klMinTree880_t2_b0_n906 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 528 klMinTree880_t2_b0_n906 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c903 chk_klMinTree880_t2_b0_c904 chk_klMinTree880_t2_b0_c905

private theorem chk_klMinTree880_t2_b0_n907 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 42 klMinTree880_t2_b0_n907 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n898 chk_klMinTree880_t2_b0_n902 chk_klMinTree880_t2_b0_n906

private theorem chk_klMinTree880_t2_b0_c908 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 123 klMinTree880_t2_b0_c908 = true := rfl

private theorem chk_klMinTree880_t2_b0_c909 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 852 klMinTree880_t2_b0_c909 = true := rfl

private theorem chk_klMinTree880_t2_b0_c910 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1581 klMinTree880_t2_b0_c910 = true := rfl

private theorem chk_klMinTree880_t2_b0_n911 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 123 klMinTree880_t2_b0_n911 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c908 chk_klMinTree880_t2_b0_c909 chk_klMinTree880_t2_b0_c910

private theorem chk_klMinTree880_t2_b0_c912 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 366 klMinTree880_t2_b0_c912 = true := rfl

private theorem chk_klMinTree880_t2_b0_c913 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1095 klMinTree880_t2_b0_c913 = true := rfl

private theorem chk_klMinTree880_t2_b0_c914 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1824 klMinTree880_t2_b0_c914 = true := rfl

private theorem chk_klMinTree880_t2_b0_n915 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 366 klMinTree880_t2_b0_n915 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c912 chk_klMinTree880_t2_b0_c913 chk_klMinTree880_t2_b0_c914

private theorem chk_klMinTree880_t2_b0_c916 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 609 klMinTree880_t2_b0_c916 = true := rfl

private theorem chk_klMinTree880_t2_b0_c917 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1338 klMinTree880_t2_b0_c917 = true := rfl

private theorem chk_klMinTree880_t2_b0_c918 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2067 klMinTree880_t2_b0_c918 = true := rfl

private theorem chk_klMinTree880_t2_b0_n919 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 609 klMinTree880_t2_b0_n919 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c916 chk_klMinTree880_t2_b0_c917 chk_klMinTree880_t2_b0_c918

private theorem chk_klMinTree880_t2_b0_n920 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 123 klMinTree880_t2_b0_n920 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n911 chk_klMinTree880_t2_b0_n915 chk_klMinTree880_t2_b0_n919

private theorem chk_klMinTree880_t2_b0_c921 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 204 klMinTree880_t2_b0_c921 = true := rfl

private theorem chk_klMinTree880_t2_b0_c922 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 933 klMinTree880_t2_b0_c922 = true := rfl

private theorem chk_klMinTree880_t2_b0_c923 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1662 klMinTree880_t2_b0_c923 = true := rfl

private theorem chk_klMinTree880_t2_b0_n924 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 204 klMinTree880_t2_b0_n924 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c921 chk_klMinTree880_t2_b0_c922 chk_klMinTree880_t2_b0_c923

private theorem chk_klMinTree880_t2_b0_c925 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 447 klMinTree880_t2_b0_c925 = true := rfl

private theorem chk_klMinTree880_t2_b0_c926 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1176 klMinTree880_t2_b0_c926 = true := rfl

private theorem chk_klMinTree880_t2_b0_c927 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1905 klMinTree880_t2_b0_c927 = true := rfl

private theorem chk_klMinTree880_t2_b0_n928 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 447 klMinTree880_t2_b0_n928 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c925 chk_klMinTree880_t2_b0_c926 chk_klMinTree880_t2_b0_c927

private theorem chk_klMinTree880_t2_b0_c929 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 690 klMinTree880_t2_b0_c929 = true := rfl

private theorem chk_klMinTree880_t2_b0_c930 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1419 klMinTree880_t2_b0_c930 = true := rfl

private theorem chk_klMinTree880_t2_b0_c931 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2148 klMinTree880_t2_b0_c931 = true := rfl

private theorem chk_klMinTree880_t2_b0_n932 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 690 klMinTree880_t2_b0_n932 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c929 chk_klMinTree880_t2_b0_c930 chk_klMinTree880_t2_b0_c931

private theorem chk_klMinTree880_t2_b0_n933 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 204 klMinTree880_t2_b0_n933 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n924 chk_klMinTree880_t2_b0_n928 chk_klMinTree880_t2_b0_n932

private theorem chk_klMinTree880_t2_b0_n934 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 42 klMinTree880_t2_b0_n934 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n907 chk_klMinTree880_t2_b0_n920 chk_klMinTree880_t2_b0_n933

private theorem chk_klMinTree880_t2_b0_c935 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 69 klMinTree880_t2_b0_c935 = true := rfl

private theorem chk_klMinTree880_t2_b0_c936 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 798 klMinTree880_t2_b0_c936 = true := rfl

private theorem chk_klMinTree880_t2_b0_c937 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1527 klMinTree880_t2_b0_c937 = true := rfl

private theorem chk_klMinTree880_t2_b0_n938 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 69 klMinTree880_t2_b0_n938 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c935 chk_klMinTree880_t2_b0_c936 chk_klMinTree880_t2_b0_c937

private theorem chk_klMinTree880_t2_b0_c939 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 312 klMinTree880_t2_b0_c939 = true := rfl

private theorem chk_klMinTree880_t2_b0_c940 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1041 klMinTree880_t2_b0_c940 = true := rfl

private theorem chk_klMinTree880_t2_b0_c941 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1770 klMinTree880_t2_b0_c941 = true := rfl

private theorem chk_klMinTree880_t2_b0_n942 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 312 klMinTree880_t2_b0_n942 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c939 chk_klMinTree880_t2_b0_c940 chk_klMinTree880_t2_b0_c941

private theorem chk_klMinTree880_t2_b0_c943 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 555 klMinTree880_t2_b0_c943 = true := rfl

private theorem chk_klMinTree880_t2_b0_c944 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1284 klMinTree880_t2_b0_c944 = true := rfl

private theorem chk_klMinTree880_t2_b0_c945 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2013 klMinTree880_t2_b0_c945 = true := rfl

private theorem chk_klMinTree880_t2_b0_n946 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 555 klMinTree880_t2_b0_n946 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c943 chk_klMinTree880_t2_b0_c944 chk_klMinTree880_t2_b0_c945

private theorem chk_klMinTree880_t2_b0_n947 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 69 klMinTree880_t2_b0_n947 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n938 chk_klMinTree880_t2_b0_n942 chk_klMinTree880_t2_b0_n946

private theorem chk_klMinTree880_t2_b0_c948 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 150 klMinTree880_t2_b0_c948 = true := rfl

private theorem chk_klMinTree880_t2_b0_c949 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 879 klMinTree880_t2_b0_c949 = true := rfl

private theorem chk_klMinTree880_t2_b0_c950 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1608 klMinTree880_t2_b0_c950 = true := rfl

private theorem chk_klMinTree880_t2_b0_n951 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 150 klMinTree880_t2_b0_n951 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c948 chk_klMinTree880_t2_b0_c949 chk_klMinTree880_t2_b0_c950

private theorem chk_klMinTree880_t2_b0_c952 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 393 klMinTree880_t2_b0_c952 = true := rfl

private theorem chk_klMinTree880_t2_b0_c953 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1122 klMinTree880_t2_b0_c953 = true := rfl

private theorem chk_klMinTree880_t2_b0_c954 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1851 klMinTree880_t2_b0_c954 = true := rfl

private theorem chk_klMinTree880_t2_b0_n955 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 393 klMinTree880_t2_b0_n955 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c952 chk_klMinTree880_t2_b0_c953 chk_klMinTree880_t2_b0_c954

private theorem chk_klMinTree880_t2_b0_c956 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 636 klMinTree880_t2_b0_c956 = true := rfl

private theorem chk_klMinTree880_t2_b0_c957 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1365 klMinTree880_t2_b0_c957 = true := rfl

private theorem chk_klMinTree880_t2_b0_c958 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2094 klMinTree880_t2_b0_c958 = true := rfl

private theorem chk_klMinTree880_t2_b0_n959 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 636 klMinTree880_t2_b0_n959 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c956 chk_klMinTree880_t2_b0_c957 chk_klMinTree880_t2_b0_c958

private theorem chk_klMinTree880_t2_b0_n960 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 150 klMinTree880_t2_b0_n960 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n951 chk_klMinTree880_t2_b0_n955 chk_klMinTree880_t2_b0_n959

private theorem chk_klMinTree880_t2_b0_c961 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 231 klMinTree880_t2_b0_c961 = true := rfl

private theorem chk_klMinTree880_t2_b0_c962 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 960 klMinTree880_t2_b0_c962 = true := rfl

private theorem chk_klMinTree880_t2_b0_c963 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1689 klMinTree880_t2_b0_c963 = true := rfl

private theorem chk_klMinTree880_t2_b0_n964 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 231 klMinTree880_t2_b0_n964 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c961 chk_klMinTree880_t2_b0_c962 chk_klMinTree880_t2_b0_c963

private theorem chk_klMinTree880_t2_b0_c965 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 474 klMinTree880_t2_b0_c965 = true := rfl

private theorem chk_klMinTree880_t2_b0_c966 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1203 klMinTree880_t2_b0_c966 = true := rfl

private theorem chk_klMinTree880_t2_b0_c967 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1932 klMinTree880_t2_b0_c967 = true := rfl

private theorem chk_klMinTree880_t2_b0_n968 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 474 klMinTree880_t2_b0_n968 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c965 chk_klMinTree880_t2_b0_c966 chk_klMinTree880_t2_b0_c967

private theorem chk_klMinTree880_t2_b0_c969 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 717 klMinTree880_t2_b0_c969 = true := rfl

private theorem chk_klMinTree880_t2_b0_c970 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1446 klMinTree880_t2_b0_c970 = true := rfl

private theorem chk_klMinTree880_t2_b0_c971 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2175 klMinTree880_t2_b0_c971 = true := rfl

private theorem chk_klMinTree880_t2_b0_n972 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 717 klMinTree880_t2_b0_n972 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c969 chk_klMinTree880_t2_b0_c970 chk_klMinTree880_t2_b0_c971

private theorem chk_klMinTree880_t2_b0_n973 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 231 klMinTree880_t2_b0_n973 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n964 chk_klMinTree880_t2_b0_n968 chk_klMinTree880_t2_b0_n972

private theorem chk_klMinTree880_t2_b0_n974 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 69 klMinTree880_t2_b0_n974 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n947 chk_klMinTree880_t2_b0_n960 chk_klMinTree880_t2_b0_n973

private theorem chk_klMinTree880_t2_p021 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 15 klMinTree880_t2_p021 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n894 chk_klMinTree880_t2_b0_n934 chk_klMinTree880_t2_b0_n974

private theorem chk_klMinTree880_t2_b0_c975 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 24 klMinTree880_t2_b0_c975 = true := rfl

private theorem chk_klMinTree880_t2_b0_c976 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 753 klMinTree880_t2_b0_c976 = true := rfl

private theorem chk_klMinTree880_t2_b0_c977 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1482 klMinTree880_t2_b0_c977 = true := rfl

private theorem chk_klMinTree880_t2_b0_n978 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 24 klMinTree880_t2_b0_n978 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c975 chk_klMinTree880_t2_b0_c976 chk_klMinTree880_t2_b0_c977

private theorem chk_klMinTree880_t2_b0_c979 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 267 klMinTree880_t2_b0_c979 = true := rfl

private theorem chk_klMinTree880_t2_b0_c980 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 996 klMinTree880_t2_b0_c980 = true := rfl

private theorem chk_klMinTree880_t2_b0_c981 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1725 klMinTree880_t2_b0_c981 = true := rfl

private theorem chk_klMinTree880_t2_b0_n982 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 267 klMinTree880_t2_b0_n982 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c979 chk_klMinTree880_t2_b0_c980 chk_klMinTree880_t2_b0_c981

private theorem chk_klMinTree880_t2_b0_c983 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 510 klMinTree880_t2_b0_c983 = true := rfl

private theorem chk_klMinTree880_t2_b0_c984 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1239 klMinTree880_t2_b0_c984 = true := rfl

private theorem chk_klMinTree880_t2_b0_c985 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1968 klMinTree880_t2_b0_c985 = true := rfl

private theorem chk_klMinTree880_t2_b0_n986 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 510 klMinTree880_t2_b0_n986 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c983 chk_klMinTree880_t2_b0_c984 chk_klMinTree880_t2_b0_c985

private theorem chk_klMinTree880_t2_b0_n987 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 24 klMinTree880_t2_b0_n987 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n978 chk_klMinTree880_t2_b0_n982 chk_klMinTree880_t2_b0_n986

private theorem chk_klMinTree880_t2_b0_c988 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 105 klMinTree880_t2_b0_c988 = true := rfl

private theorem chk_klMinTree880_t2_b0_c989 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 834 klMinTree880_t2_b0_c989 = true := rfl

private theorem chk_klMinTree880_t2_b0_c990 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1563 klMinTree880_t2_b0_c990 = true := rfl

private theorem chk_klMinTree880_t2_b0_n991 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 105 klMinTree880_t2_b0_n991 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c988 chk_klMinTree880_t2_b0_c989 chk_klMinTree880_t2_b0_c990

private theorem chk_klMinTree880_t2_b0_c992 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 348 klMinTree880_t2_b0_c992 = true := rfl

private theorem chk_klMinTree880_t2_b0_c993 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1077 klMinTree880_t2_b0_c993 = true := rfl

private theorem chk_klMinTree880_t2_b0_c994 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1806 klMinTree880_t2_b0_c994 = true := rfl

private theorem chk_klMinTree880_t2_b0_n995 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 348 klMinTree880_t2_b0_n995 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c992 chk_klMinTree880_t2_b0_c993 chk_klMinTree880_t2_b0_c994

private theorem chk_klMinTree880_t2_b0_c996 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 591 klMinTree880_t2_b0_c996 = true := rfl

private theorem chk_klMinTree880_t2_b0_c997 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2778 klMinTree880_t2_b0_c997 = true := rfl

private theorem chk_klMinTree880_t2_b0_c998 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4965 klMinTree880_t2_b0_c998 = true := rfl

private theorem chk_klMinTree880_t2_b0_n999 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 591 klMinTree880_t2_b0_n999 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c996 chk_klMinTree880_t2_b0_c997 chk_klMinTree880_t2_b0_c998

private theorem chk_klMinTree880_t2_b0_c1000 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1320 klMinTree880_t2_b0_c1000 = true := rfl

private theorem chk_klMinTree880_t2_b0_c1001 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2049 klMinTree880_t2_b0_c1001 = true := rfl

private theorem chk_klMinTree880_t2_b0_n1002 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 591 klMinTree880_t2_b0_n1002 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n999 chk_klMinTree880_t2_b0_c1000 chk_klMinTree880_t2_b0_c1001

private theorem chk_klMinTree880_t2_b0_n1003 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 105 klMinTree880_t2_b0_n1003 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n991 chk_klMinTree880_t2_b0_n995 chk_klMinTree880_t2_b0_n1002

private theorem chk_klMinTree880_t2_b0_c1004 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 186 klMinTree880_t2_b0_c1004 = true := rfl

private theorem chk_klMinTree880_t2_b0_c1005 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 915 klMinTree880_t2_b0_c1005 = true := rfl

private theorem chk_klMinTree880_t2_b0_c1006 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1644 klMinTree880_t2_b0_c1006 = true := rfl

private theorem chk_klMinTree880_t2_b0_n1007 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 186 klMinTree880_t2_b0_n1007 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c1004 chk_klMinTree880_t2_b0_c1005 chk_klMinTree880_t2_b0_c1006

private theorem chk_klMinTree880_t2_b0_c1008 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 429 klMinTree880_t2_b0_c1008 = true := rfl

private theorem chk_klMinTree880_t2_b0_c1009 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1158 klMinTree880_t2_b0_c1009 = true := rfl

private theorem chk_klMinTree880_t2_b0_c1010 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1887 klMinTree880_t2_b0_c1010 = true := rfl

private theorem chk_klMinTree880_t2_b0_n1011 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 429 klMinTree880_t2_b0_n1011 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c1008 chk_klMinTree880_t2_b0_c1009 chk_klMinTree880_t2_b0_c1010

private theorem chk_klMinTree880_t2_b0_c1012 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 672 klMinTree880_t2_b0_c1012 = true := rfl

private theorem chk_klMinTree880_t2_b0_c1013 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1401 klMinTree880_t2_b0_c1013 = true := rfl

private theorem chk_klMinTree880_t2_b0_c1014 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2130 klMinTree880_t2_b0_c1014 = true := rfl

private theorem chk_klMinTree880_t2_b0_n1015 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 672 klMinTree880_t2_b0_n1015 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c1012 chk_klMinTree880_t2_b0_c1013 chk_klMinTree880_t2_b0_c1014

private theorem chk_klMinTree880_t2_b0_n1016 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 186 klMinTree880_t2_b0_n1016 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n1007 chk_klMinTree880_t2_b0_n1011 chk_klMinTree880_t2_b0_n1015

private theorem chk_klMinTree880_t2_b0_n1017 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 24 klMinTree880_t2_b0_n1017 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n987 chk_klMinTree880_t2_b0_n1003 chk_klMinTree880_t2_b0_n1016

private theorem chk_klMinTree880_t2_b0_c1018 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 51 klMinTree880_t2_b0_c1018 = true := rfl

private theorem chk_klMinTree880_t2_b0_c1019 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 780 klMinTree880_t2_b0_c1019 = true := rfl

private theorem chk_klMinTree880_t2_b0_c1020 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1509 klMinTree880_t2_b0_c1020 = true := rfl

private theorem chk_klMinTree880_t2_b0_n1021 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 51 klMinTree880_t2_b0_n1021 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c1018 chk_klMinTree880_t2_b0_c1019 chk_klMinTree880_t2_b0_c1020

private theorem chk_klMinTree880_t2_b0_c1022 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 294 klMinTree880_t2_b0_c1022 = true := rfl

private theorem chk_klMinTree880_t2_b0_c1023 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1023 klMinTree880_t2_b0_c1023 = true := rfl

private theorem chk_klMinTree880_t2_b0_c1024 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1752 klMinTree880_t2_b0_c1024 = true := rfl

private theorem chk_klMinTree880_t2_b0_n1025 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 294 klMinTree880_t2_b0_n1025 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c1022 chk_klMinTree880_t2_b0_c1023 chk_klMinTree880_t2_b0_c1024

private theorem chk_klMinTree880_t2_b0_c1026 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 537 klMinTree880_t2_b0_c1026 = true := rfl

private theorem chk_klMinTree880_t2_b0_c1027 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1266 klMinTree880_t2_b0_c1027 = true := rfl

private theorem chk_klMinTree880_t2_b0_c1028 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1995 klMinTree880_t2_b0_c1028 = true := rfl

private theorem chk_klMinTree880_t2_b0_n1029 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 537 klMinTree880_t2_b0_n1029 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c1026 chk_klMinTree880_t2_b0_c1027 chk_klMinTree880_t2_b0_c1028

private theorem chk_klMinTree880_t2_b0_n1030 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 51 klMinTree880_t2_b0_n1030 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n1021 chk_klMinTree880_t2_b0_n1025 chk_klMinTree880_t2_b0_n1029

private theorem chk_klMinTree880_t2_b0_c1031 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 132 klMinTree880_t2_b0_c1031 = true := rfl

private theorem chk_klMinTree880_t2_b0_c1032 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 861 klMinTree880_t2_b0_c1032 = true := rfl

private theorem chk_klMinTree880_t2_b0_c1033 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1590 klMinTree880_t2_b0_c1033 = true := rfl

private theorem chk_klMinTree880_t2_b0_n1034 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 132 klMinTree880_t2_b0_n1034 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c1031 chk_klMinTree880_t2_b0_c1032 chk_klMinTree880_t2_b0_c1033

private theorem chk_klMinTree880_t2_b0_c1035 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 375 klMinTree880_t2_b0_c1035 = true := rfl

private theorem chk_klMinTree880_t2_b0_c1036 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1104 klMinTree880_t2_b0_c1036 = true := rfl

private theorem chk_klMinTree880_t2_b0_c1037 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1833 klMinTree880_t2_b0_c1037 = true := rfl

private theorem chk_klMinTree880_t2_b0_n1038 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 375 klMinTree880_t2_b0_n1038 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c1035 chk_klMinTree880_t2_b0_c1036 chk_klMinTree880_t2_b0_c1037

private theorem chk_klMinTree880_t2_b0_c1039 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 618 klMinTree880_t2_b0_c1039 = true := rfl

private theorem chk_klMinTree880_t2_b0_c1040 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1347 klMinTree880_t2_b0_c1040 = true := rfl

private theorem chk_klMinTree880_t2_b0_c1041 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2076 klMinTree880_t2_b0_c1041 = true := rfl

private theorem chk_klMinTree880_t2_b0_n1042 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 618 klMinTree880_t2_b0_n1042 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c1039 chk_klMinTree880_t2_b0_c1040 chk_klMinTree880_t2_b0_c1041

private theorem chk_klMinTree880_t2_b0_n1043 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 132 klMinTree880_t2_b0_n1043 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n1034 chk_klMinTree880_t2_b0_n1038 chk_klMinTree880_t2_b0_n1042

private theorem chk_klMinTree880_t2_b0_c1044 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 213 klMinTree880_t2_b0_c1044 = true := rfl

private theorem chk_klMinTree880_t2_b0_c1045 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 942 klMinTree880_t2_b0_c1045 = true := rfl

private theorem chk_klMinTree880_t2_b0_c1046 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1671 klMinTree880_t2_b0_c1046 = true := rfl

private theorem chk_klMinTree880_t2_b0_n1047 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 213 klMinTree880_t2_b0_n1047 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c1044 chk_klMinTree880_t2_b0_c1045 chk_klMinTree880_t2_b0_c1046

private theorem chk_klMinTree880_t2_b0_c1048 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 456 klMinTree880_t2_b0_c1048 = true := rfl

private theorem chk_klMinTree880_t2_b0_c1049 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1185 klMinTree880_t2_b0_c1049 = true := rfl

private theorem chk_klMinTree880_t2_b0_c1050 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1914 klMinTree880_t2_b0_c1050 = true := rfl

private theorem chk_klMinTree880_t2_b0_n1051 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 456 klMinTree880_t2_b0_n1051 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c1048 chk_klMinTree880_t2_b0_c1049 chk_klMinTree880_t2_b0_c1050

private theorem chk_klMinTree880_t2_b0_c1052 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 699 klMinTree880_t2_b0_c1052 = true := rfl

private theorem chk_klMinTree880_t2_b0_c1053 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1428 klMinTree880_t2_b0_c1053 = true := rfl

private theorem chk_klMinTree880_t2_b0_c1054 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2157 klMinTree880_t2_b0_c1054 = true := rfl

private theorem chk_klMinTree880_t2_b0_n1055 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 699 klMinTree880_t2_b0_n1055 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c1052 chk_klMinTree880_t2_b0_c1053 chk_klMinTree880_t2_b0_c1054

private theorem chk_klMinTree880_t2_b0_n1056 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 213 klMinTree880_t2_b0_n1056 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n1047 chk_klMinTree880_t2_b0_n1051 chk_klMinTree880_t2_b0_n1055

private theorem chk_klMinTree880_t2_b0_n1057 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 51 klMinTree880_t2_b0_n1057 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n1030 chk_klMinTree880_t2_b0_n1043 chk_klMinTree880_t2_b0_n1056

private theorem chk_klMinTree880_t2_b0_c1058 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 78 klMinTree880_t2_b0_c1058 = true := rfl

private theorem chk_klMinTree880_t2_b0_c1059 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 807 klMinTree880_t2_b0_c1059 = true := rfl

private theorem chk_klMinTree880_t2_b0_c1060 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1536 klMinTree880_t2_b0_c1060 = true := rfl

private theorem chk_klMinTree880_t2_b0_n1061 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 78 klMinTree880_t2_b0_n1061 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c1058 chk_klMinTree880_t2_b0_c1059 chk_klMinTree880_t2_b0_c1060

private theorem chk_klMinTree880_t2_b0_c1062 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 321 klMinTree880_t2_b0_c1062 = true := rfl

private theorem chk_klMinTree880_t2_b0_c1063 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1050 klMinTree880_t2_b0_c1063 = true := rfl

private theorem chk_klMinTree880_t2_b0_c1064 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1779 klMinTree880_t2_b0_c1064 = true := rfl

private theorem chk_klMinTree880_t2_b0_n1065 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 321 klMinTree880_t2_b0_n1065 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c1062 chk_klMinTree880_t2_b0_c1063 chk_klMinTree880_t2_b0_c1064

private theorem chk_klMinTree880_t2_b0_c1066 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 564 klMinTree880_t2_b0_c1066 = true := rfl

private theorem chk_klMinTree880_t2_b0_c1067 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1293 klMinTree880_t2_b0_c1067 = true := rfl

private theorem chk_klMinTree880_t2_b0_c1068 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2022 klMinTree880_t2_b0_c1068 = true := rfl

private theorem chk_klMinTree880_t2_b0_n1069 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 564 klMinTree880_t2_b0_n1069 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c1066 chk_klMinTree880_t2_b0_c1067 chk_klMinTree880_t2_b0_c1068

private theorem chk_klMinTree880_t2_b0_n1070 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 78 klMinTree880_t2_b0_n1070 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n1061 chk_klMinTree880_t2_b0_n1065 chk_klMinTree880_t2_b0_n1069

private theorem chk_klMinTree880_t2_b0_c1071 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 159 klMinTree880_t2_b0_c1071 = true := rfl

private theorem chk_klMinTree880_t2_b0_c1072 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 888 klMinTree880_t2_b0_c1072 = true := rfl

private theorem chk_klMinTree880_t2_b0_c1073 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1617 klMinTree880_t2_b0_c1073 = true := rfl

private theorem chk_klMinTree880_t2_b0_n1074 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 159 klMinTree880_t2_b0_n1074 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c1071 chk_klMinTree880_t2_b0_c1072 chk_klMinTree880_t2_b0_c1073

private theorem chk_klMinTree880_t2_b0_c1075 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 402 klMinTree880_t2_b0_c1075 = true := rfl

private theorem chk_klMinTree880_t2_b0_c1076 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1131 klMinTree880_t2_b0_c1076 = true := rfl

private theorem chk_klMinTree880_t2_b0_c1077 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1860 klMinTree880_t2_b0_c1077 = true := rfl

private theorem chk_klMinTree880_t2_b0_n1078 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 402 klMinTree880_t2_b0_n1078 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c1075 chk_klMinTree880_t2_b0_c1076 chk_klMinTree880_t2_b0_c1077

private theorem chk_klMinTree880_t2_b0_c1079 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 645 klMinTree880_t2_b0_c1079 = true := rfl

private theorem chk_klMinTree880_t2_b0_c1080 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1374 klMinTree880_t2_b0_c1080 = true := rfl

private theorem chk_klMinTree880_t2_b0_c1081 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2103 klMinTree880_t2_b0_c1081 = true := rfl

private theorem chk_klMinTree880_t2_b0_n1082 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 645 klMinTree880_t2_b0_n1082 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c1079 chk_klMinTree880_t2_b0_c1080 chk_klMinTree880_t2_b0_c1081

private theorem chk_klMinTree880_t2_b0_n1083 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 159 klMinTree880_t2_b0_n1083 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n1074 chk_klMinTree880_t2_b0_n1078 chk_klMinTree880_t2_b0_n1082

private theorem chk_klMinTree880_t2_b0_c1084 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 240 klMinTree880_t2_b0_c1084 = true := rfl

private theorem chk_klMinTree880_t2_b0_c1085 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 969 klMinTree880_t2_b0_c1085 = true := rfl

private theorem chk_klMinTree880_t2_b0_c1086 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1698 klMinTree880_t2_b0_c1086 = true := rfl

private theorem chk_klMinTree880_t2_b0_n1087 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 240 klMinTree880_t2_b0_n1087 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c1084 chk_klMinTree880_t2_b0_c1085 chk_klMinTree880_t2_b0_c1086

private theorem chk_klMinTree880_t2_b0_c1088 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 483 klMinTree880_t2_b0_c1088 = true := rfl

private theorem chk_klMinTree880_t2_b0_c1089 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1212 klMinTree880_t2_b0_c1089 = true := rfl

private theorem chk_klMinTree880_t2_b0_c1090 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1941 klMinTree880_t2_b0_c1090 = true := rfl

private theorem chk_klMinTree880_t2_b0_n1091 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 483 klMinTree880_t2_b0_n1091 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c1088 chk_klMinTree880_t2_b0_c1089 chk_klMinTree880_t2_b0_c1090

private theorem chk_klMinTree880_t2_b0_c1092 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 726 klMinTree880_t2_b0_c1092 = true := rfl

private theorem chk_klMinTree880_t2_b0_c1093 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1455 klMinTree880_t2_b0_c1093 = true := rfl

private theorem chk_klMinTree880_t2_b0_c1094 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2184 klMinTree880_t2_b0_c1094 = true := rfl

private theorem chk_klMinTree880_t2_b0_n1095 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 726 klMinTree880_t2_b0_n1095 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c1092 chk_klMinTree880_t2_b0_c1093 chk_klMinTree880_t2_b0_c1094

private theorem chk_klMinTree880_t2_b0_n1096 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 240 klMinTree880_t2_b0_n1096 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n1087 chk_klMinTree880_t2_b0_n1091 chk_klMinTree880_t2_b0_n1095

private theorem chk_klMinTree880_t2_b0_n1097 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 78 klMinTree880_t2_b0_n1097 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n1070 chk_klMinTree880_t2_b0_n1083 chk_klMinTree880_t2_b0_n1096

private theorem chk_klMinTree880_t2_p022 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 24 klMinTree880_t2_p022 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n1017 chk_klMinTree880_t2_b0_n1057 chk_klMinTree880_t2_b0_n1097

/-- Verified `klMinCheckSub2` certificate shard `TwoD` (`55,940` leaves). -/
theorem klMinTree880_checkTwoD :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 15 klMinTree880_t2_p021 = true ∧
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 24 klMinTree880_t2_p022 = true :=
  ⟨chk_klMinTree880_t2_p021, chk_klMinTree880_t2_p022⟩

end
