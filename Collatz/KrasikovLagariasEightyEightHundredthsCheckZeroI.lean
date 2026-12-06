module

public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeZero
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeTwo

/-!
# Krasikov–Lagarias `γ = 22/25 = 0.880` Check Shard `ZeroI`

Kernel-verified `klMinCheckSub0` leaf-inequality shard covering `2` depth-3 subtrees
(`p121`, `p122`; `52,094` leaves) of `klMinTree880_t0`.
-/

@[expose] public section

private theorem chk_klMinTree880_t0_b1_c855 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 16 klMinTree880_t0_b1_c855 = true := rfl

private theorem chk_klMinTree880_t0_b1_c856 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 745 klMinTree880_t0_b1_c856 = true := rfl

private theorem chk_klMinTree880_t0_b1_c857 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1474 klMinTree880_t0_b1_c857 = true := rfl

private theorem chk_klMinTree880_t0_b1_n858 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 16 klMinTree880_t0_b1_n858 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c855 chk_klMinTree880_t0_b1_c856 chk_klMinTree880_t0_b1_c857

private theorem chk_klMinTree880_t0_b1_c859 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 259 klMinTree880_t0_b1_c859 = true := rfl

private theorem chk_klMinTree880_t0_b1_c860 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 988 klMinTree880_t0_b1_c860 = true := rfl

private theorem chk_klMinTree880_t0_b1_c861 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1717 klMinTree880_t0_b1_c861 = true := rfl

private theorem chk_klMinTree880_t0_b1_n862 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 259 klMinTree880_t0_b1_n862 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c859 chk_klMinTree880_t0_b1_c860 chk_klMinTree880_t0_b1_c861

private theorem chk_klMinTree880_t0_b1_c863 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 502 klMinTree880_t0_b1_c863 = true := rfl

private theorem chk_klMinTree880_t0_b1_c864 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1231 klMinTree880_t0_b1_c864 = true := rfl

private theorem chk_klMinTree880_t0_b1_c865 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1960 klMinTree880_t0_b1_c865 = true := rfl

private theorem chk_klMinTree880_t0_b1_n866 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 502 klMinTree880_t0_b1_n866 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c863 chk_klMinTree880_t0_b1_c864 chk_klMinTree880_t0_b1_c865

private theorem chk_klMinTree880_t0_b1_n867 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 16 klMinTree880_t0_b1_n867 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n858 chk_klMinTree880_t0_b1_n862 chk_klMinTree880_t0_b1_n866

private theorem chk_klMinTree880_t0_b1_c868 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 97 klMinTree880_t0_b1_c868 = true := rfl

private theorem chk_klMinTree880_t0_b1_c869 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 826 klMinTree880_t0_b1_c869 = true := rfl

private theorem chk_klMinTree880_t0_b1_c870 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1555 klMinTree880_t0_b1_c870 = true := rfl

private theorem chk_klMinTree880_t0_b1_n871 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 97 klMinTree880_t0_b1_n871 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c868 chk_klMinTree880_t0_b1_c869 chk_klMinTree880_t0_b1_c870

private theorem chk_klMinTree880_t0_b1_c872 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 340 klMinTree880_t0_b1_c872 = true := rfl

private theorem chk_klMinTree880_t0_b1_c873 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1069 klMinTree880_t0_b1_c873 = true := rfl

private theorem chk_klMinTree880_t0_b1_c874 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1798 klMinTree880_t0_b1_c874 = true := rfl

private theorem chk_klMinTree880_t0_b1_n875 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 340 klMinTree880_t0_b1_n875 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c872 chk_klMinTree880_t0_b1_c873 chk_klMinTree880_t0_b1_c874

private theorem chk_klMinTree880_t0_b1_c876 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 583 klMinTree880_t0_b1_c876 = true := rfl

private theorem chk_klMinTree880_t0_b1_c877 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1312 klMinTree880_t0_b1_c877 = true := rfl

private theorem chk_klMinTree880_t0_b1_c878 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2041 klMinTree880_t0_b1_c878 = true := rfl

private theorem chk_klMinTree880_t0_b1_n879 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 583 klMinTree880_t0_b1_n879 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c876 chk_klMinTree880_t0_b1_c877 chk_klMinTree880_t0_b1_c878

private theorem chk_klMinTree880_t0_b1_n880 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 97 klMinTree880_t0_b1_n880 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n871 chk_klMinTree880_t0_b1_n875 chk_klMinTree880_t0_b1_n879

private theorem chk_klMinTree880_t0_b1_c881 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 178 klMinTree880_t0_b1_c881 = true := rfl

private theorem chk_klMinTree880_t0_b1_c882 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 907 klMinTree880_t0_b1_c882 = true := rfl

private theorem chk_klMinTree880_t0_b1_c883 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1636 klMinTree880_t0_b1_c883 = true := rfl

private theorem chk_klMinTree880_t0_b1_n884 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 178 klMinTree880_t0_b1_n884 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c881 chk_klMinTree880_t0_b1_c882 chk_klMinTree880_t0_b1_c883

private theorem chk_klMinTree880_t0_b1_c885 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 421 klMinTree880_t0_b1_c885 = true := rfl

private theorem chk_klMinTree880_t0_b1_c886 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1150 klMinTree880_t0_b1_c886 = true := rfl

private theorem chk_klMinTree880_t0_b1_c887 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1879 klMinTree880_t0_b1_c887 = true := rfl

private theorem chk_klMinTree880_t0_b1_n888 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 421 klMinTree880_t0_b1_n888 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c885 chk_klMinTree880_t0_b1_c886 chk_klMinTree880_t0_b1_c887

private theorem chk_klMinTree880_t0_b1_c889 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 664 klMinTree880_t0_b1_c889 = true := rfl

private theorem chk_klMinTree880_t0_b1_c890 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1393 klMinTree880_t0_b1_c890 = true := rfl

private theorem chk_klMinTree880_t0_b1_c891 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2122 klMinTree880_t0_b1_c891 = true := rfl

private theorem chk_klMinTree880_t0_b1_n892 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 664 klMinTree880_t0_b1_n892 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c889 chk_klMinTree880_t0_b1_c890 chk_klMinTree880_t0_b1_c891

private theorem chk_klMinTree880_t0_b1_n893 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 178 klMinTree880_t0_b1_n893 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n884 chk_klMinTree880_t0_b1_n888 chk_klMinTree880_t0_b1_n892

private theorem chk_klMinTree880_t0_b1_n894 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 16 klMinTree880_t0_b1_n894 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n867 chk_klMinTree880_t0_b1_n880 chk_klMinTree880_t0_b1_n893

private theorem chk_klMinTree880_t0_b1_c895 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 43 klMinTree880_t0_b1_c895 = true := rfl

private theorem chk_klMinTree880_t0_b1_c896 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 772 klMinTree880_t0_b1_c896 = true := rfl

private theorem chk_klMinTree880_t0_b1_c897 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1501 klMinTree880_t0_b1_c897 = true := rfl

private theorem chk_klMinTree880_t0_b1_n898 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 43 klMinTree880_t0_b1_n898 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c895 chk_klMinTree880_t0_b1_c896 chk_klMinTree880_t0_b1_c897

private theorem chk_klMinTree880_t0_b1_c899 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 286 klMinTree880_t0_b1_c899 = true := rfl

private theorem chk_klMinTree880_t0_b1_c900 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1015 klMinTree880_t0_b1_c900 = true := rfl

private theorem chk_klMinTree880_t0_b1_c901 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1744 klMinTree880_t0_b1_c901 = true := rfl

private theorem chk_klMinTree880_t0_b1_n902 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 286 klMinTree880_t0_b1_n902 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c899 chk_klMinTree880_t0_b1_c900 chk_klMinTree880_t0_b1_c901

private theorem chk_klMinTree880_t0_b1_c903 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 529 klMinTree880_t0_b1_c903 = true := rfl

private theorem chk_klMinTree880_t0_b1_c904 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1258 klMinTree880_t0_b1_c904 = true := rfl

private theorem chk_klMinTree880_t0_b1_c905 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1987 klMinTree880_t0_b1_c905 = true := rfl

private theorem chk_klMinTree880_t0_b1_n906 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 529 klMinTree880_t0_b1_n906 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c903 chk_klMinTree880_t0_b1_c904 chk_klMinTree880_t0_b1_c905

private theorem chk_klMinTree880_t0_b1_n907 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 43 klMinTree880_t0_b1_n907 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n898 chk_klMinTree880_t0_b1_n902 chk_klMinTree880_t0_b1_n906

private theorem chk_klMinTree880_t0_b1_c908 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 124 klMinTree880_t0_b1_c908 = true := rfl

private theorem chk_klMinTree880_t0_b1_c909 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 853 klMinTree880_t0_b1_c909 = true := rfl

private theorem chk_klMinTree880_t0_b1_c910 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1582 klMinTree880_t0_b1_c910 = true := rfl

private theorem chk_klMinTree880_t0_b1_n911 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 124 klMinTree880_t0_b1_n911 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c908 chk_klMinTree880_t0_b1_c909 chk_klMinTree880_t0_b1_c910

private theorem chk_klMinTree880_t0_b1_c912 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 367 klMinTree880_t0_b1_c912 = true := rfl

private theorem chk_klMinTree880_t0_b1_c913 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1096 klMinTree880_t0_b1_c913 = true := rfl

private theorem chk_klMinTree880_t0_b1_c914 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1825 klMinTree880_t0_b1_c914 = true := rfl

private theorem chk_klMinTree880_t0_b1_n915 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 367 klMinTree880_t0_b1_n915 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c912 chk_klMinTree880_t0_b1_c913 chk_klMinTree880_t0_b1_c914

private theorem chk_klMinTree880_t0_b1_c916 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 610 klMinTree880_t0_b1_c916 = true := rfl

private theorem chk_klMinTree880_t0_b1_c917 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1339 klMinTree880_t0_b1_c917 = true := rfl

private theorem chk_klMinTree880_t0_b1_c918 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2068 klMinTree880_t0_b1_c918 = true := rfl

private theorem chk_klMinTree880_t0_b1_n919 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 610 klMinTree880_t0_b1_n919 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c916 chk_klMinTree880_t0_b1_c917 chk_klMinTree880_t0_b1_c918

private theorem chk_klMinTree880_t0_b1_n920 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 124 klMinTree880_t0_b1_n920 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n911 chk_klMinTree880_t0_b1_n915 chk_klMinTree880_t0_b1_n919

private theorem chk_klMinTree880_t0_b1_c921 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 205 klMinTree880_t0_b1_c921 = true := rfl

private theorem chk_klMinTree880_t0_b1_c922 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 934 klMinTree880_t0_b1_c922 = true := rfl

private theorem chk_klMinTree880_t0_b1_c923 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1663 klMinTree880_t0_b1_c923 = true := rfl

private theorem chk_klMinTree880_t0_b1_n924 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 205 klMinTree880_t0_b1_n924 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c921 chk_klMinTree880_t0_b1_c922 chk_klMinTree880_t0_b1_c923

private theorem chk_klMinTree880_t0_b1_c925 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 448 klMinTree880_t0_b1_c925 = true := rfl

private theorem chk_klMinTree880_t0_b1_c926 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1177 klMinTree880_t0_b1_c926 = true := rfl

private theorem chk_klMinTree880_t0_b1_c927 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1906 klMinTree880_t0_b1_c927 = true := rfl

private theorem chk_klMinTree880_t0_b1_n928 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 448 klMinTree880_t0_b1_n928 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c925 chk_klMinTree880_t0_b1_c926 chk_klMinTree880_t0_b1_c927

private theorem chk_klMinTree880_t0_b1_c929 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 691 klMinTree880_t0_b1_c929 = true := rfl

private theorem chk_klMinTree880_t0_b1_c930 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1420 klMinTree880_t0_b1_c930 = true := rfl

private theorem chk_klMinTree880_t0_b1_c931 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2149 klMinTree880_t0_b1_c931 = true := rfl

private theorem chk_klMinTree880_t0_b1_n932 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 691 klMinTree880_t0_b1_n932 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c929 chk_klMinTree880_t0_b1_c930 chk_klMinTree880_t0_b1_c931

private theorem chk_klMinTree880_t0_b1_n933 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 205 klMinTree880_t0_b1_n933 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n924 chk_klMinTree880_t0_b1_n928 chk_klMinTree880_t0_b1_n932

private theorem chk_klMinTree880_t0_b1_n934 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 43 klMinTree880_t0_b1_n934 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n907 chk_klMinTree880_t0_b1_n920 chk_klMinTree880_t0_b1_n933

private theorem chk_klMinTree880_t0_b1_c935 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 70 klMinTree880_t0_b1_c935 = true := rfl

private theorem chk_klMinTree880_t0_b1_c936 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 799 klMinTree880_t0_b1_c936 = true := rfl

private theorem chk_klMinTree880_t0_b1_c937 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1528 klMinTree880_t0_b1_c937 = true := rfl

private theorem chk_klMinTree880_t0_b1_n938 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 70 klMinTree880_t0_b1_n938 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c935 chk_klMinTree880_t0_b1_c936 chk_klMinTree880_t0_b1_c937

private theorem chk_klMinTree880_t0_b1_c939 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 313 klMinTree880_t0_b1_c939 = true := rfl

private theorem chk_klMinTree880_t0_b1_c940 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1042 klMinTree880_t0_b1_c940 = true := rfl

private theorem chk_klMinTree880_t0_b1_c941 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1771 klMinTree880_t0_b1_c941 = true := rfl

private theorem chk_klMinTree880_t0_b1_n942 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 313 klMinTree880_t0_b1_n942 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c939 chk_klMinTree880_t0_b1_c940 chk_klMinTree880_t0_b1_c941

private theorem chk_klMinTree880_t0_b1_c943 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 556 klMinTree880_t0_b1_c943 = true := rfl

private theorem chk_klMinTree880_t0_b1_c944 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1285 klMinTree880_t0_b1_c944 = true := rfl

private theorem chk_klMinTree880_t0_b1_c945 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2014 klMinTree880_t0_b1_c945 = true := rfl

private theorem chk_klMinTree880_t0_b1_n946 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 556 klMinTree880_t0_b1_n946 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c943 chk_klMinTree880_t0_b1_c944 chk_klMinTree880_t0_b1_c945

private theorem chk_klMinTree880_t0_b1_n947 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 70 klMinTree880_t0_b1_n947 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n938 chk_klMinTree880_t0_b1_n942 chk_klMinTree880_t0_b1_n946

private theorem chk_klMinTree880_t0_b1_c948 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 151 klMinTree880_t0_b1_c948 = true := rfl

private theorem chk_klMinTree880_t0_b1_c949 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 880 klMinTree880_t0_b1_c949 = true := rfl

private theorem chk_klMinTree880_t0_b1_c950 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1609 klMinTree880_t0_b1_c950 = true := rfl

private theorem chk_klMinTree880_t0_b1_n951 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 151 klMinTree880_t0_b1_n951 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c948 chk_klMinTree880_t0_b1_c949 chk_klMinTree880_t0_b1_c950

private theorem chk_klMinTree880_t0_b1_c952 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 394 klMinTree880_t0_b1_c952 = true := rfl

private theorem chk_klMinTree880_t0_b1_c953 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1123 klMinTree880_t0_b1_c953 = true := rfl

private theorem chk_klMinTree880_t0_b1_c954 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1852 klMinTree880_t0_b1_c954 = true := rfl

private theorem chk_klMinTree880_t0_b1_n955 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 394 klMinTree880_t0_b1_n955 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c952 chk_klMinTree880_t0_b1_c953 chk_klMinTree880_t0_b1_c954

private theorem chk_klMinTree880_t0_b1_c956 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 637 klMinTree880_t0_b1_c956 = true := rfl

private theorem chk_klMinTree880_t0_b1_c957 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1366 klMinTree880_t0_b1_c957 = true := rfl

private theorem chk_klMinTree880_t0_b1_c958 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2095 klMinTree880_t0_b1_c958 = true := rfl

private theorem chk_klMinTree880_t0_b1_n959 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 637 klMinTree880_t0_b1_n959 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c956 chk_klMinTree880_t0_b1_c957 chk_klMinTree880_t0_b1_c958

private theorem chk_klMinTree880_t0_b1_n960 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 151 klMinTree880_t0_b1_n960 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n951 chk_klMinTree880_t0_b1_n955 chk_klMinTree880_t0_b1_n959

private theorem chk_klMinTree880_t0_b1_c961 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 232 klMinTree880_t0_b1_c961 = true := rfl

private theorem chk_klMinTree880_t0_b1_c962 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 961 klMinTree880_t0_b1_c962 = true := rfl

private theorem chk_klMinTree880_t0_b1_c963 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1690 klMinTree880_t0_b1_c963 = true := rfl

private theorem chk_klMinTree880_t0_b1_n964 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 232 klMinTree880_t0_b1_n964 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c961 chk_klMinTree880_t0_b1_c962 chk_klMinTree880_t0_b1_c963

private theorem chk_klMinTree880_t0_b1_c965 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 475 klMinTree880_t0_b1_c965 = true := rfl

private theorem chk_klMinTree880_t0_b1_c966 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1204 klMinTree880_t0_b1_c966 = true := rfl

private theorem chk_klMinTree880_t0_b1_c967 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1933 klMinTree880_t0_b1_c967 = true := rfl

private theorem chk_klMinTree880_t0_b1_n968 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 475 klMinTree880_t0_b1_n968 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c965 chk_klMinTree880_t0_b1_c966 chk_klMinTree880_t0_b1_c967

private theorem chk_klMinTree880_t0_b1_c969 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 718 klMinTree880_t0_b1_c969 = true := rfl

private theorem chk_klMinTree880_t0_b1_c970 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1447 klMinTree880_t0_b1_c970 = true := rfl

private theorem chk_klMinTree880_t0_b1_c971 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2176 klMinTree880_t0_b1_c971 = true := rfl

private theorem chk_klMinTree880_t0_b1_n972 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 718 klMinTree880_t0_b1_n972 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c969 chk_klMinTree880_t0_b1_c970 chk_klMinTree880_t0_b1_c971

private theorem chk_klMinTree880_t0_b1_n973 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 232 klMinTree880_t0_b1_n973 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n964 chk_klMinTree880_t0_b1_n968 chk_klMinTree880_t0_b1_n972

private theorem chk_klMinTree880_t0_b1_n974 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 70 klMinTree880_t0_b1_n974 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n947 chk_klMinTree880_t0_b1_n960 chk_klMinTree880_t0_b1_n973

private theorem chk_klMinTree880_t0_p121 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 16 klMinTree880_t0_p121 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n894 chk_klMinTree880_t0_b1_n934 chk_klMinTree880_t0_b1_n974

private theorem chk_klMinTree880_t0_b1_c975 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 25 klMinTree880_t0_b1_c975 = true := rfl

private theorem chk_klMinTree880_t0_b1_c976 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 754 klMinTree880_t0_b1_c976 = true := rfl

private theorem chk_klMinTree880_t0_b1_c977 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1483 klMinTree880_t0_b1_c977 = true := rfl

private theorem chk_klMinTree880_t0_b1_n978 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 25 klMinTree880_t0_b1_n978 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c975 chk_klMinTree880_t0_b1_c976 chk_klMinTree880_t0_b1_c977

private theorem chk_klMinTree880_t0_b1_c979 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 268 klMinTree880_t0_b1_c979 = true := rfl

private theorem chk_klMinTree880_t0_b1_c980 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 997 klMinTree880_t0_b1_c980 = true := rfl

private theorem chk_klMinTree880_t0_b1_c981 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1726 klMinTree880_t0_b1_c981 = true := rfl

private theorem chk_klMinTree880_t0_b1_n982 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 268 klMinTree880_t0_b1_n982 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c979 chk_klMinTree880_t0_b1_c980 chk_klMinTree880_t0_b1_c981

private theorem chk_klMinTree880_t0_b1_c983 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 511 klMinTree880_t0_b1_c983 = true := rfl

private theorem chk_klMinTree880_t0_b1_c984 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1240 klMinTree880_t0_b1_c984 = true := rfl

private theorem chk_klMinTree880_t0_b1_c985 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1969 klMinTree880_t0_b1_c985 = true := rfl

private theorem chk_klMinTree880_t0_b1_n986 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 511 klMinTree880_t0_b1_n986 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c983 chk_klMinTree880_t0_b1_c984 chk_klMinTree880_t0_b1_c985

private theorem chk_klMinTree880_t0_b1_n987 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 25 klMinTree880_t0_b1_n987 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n978 chk_klMinTree880_t0_b1_n982 chk_klMinTree880_t0_b1_n986

private theorem chk_klMinTree880_t0_b1_c988 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 106 klMinTree880_t0_b1_c988 = true := rfl

private theorem chk_klMinTree880_t0_b1_c989 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 835 klMinTree880_t0_b1_c989 = true := rfl

private theorem chk_klMinTree880_t0_b1_c990 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1564 klMinTree880_t0_b1_c990 = true := rfl

private theorem chk_klMinTree880_t0_b1_n991 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 106 klMinTree880_t0_b1_n991 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c988 chk_klMinTree880_t0_b1_c989 chk_klMinTree880_t0_b1_c990

private theorem chk_klMinTree880_t0_b1_c992 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 349 klMinTree880_t0_b1_c992 = true := rfl

private theorem chk_klMinTree880_t0_b1_c993 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1078 klMinTree880_t0_b1_c993 = true := rfl

private theorem chk_klMinTree880_t0_b1_c994 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1807 klMinTree880_t0_b1_c994 = true := rfl

private theorem chk_klMinTree880_t0_b1_n995 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 349 klMinTree880_t0_b1_n995 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c992 chk_klMinTree880_t0_b1_c993 chk_klMinTree880_t0_b1_c994

private theorem chk_klMinTree880_t0_b1_c996 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 592 klMinTree880_t0_b1_c996 = true := rfl

private theorem chk_klMinTree880_t0_b1_c997 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1321 klMinTree880_t0_b1_c997 = true := rfl

private theorem chk_klMinTree880_t0_b1_c998 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2050 klMinTree880_t0_b1_c998 = true := rfl

private theorem chk_klMinTree880_t0_b1_n999 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 592 klMinTree880_t0_b1_n999 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c996 chk_klMinTree880_t0_b1_c997 chk_klMinTree880_t0_b1_c998

private theorem chk_klMinTree880_t0_b1_n1000 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 106 klMinTree880_t0_b1_n1000 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n991 chk_klMinTree880_t0_b1_n995 chk_klMinTree880_t0_b1_n999

private theorem chk_klMinTree880_t0_b1_c1001 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 187 klMinTree880_t0_b1_c1001 = true := rfl

private theorem chk_klMinTree880_t0_b1_c1002 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 916 klMinTree880_t0_b1_c1002 = true := rfl

private theorem chk_klMinTree880_t0_b1_c1003 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1645 klMinTree880_t0_b1_c1003 = true := rfl

private theorem chk_klMinTree880_t0_b1_n1004 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 187 klMinTree880_t0_b1_n1004 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c1001 chk_klMinTree880_t0_b1_c1002 chk_klMinTree880_t0_b1_c1003

private theorem chk_klMinTree880_t0_b1_c1005 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 430 klMinTree880_t0_b1_c1005 = true := rfl

private theorem chk_klMinTree880_t0_b1_c1006 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1159 klMinTree880_t0_b1_c1006 = true := rfl

private theorem chk_klMinTree880_t0_b1_c1007 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1888 klMinTree880_t0_b1_c1007 = true := rfl

private theorem chk_klMinTree880_t0_b1_n1008 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 430 klMinTree880_t0_b1_n1008 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c1005 chk_klMinTree880_t0_b1_c1006 chk_klMinTree880_t0_b1_c1007

private theorem chk_klMinTree880_t0_b1_c1009 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 673 klMinTree880_t0_b1_c1009 = true := rfl

private theorem chk_klMinTree880_t0_b1_c1010 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1402 klMinTree880_t0_b1_c1010 = true := rfl

private theorem chk_klMinTree880_t0_b1_c1011 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2131 klMinTree880_t0_b1_c1011 = true := rfl

private theorem chk_klMinTree880_t0_b1_n1012 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 673 klMinTree880_t0_b1_n1012 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c1009 chk_klMinTree880_t0_b1_c1010 chk_klMinTree880_t0_b1_c1011

private theorem chk_klMinTree880_t0_b1_n1013 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 187 klMinTree880_t0_b1_n1013 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n1004 chk_klMinTree880_t0_b1_n1008 chk_klMinTree880_t0_b1_n1012

private theorem chk_klMinTree880_t0_b1_n1014 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 25 klMinTree880_t0_b1_n1014 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n987 chk_klMinTree880_t0_b1_n1000 chk_klMinTree880_t0_b1_n1013

private theorem chk_klMinTree880_t0_b1_c1015 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 52 klMinTree880_t0_b1_c1015 = true := rfl

private theorem chk_klMinTree880_t0_b1_c1016 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 781 klMinTree880_t0_b1_c1016 = true := rfl

private theorem chk_klMinTree880_t0_b1_c1017 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1510 klMinTree880_t0_b1_c1017 = true := rfl

private theorem chk_klMinTree880_t0_b1_n1018 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 52 klMinTree880_t0_b1_n1018 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c1015 chk_klMinTree880_t0_b1_c1016 chk_klMinTree880_t0_b1_c1017

private theorem chk_klMinTree880_t0_b1_c1019 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 295 klMinTree880_t0_b1_c1019 = true := rfl

private theorem chk_klMinTree880_t0_b1_c1020 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1024 klMinTree880_t0_b1_c1020 = true := rfl

private theorem chk_klMinTree880_t0_b1_c1021 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1753 klMinTree880_t0_b1_c1021 = true := rfl

private theorem chk_klMinTree880_t0_b1_n1022 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 295 klMinTree880_t0_b1_n1022 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c1019 chk_klMinTree880_t0_b1_c1020 chk_klMinTree880_t0_b1_c1021

private theorem chk_klMinTree880_t0_b1_c1023 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 538 klMinTree880_t0_b1_c1023 = true := rfl

private theorem chk_klMinTree880_t0_b1_c1024 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1267 klMinTree880_t0_b1_c1024 = true := rfl

private theorem chk_klMinTree880_t0_b1_c1025 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1996 klMinTree880_t0_b1_c1025 = true := rfl

private theorem chk_klMinTree880_t0_b1_n1026 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 538 klMinTree880_t0_b1_n1026 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c1023 chk_klMinTree880_t0_b1_c1024 chk_klMinTree880_t0_b1_c1025

private theorem chk_klMinTree880_t0_b1_n1027 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 52 klMinTree880_t0_b1_n1027 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n1018 chk_klMinTree880_t0_b1_n1022 chk_klMinTree880_t0_b1_n1026

private theorem chk_klMinTree880_t0_b1_c1028 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 133 klMinTree880_t0_b1_c1028 = true := rfl

private theorem chk_klMinTree880_t0_b1_c1029 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 862 klMinTree880_t0_b1_c1029 = true := rfl

private theorem chk_klMinTree880_t0_b1_c1030 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1591 klMinTree880_t0_b1_c1030 = true := rfl

private theorem chk_klMinTree880_t0_b1_n1031 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 133 klMinTree880_t0_b1_n1031 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c1028 chk_klMinTree880_t0_b1_c1029 chk_klMinTree880_t0_b1_c1030

private theorem chk_klMinTree880_t0_b1_c1032 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 376 klMinTree880_t0_b1_c1032 = true := rfl

private theorem chk_klMinTree880_t0_b1_c1033 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1105 klMinTree880_t0_b1_c1033 = true := rfl

private theorem chk_klMinTree880_t0_b1_c1034 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1834 klMinTree880_t0_b1_c1034 = true := rfl

private theorem chk_klMinTree880_t0_b1_n1035 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 376 klMinTree880_t0_b1_n1035 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c1032 chk_klMinTree880_t0_b1_c1033 chk_klMinTree880_t0_b1_c1034

private theorem chk_klMinTree880_t0_b1_c1036 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 619 klMinTree880_t0_b1_c1036 = true := rfl

private theorem chk_klMinTree880_t0_b1_c1037 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1348 klMinTree880_t0_b1_c1037 = true := rfl

private theorem chk_klMinTree880_t0_b1_c1038 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2077 klMinTree880_t0_b1_c1038 = true := rfl

private theorem chk_klMinTree880_t0_b1_n1039 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 619 klMinTree880_t0_b1_n1039 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c1036 chk_klMinTree880_t0_b1_c1037 chk_klMinTree880_t0_b1_c1038

private theorem chk_klMinTree880_t0_b1_n1040 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 133 klMinTree880_t0_b1_n1040 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n1031 chk_klMinTree880_t0_b1_n1035 chk_klMinTree880_t0_b1_n1039

private theorem chk_klMinTree880_t0_b1_c1041 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 214 klMinTree880_t0_b1_c1041 = true := rfl

private theorem chk_klMinTree880_t0_b1_c1042 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 943 klMinTree880_t0_b1_c1042 = true := rfl

private theorem chk_klMinTree880_t0_b1_c1043 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1672 klMinTree880_t0_b1_c1043 = true := rfl

private theorem chk_klMinTree880_t0_b1_n1044 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 214 klMinTree880_t0_b1_n1044 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c1041 chk_klMinTree880_t0_b1_c1042 chk_klMinTree880_t0_b1_c1043

private theorem chk_klMinTree880_t0_b1_c1045 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 457 klMinTree880_t0_b1_c1045 = true := rfl

private theorem chk_klMinTree880_t0_b1_c1046 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1186 klMinTree880_t0_b1_c1046 = true := rfl

private theorem chk_klMinTree880_t0_b1_c1047 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1915 klMinTree880_t0_b1_c1047 = true := rfl

private theorem chk_klMinTree880_t0_b1_n1048 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 457 klMinTree880_t0_b1_n1048 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c1045 chk_klMinTree880_t0_b1_c1046 chk_klMinTree880_t0_b1_c1047

private theorem chk_klMinTree880_t0_b1_c1049 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 700 klMinTree880_t0_b1_c1049 = true := rfl

private theorem chk_klMinTree880_t0_b1_c1050 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1429 klMinTree880_t0_b1_c1050 = true := rfl

private theorem chk_klMinTree880_t0_b1_c1051 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2158 klMinTree880_t0_b1_c1051 = true := rfl

private theorem chk_klMinTree880_t0_b1_n1052 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 700 klMinTree880_t0_b1_n1052 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c1049 chk_klMinTree880_t0_b1_c1050 chk_klMinTree880_t0_b1_c1051

private theorem chk_klMinTree880_t0_b1_n1053 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 214 klMinTree880_t0_b1_n1053 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n1044 chk_klMinTree880_t0_b1_n1048 chk_klMinTree880_t0_b1_n1052

private theorem chk_klMinTree880_t0_b1_n1054 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 52 klMinTree880_t0_b1_n1054 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n1027 chk_klMinTree880_t0_b1_n1040 chk_klMinTree880_t0_b1_n1053

private theorem chk_klMinTree880_t0_b1_c1055 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 79 klMinTree880_t0_b1_c1055 = true := rfl

private theorem chk_klMinTree880_t0_b1_c1056 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 808 klMinTree880_t0_b1_c1056 = true := rfl

private theorem chk_klMinTree880_t0_b1_c1057 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1537 klMinTree880_t0_b1_c1057 = true := rfl

private theorem chk_klMinTree880_t0_b1_n1058 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 79 klMinTree880_t0_b1_n1058 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c1055 chk_klMinTree880_t0_b1_c1056 chk_klMinTree880_t0_b1_c1057

private theorem chk_klMinTree880_t0_b1_c1059 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 322 klMinTree880_t0_b1_c1059 = true := rfl

private theorem chk_klMinTree880_t0_b1_c1060 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1051 klMinTree880_t0_b1_c1060 = true := rfl

private theorem chk_klMinTree880_t0_b1_c1061 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1780 klMinTree880_t0_b1_c1061 = true := rfl

private theorem chk_klMinTree880_t0_b1_n1062 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 322 klMinTree880_t0_b1_n1062 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c1059 chk_klMinTree880_t0_b1_c1060 chk_klMinTree880_t0_b1_c1061

private theorem chk_klMinTree880_t0_b1_c1063 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 565 klMinTree880_t0_b1_c1063 = true := rfl

private theorem chk_klMinTree880_t0_b1_c1064 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1294 klMinTree880_t0_b1_c1064 = true := rfl

private theorem chk_klMinTree880_t0_b1_c1065 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2023 klMinTree880_t0_b1_c1065 = true := rfl

private theorem chk_klMinTree880_t0_b1_n1066 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 565 klMinTree880_t0_b1_n1066 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c1063 chk_klMinTree880_t0_b1_c1064 chk_klMinTree880_t0_b1_c1065

private theorem chk_klMinTree880_t0_b1_n1067 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 79 klMinTree880_t0_b1_n1067 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n1058 chk_klMinTree880_t0_b1_n1062 chk_klMinTree880_t0_b1_n1066

private theorem chk_klMinTree880_t0_b1_c1068 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 160 klMinTree880_t0_b1_c1068 = true := rfl

private theorem chk_klMinTree880_t0_b1_c1069 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 889 klMinTree880_t0_b1_c1069 = true := rfl

private theorem chk_klMinTree880_t0_b1_c1070 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1618 klMinTree880_t0_b1_c1070 = true := rfl

private theorem chk_klMinTree880_t0_b1_n1071 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 160 klMinTree880_t0_b1_n1071 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c1068 chk_klMinTree880_t0_b1_c1069 chk_klMinTree880_t0_b1_c1070

private theorem chk_klMinTree880_t0_b1_c1072 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 403 klMinTree880_t0_b1_c1072 = true := rfl

private theorem chk_klMinTree880_t0_b1_c1073 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1132 klMinTree880_t0_b1_c1073 = true := rfl

private theorem chk_klMinTree880_t0_b1_c1074 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1861 klMinTree880_t0_b1_c1074 = true := rfl

private theorem chk_klMinTree880_t0_b1_n1075 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 403 klMinTree880_t0_b1_n1075 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c1072 chk_klMinTree880_t0_b1_c1073 chk_klMinTree880_t0_b1_c1074

private theorem chk_klMinTree880_t0_b1_c1076 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 646 klMinTree880_t0_b1_c1076 = true := rfl

private theorem chk_klMinTree880_t0_b1_c1077 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1375 klMinTree880_t0_b1_c1077 = true := rfl

private theorem chk_klMinTree880_t0_b1_c1078 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2104 klMinTree880_t0_b1_c1078 = true := rfl

private theorem chk_klMinTree880_t0_b1_n1079 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 646 klMinTree880_t0_b1_n1079 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c1076 chk_klMinTree880_t0_b1_c1077 chk_klMinTree880_t0_b1_c1078

private theorem chk_klMinTree880_t0_b1_n1080 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 160 klMinTree880_t0_b1_n1080 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n1071 chk_klMinTree880_t0_b1_n1075 chk_klMinTree880_t0_b1_n1079

private theorem chk_klMinTree880_t0_b1_c1081 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 241 klMinTree880_t0_b1_c1081 = true := rfl

private theorem chk_klMinTree880_t0_b1_c1082 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 970 klMinTree880_t0_b1_c1082 = true := rfl

private theorem chk_klMinTree880_t0_b1_c1083 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1699 klMinTree880_t0_b1_c1083 = true := rfl

private theorem chk_klMinTree880_t0_b1_n1084 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 241 klMinTree880_t0_b1_n1084 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c1081 chk_klMinTree880_t0_b1_c1082 chk_klMinTree880_t0_b1_c1083

private theorem chk_klMinTree880_t0_b1_c1085 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 484 klMinTree880_t0_b1_c1085 = true := rfl

private theorem chk_klMinTree880_t0_b1_c1086 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1213 klMinTree880_t0_b1_c1086 = true := rfl

private theorem chk_klMinTree880_t0_b1_c1087 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1942 klMinTree880_t0_b1_c1087 = true := rfl

private theorem chk_klMinTree880_t0_b1_n1088 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 484 klMinTree880_t0_b1_n1088 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c1085 chk_klMinTree880_t0_b1_c1086 chk_klMinTree880_t0_b1_c1087

private theorem chk_klMinTree880_t0_b1_c1089 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 727 klMinTree880_t0_b1_c1089 = true := rfl

private theorem chk_klMinTree880_t0_b1_c1090 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1456 klMinTree880_t0_b1_c1090 = true := rfl

private theorem chk_klMinTree880_t0_b1_c1091 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2185 klMinTree880_t0_b1_c1091 = true := rfl

private theorem chk_klMinTree880_t0_b1_n1092 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 727 klMinTree880_t0_b1_n1092 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c1089 chk_klMinTree880_t0_b1_c1090 chk_klMinTree880_t0_b1_c1091

private theorem chk_klMinTree880_t0_b1_n1093 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 241 klMinTree880_t0_b1_n1093 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n1084 chk_klMinTree880_t0_b1_n1088 chk_klMinTree880_t0_b1_n1092

private theorem chk_klMinTree880_t0_b1_n1094 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 79 klMinTree880_t0_b1_n1094 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n1067 chk_klMinTree880_t0_b1_n1080 chk_klMinTree880_t0_b1_n1093

private theorem chk_klMinTree880_t0_p122 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 25 klMinTree880_t0_p122 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n1014 chk_klMinTree880_t0_b1_n1054 chk_klMinTree880_t0_b1_n1094

/-- Verified `klMinCheckSub0` certificate shard `ZeroI` (`52,094` leaves). -/
theorem klMinTree880_checkZeroI :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 16 klMinTree880_t0_p121 = true ∧
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 25 klMinTree880_t0_p122 = true :=
  ⟨chk_klMinTree880_t0_p121, chk_klMinTree880_t0_p122⟩

end
