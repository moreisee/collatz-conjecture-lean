module

public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightySevenFiveTreeZero
public import Collatz.KrasikovLagariasEightySevenFiveTreeTwo

/-!
# Krasikov–Lagarias `γ = 7/8` (`0.875`) Check Shard `TwoE`

Kernel-verified `klMinCheckSub2` leaf-inequality shard covering `3` depth-3 subtrees
(`p120`, `p121`, `p122`; `64,627` leaves) of `klMinTree875_t2`.
-/

@[expose] public section

private theorem chk_klMinTree875_t2_c882 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 7 klMinTree875_t2_c882 = true := rfl

private theorem chk_klMinTree875_t2_c883 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 736 klMinTree875_t2_c883 = true := rfl

private theorem chk_klMinTree875_t2_c884 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1465 klMinTree875_t2_c884 = true := rfl

private theorem chk_klMinTree875_t2_n885 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 7 klMinTree875_t2_n885 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c882 chk_klMinTree875_t2_c883 chk_klMinTree875_t2_c884

private theorem chk_klMinTree875_t2_c886 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 250 klMinTree875_t2_c886 = true := rfl

private theorem chk_klMinTree875_t2_c887 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 493 klMinTree875_t2_c887 = true := rfl

private theorem chk_klMinTree875_t2_n888 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 7 klMinTree875_t2_n888 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n885 chk_klMinTree875_t2_c886 chk_klMinTree875_t2_c887

private theorem chk_klMinTree875_t2_c889 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 88 klMinTree875_t2_c889 = true := rfl

private theorem chk_klMinTree875_t2_c890 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 817 klMinTree875_t2_c890 = true := rfl

private theorem chk_klMinTree875_t2_c891 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1546 klMinTree875_t2_c891 = true := rfl

private theorem chk_klMinTree875_t2_n892 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 88 klMinTree875_t2_n892 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c889 chk_klMinTree875_t2_c890 chk_klMinTree875_t2_c891

private theorem chk_klMinTree875_t2_c893 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 331 klMinTree875_t2_c893 = true := rfl

private theorem chk_klMinTree875_t2_c894 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 574 klMinTree875_t2_c894 = true := rfl

private theorem chk_klMinTree875_t2_c895 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1303 klMinTree875_t2_c895 = true := rfl

private theorem chk_klMinTree875_t2_c896 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2032 klMinTree875_t2_c896 = true := rfl

private theorem chk_klMinTree875_t2_n897 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 574 klMinTree875_t2_n897 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c894 chk_klMinTree875_t2_c895 chk_klMinTree875_t2_c896

private theorem chk_klMinTree875_t2_n898 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 88 klMinTree875_t2_n898 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n892 chk_klMinTree875_t2_c893 chk_klMinTree875_t2_n897

private theorem chk_klMinTree875_t2_c899 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 169 klMinTree875_t2_c899 = true := rfl

private theorem chk_klMinTree875_t2_c900 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 898 klMinTree875_t2_c900 = true := rfl

private theorem chk_klMinTree875_t2_c901 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1627 klMinTree875_t2_c901 = true := rfl

private theorem chk_klMinTree875_t2_n902 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 169 klMinTree875_t2_n902 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c899 chk_klMinTree875_t2_c900 chk_klMinTree875_t2_c901

private theorem chk_klMinTree875_t2_c903 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 412 klMinTree875_t2_c903 = true := rfl

private theorem chk_klMinTree875_t2_c904 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1141 klMinTree875_t2_c904 = true := rfl

private theorem chk_klMinTree875_t2_c905 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1870 klMinTree875_t2_c905 = true := rfl

private theorem chk_klMinTree875_t2_n906 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 412 klMinTree875_t2_n906 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c903 chk_klMinTree875_t2_c904 chk_klMinTree875_t2_c905

private theorem chk_klMinTree875_t2_c907 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 655 klMinTree875_t2_c907 = true := rfl

private theorem chk_klMinTree875_t2_c908 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1384 klMinTree875_t2_c908 = true := rfl

private theorem chk_klMinTree875_t2_c909 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2113 klMinTree875_t2_c909 = true := rfl

private theorem chk_klMinTree875_t2_n910 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 655 klMinTree875_t2_n910 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c907 chk_klMinTree875_t2_c908 chk_klMinTree875_t2_c909

private theorem chk_klMinTree875_t2_n911 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 169 klMinTree875_t2_n911 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n902 chk_klMinTree875_t2_n906 chk_klMinTree875_t2_n910

private theorem chk_klMinTree875_t2_n912 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 7 klMinTree875_t2_n912 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n888 chk_klMinTree875_t2_n898 chk_klMinTree875_t2_n911

private theorem chk_klMinTree875_t2_c913 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 34 klMinTree875_t2_c913 = true := rfl

private theorem chk_klMinTree875_t2_c914 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 763 klMinTree875_t2_c914 = true := rfl

private theorem chk_klMinTree875_t2_c915 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1492 klMinTree875_t2_c915 = true := rfl

private theorem chk_klMinTree875_t2_n916 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 34 klMinTree875_t2_n916 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c913 chk_klMinTree875_t2_c914 chk_klMinTree875_t2_c915

private theorem chk_klMinTree875_t2_c917 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 277 klMinTree875_t2_c917 = true := rfl

private theorem chk_klMinTree875_t2_c918 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1006 klMinTree875_t2_c918 = true := rfl

private theorem chk_klMinTree875_t2_c919 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1735 klMinTree875_t2_c919 = true := rfl

private theorem chk_klMinTree875_t2_n920 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 277 klMinTree875_t2_n920 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c917 chk_klMinTree875_t2_c918 chk_klMinTree875_t2_c919

private theorem chk_klMinTree875_t2_c921 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 520 klMinTree875_t2_c921 = true := rfl

private theorem chk_klMinTree875_t2_c922 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1249 klMinTree875_t2_c922 = true := rfl

private theorem chk_klMinTree875_t2_c923 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1978 klMinTree875_t2_c923 = true := rfl

private theorem chk_klMinTree875_t2_n924 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 520 klMinTree875_t2_n924 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c921 chk_klMinTree875_t2_c922 chk_klMinTree875_t2_c923

private theorem chk_klMinTree875_t2_n925 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 34 klMinTree875_t2_n925 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n916 chk_klMinTree875_t2_n920 chk_klMinTree875_t2_n924

private theorem chk_klMinTree875_t2_c926 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 115 klMinTree875_t2_c926 = true := rfl

private theorem chk_klMinTree875_t2_c927 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 844 klMinTree875_t2_c927 = true := rfl

private theorem chk_klMinTree875_t2_c928 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1573 klMinTree875_t2_c928 = true := rfl

private theorem chk_klMinTree875_t2_n929 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 115 klMinTree875_t2_n929 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c926 chk_klMinTree875_t2_c927 chk_klMinTree875_t2_c928

private theorem chk_klMinTree875_t2_c930 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 358 klMinTree875_t2_c930 = true := rfl

private theorem chk_klMinTree875_t2_c931 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 601 klMinTree875_t2_c931 = true := rfl

private theorem chk_klMinTree875_t2_c932 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1330 klMinTree875_t2_c932 = true := rfl

private theorem chk_klMinTree875_t2_c933 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2059 klMinTree875_t2_c933 = true := rfl

private theorem chk_klMinTree875_t2_n934 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 601 klMinTree875_t2_n934 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c931 chk_klMinTree875_t2_c932 chk_klMinTree875_t2_c933

private theorem chk_klMinTree875_t2_n935 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 115 klMinTree875_t2_n935 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n929 chk_klMinTree875_t2_c930 chk_klMinTree875_t2_n934

private theorem chk_klMinTree875_t2_c936 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 196 klMinTree875_t2_c936 = true := rfl

private theorem chk_klMinTree875_t2_c937 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 925 klMinTree875_t2_c937 = true := rfl

private theorem chk_klMinTree875_t2_c938 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1654 klMinTree875_t2_c938 = true := rfl

private theorem chk_klMinTree875_t2_n939 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 196 klMinTree875_t2_n939 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c936 chk_klMinTree875_t2_c937 chk_klMinTree875_t2_c938

private theorem chk_klMinTree875_t2_c940 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 439 klMinTree875_t2_c940 = true := rfl

private theorem chk_klMinTree875_t2_c941 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1168 klMinTree875_t2_c941 = true := rfl

private theorem chk_klMinTree875_t2_c942 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1897 klMinTree875_t2_c942 = true := rfl

private theorem chk_klMinTree875_t2_n943 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 439 klMinTree875_t2_n943 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c940 chk_klMinTree875_t2_c941 chk_klMinTree875_t2_c942

private theorem chk_klMinTree875_t2_c944 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 682 klMinTree875_t2_c944 = true := rfl

private theorem chk_klMinTree875_t2_n945 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 196 klMinTree875_t2_n945 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n939 chk_klMinTree875_t2_n943 chk_klMinTree875_t2_c944

private theorem chk_klMinTree875_t2_n946 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 34 klMinTree875_t2_n946 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n925 chk_klMinTree875_t2_n935 chk_klMinTree875_t2_n945

private theorem chk_klMinTree875_t2_c947 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 61 klMinTree875_t2_c947 = true := rfl

private theorem chk_klMinTree875_t2_c948 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 790 klMinTree875_t2_c948 = true := rfl

private theorem chk_klMinTree875_t2_c949 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1519 klMinTree875_t2_c949 = true := rfl

private theorem chk_klMinTree875_t2_n950 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 61 klMinTree875_t2_n950 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c947 chk_klMinTree875_t2_c948 chk_klMinTree875_t2_c949

private theorem chk_klMinTree875_t2_c951 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 304 klMinTree875_t2_c951 = true := rfl

private theorem chk_klMinTree875_t2_c952 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1033 klMinTree875_t2_c952 = true := rfl

private theorem chk_klMinTree875_t2_c953 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1762 klMinTree875_t2_c953 = true := rfl

private theorem chk_klMinTree875_t2_n954 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 304 klMinTree875_t2_n954 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c951 chk_klMinTree875_t2_c952 chk_klMinTree875_t2_c953

private theorem chk_klMinTree875_t2_c955 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 547 klMinTree875_t2_c955 = true := rfl

private theorem chk_klMinTree875_t2_n956 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 61 klMinTree875_t2_n956 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n950 chk_klMinTree875_t2_n954 chk_klMinTree875_t2_c955

private theorem chk_klMinTree875_t2_c957 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 142 klMinTree875_t2_c957 = true := rfl

private theorem chk_klMinTree875_t2_c958 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 871 klMinTree875_t2_c958 = true := rfl

private theorem chk_klMinTree875_t2_c959 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1600 klMinTree875_t2_c959 = true := rfl

private theorem chk_klMinTree875_t2_n960 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 142 klMinTree875_t2_n960 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c957 chk_klMinTree875_t2_c958 chk_klMinTree875_t2_c959

private theorem chk_klMinTree875_t2_c961 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 385 klMinTree875_t2_c961 = true := rfl

private theorem chk_klMinTree875_t2_c962 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1114 klMinTree875_t2_c962 = true := rfl

private theorem chk_klMinTree875_t2_c963 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1843 klMinTree875_t2_c963 = true := rfl

private theorem chk_klMinTree875_t2_n964 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 385 klMinTree875_t2_n964 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c961 chk_klMinTree875_t2_c962 chk_klMinTree875_t2_c963

private theorem chk_klMinTree875_t2_c965 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 628 klMinTree875_t2_c965 = true := rfl

private theorem chk_klMinTree875_t2_c966 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1357 klMinTree875_t2_c966 = true := rfl

private theorem chk_klMinTree875_t2_c967 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2086 klMinTree875_t2_c967 = true := rfl

private theorem chk_klMinTree875_t2_n968 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 628 klMinTree875_t2_n968 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c965 chk_klMinTree875_t2_c966 chk_klMinTree875_t2_c967

private theorem chk_klMinTree875_t2_n969 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 142 klMinTree875_t2_n969 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n960 chk_klMinTree875_t2_n964 chk_klMinTree875_t2_n968

private theorem chk_klMinTree875_t2_c970 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 223 klMinTree875_t2_c970 = true := rfl

private theorem chk_klMinTree875_t2_c971 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 952 klMinTree875_t2_c971 = true := rfl

private theorem chk_klMinTree875_t2_c972 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1681 klMinTree875_t2_c972 = true := rfl

private theorem chk_klMinTree875_t2_n973 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 223 klMinTree875_t2_n973 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c970 chk_klMinTree875_t2_c971 chk_klMinTree875_t2_c972

private theorem chk_klMinTree875_t2_c974 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 466 klMinTree875_t2_c974 = true := rfl

private theorem chk_klMinTree875_t2_c975 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 709 klMinTree875_t2_c975 = true := rfl

private theorem chk_klMinTree875_t2_n976 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 223 klMinTree875_t2_n976 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n973 chk_klMinTree875_t2_c974 chk_klMinTree875_t2_c975

private theorem chk_klMinTree875_t2_n977 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 61 klMinTree875_t2_n977 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n956 chk_klMinTree875_t2_n969 chk_klMinTree875_t2_n976

private theorem chk_klMinTree875_t2_p120 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 7 klMinTree875_t2_p120 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n912 chk_klMinTree875_t2_n946 chk_klMinTree875_t2_n977

private theorem chk_klMinTree875_t2_c978 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 16 klMinTree875_t2_c978 = true := rfl

private theorem chk_klMinTree875_t2_c979 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 745 klMinTree875_t2_c979 = true := rfl

private theorem chk_klMinTree875_t2_c980 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1474 klMinTree875_t2_c980 = true := rfl

private theorem chk_klMinTree875_t2_n981 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 16 klMinTree875_t2_n981 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c978 chk_klMinTree875_t2_c979 chk_klMinTree875_t2_c980

private theorem chk_klMinTree875_t2_c982 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 259 klMinTree875_t2_c982 = true := rfl

private theorem chk_klMinTree875_t2_c983 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 988 klMinTree875_t2_c983 = true := rfl

private theorem chk_klMinTree875_t2_c984 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1717 klMinTree875_t2_c984 = true := rfl

private theorem chk_klMinTree875_t2_n985 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 259 klMinTree875_t2_n985 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c982 chk_klMinTree875_t2_c983 chk_klMinTree875_t2_c984

private theorem chk_klMinTree875_t2_c986 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 502 klMinTree875_t2_c986 = true := rfl

private theorem chk_klMinTree875_t2_c987 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1231 klMinTree875_t2_c987 = true := rfl

private theorem chk_klMinTree875_t2_c988 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1960 klMinTree875_t2_c988 = true := rfl

private theorem chk_klMinTree875_t2_n989 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 502 klMinTree875_t2_n989 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c986 chk_klMinTree875_t2_c987 chk_klMinTree875_t2_c988

private theorem chk_klMinTree875_t2_n990 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 16 klMinTree875_t2_n990 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n981 chk_klMinTree875_t2_n985 chk_klMinTree875_t2_n989

private theorem chk_klMinTree875_t2_c991 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 97 klMinTree875_t2_c991 = true := rfl

private theorem chk_klMinTree875_t2_c992 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 826 klMinTree875_t2_c992 = true := rfl

private theorem chk_klMinTree875_t2_c993 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1555 klMinTree875_t2_c993 = true := rfl

private theorem chk_klMinTree875_t2_n994 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 97 klMinTree875_t2_n994 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c991 chk_klMinTree875_t2_c992 chk_klMinTree875_t2_c993

private theorem chk_klMinTree875_t2_c995 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 340 klMinTree875_t2_c995 = true := rfl

private theorem chk_klMinTree875_t2_c996 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1069 klMinTree875_t2_c996 = true := rfl

private theorem chk_klMinTree875_t2_c997 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1798 klMinTree875_t2_c997 = true := rfl

private theorem chk_klMinTree875_t2_n998 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 340 klMinTree875_t2_n998 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c995 chk_klMinTree875_t2_c996 chk_klMinTree875_t2_c997

private theorem chk_klMinTree875_t2_c999 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 583 klMinTree875_t2_c999 = true := rfl

private theorem chk_klMinTree875_t2_c1000 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1312 klMinTree875_t2_c1000 = true := rfl

private theorem chk_klMinTree875_t2_c1001 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2041 klMinTree875_t2_c1001 = true := rfl

private theorem chk_klMinTree875_t2_n1002 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 583 klMinTree875_t2_n1002 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c999 chk_klMinTree875_t2_c1000 chk_klMinTree875_t2_c1001

private theorem chk_klMinTree875_t2_n1003 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 97 klMinTree875_t2_n1003 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n994 chk_klMinTree875_t2_n998 chk_klMinTree875_t2_n1002

private theorem chk_klMinTree875_t2_c1004 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 178 klMinTree875_t2_c1004 = true := rfl

private theorem chk_klMinTree875_t2_c1005 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 907 klMinTree875_t2_c1005 = true := rfl

private theorem chk_klMinTree875_t2_c1006 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1636 klMinTree875_t2_c1006 = true := rfl

private theorem chk_klMinTree875_t2_n1007 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 178 klMinTree875_t2_n1007 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1004 chk_klMinTree875_t2_c1005 chk_klMinTree875_t2_c1006

private theorem chk_klMinTree875_t2_c1008 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 421 klMinTree875_t2_c1008 = true := rfl

private theorem chk_klMinTree875_t2_c1009 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 664 klMinTree875_t2_c1009 = true := rfl

private theorem chk_klMinTree875_t2_c1010 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1393 klMinTree875_t2_c1010 = true := rfl

private theorem chk_klMinTree875_t2_c1011 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2122 klMinTree875_t2_c1011 = true := rfl

private theorem chk_klMinTree875_t2_n1012 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 664 klMinTree875_t2_n1012 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1009 chk_klMinTree875_t2_c1010 chk_klMinTree875_t2_c1011

private theorem chk_klMinTree875_t2_n1013 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 178 klMinTree875_t2_n1013 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1007 chk_klMinTree875_t2_c1008 chk_klMinTree875_t2_n1012

private theorem chk_klMinTree875_t2_n1014 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 16 klMinTree875_t2_n1014 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n990 chk_klMinTree875_t2_n1003 chk_klMinTree875_t2_n1013

private theorem chk_klMinTree875_t2_c1015 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 43 klMinTree875_t2_c1015 = true := rfl

private theorem chk_klMinTree875_t2_c1016 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 772 klMinTree875_t2_c1016 = true := rfl

private theorem chk_klMinTree875_t2_c1017 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1501 klMinTree875_t2_c1017 = true := rfl

private theorem chk_klMinTree875_t2_n1018 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 43 klMinTree875_t2_n1018 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1015 chk_klMinTree875_t2_c1016 chk_klMinTree875_t2_c1017

private theorem chk_klMinTree875_t2_c1019 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 286 klMinTree875_t2_c1019 = true := rfl

private theorem chk_klMinTree875_t2_c1020 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1015 klMinTree875_t2_c1020 = true := rfl

private theorem chk_klMinTree875_t2_c1021 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1744 klMinTree875_t2_c1021 = true := rfl

private theorem chk_klMinTree875_t2_n1022 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 286 klMinTree875_t2_n1022 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1019 chk_klMinTree875_t2_c1020 chk_klMinTree875_t2_c1021

private theorem chk_klMinTree875_t2_c1023 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 529 klMinTree875_t2_c1023 = true := rfl

private theorem chk_klMinTree875_t2_n1024 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 43 klMinTree875_t2_n1024 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1018 chk_klMinTree875_t2_n1022 chk_klMinTree875_t2_c1023

private theorem chk_klMinTree875_t2_c1025 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 124 klMinTree875_t2_c1025 = true := rfl

private theorem chk_klMinTree875_t2_c1026 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 853 klMinTree875_t2_c1026 = true := rfl

private theorem chk_klMinTree875_t2_c1027 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1582 klMinTree875_t2_c1027 = true := rfl

private theorem chk_klMinTree875_t2_n1028 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 124 klMinTree875_t2_n1028 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1025 chk_klMinTree875_t2_c1026 chk_klMinTree875_t2_c1027

private theorem chk_klMinTree875_t2_c1029 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 367 klMinTree875_t2_c1029 = true := rfl

private theorem chk_klMinTree875_t2_c1030 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1096 klMinTree875_t2_c1030 = true := rfl

private theorem chk_klMinTree875_t2_c1031 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1825 klMinTree875_t2_c1031 = true := rfl

private theorem chk_klMinTree875_t2_n1032 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 367 klMinTree875_t2_n1032 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1029 chk_klMinTree875_t2_c1030 chk_klMinTree875_t2_c1031

private theorem chk_klMinTree875_t2_c1033 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 610 klMinTree875_t2_c1033 = true := rfl

private theorem chk_klMinTree875_t2_c1034 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1339 klMinTree875_t2_c1034 = true := rfl

private theorem chk_klMinTree875_t2_c1035 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2068 klMinTree875_t2_c1035 = true := rfl

private theorem chk_klMinTree875_t2_n1036 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 610 klMinTree875_t2_n1036 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1033 chk_klMinTree875_t2_c1034 chk_klMinTree875_t2_c1035

private theorem chk_klMinTree875_t2_n1037 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 124 klMinTree875_t2_n1037 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1028 chk_klMinTree875_t2_n1032 chk_klMinTree875_t2_n1036

private theorem chk_klMinTree875_t2_c1038 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 205 klMinTree875_t2_c1038 = true := rfl

private theorem chk_klMinTree875_t2_c1039 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 934 klMinTree875_t2_c1039 = true := rfl

private theorem chk_klMinTree875_t2_c1040 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1663 klMinTree875_t2_c1040 = true := rfl

private theorem chk_klMinTree875_t2_n1041 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 205 klMinTree875_t2_n1041 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1038 chk_klMinTree875_t2_c1039 chk_klMinTree875_t2_c1040

private theorem chk_klMinTree875_t2_c1042 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 448 klMinTree875_t2_c1042 = true := rfl

private theorem chk_klMinTree875_t2_c1043 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1177 klMinTree875_t2_c1043 = true := rfl

private theorem chk_klMinTree875_t2_c1044 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1906 klMinTree875_t2_c1044 = true := rfl

private theorem chk_klMinTree875_t2_n1045 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 448 klMinTree875_t2_n1045 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1042 chk_klMinTree875_t2_c1043 chk_klMinTree875_t2_c1044

private theorem chk_klMinTree875_t2_c1046 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 691 klMinTree875_t2_c1046 = true := rfl

private theorem chk_klMinTree875_t2_c1047 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1420 klMinTree875_t2_c1047 = true := rfl

private theorem chk_klMinTree875_t2_c1048 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2149 klMinTree875_t2_c1048 = true := rfl

private theorem chk_klMinTree875_t2_n1049 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 691 klMinTree875_t2_n1049 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1046 chk_klMinTree875_t2_c1047 chk_klMinTree875_t2_c1048

private theorem chk_klMinTree875_t2_n1050 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 205 klMinTree875_t2_n1050 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1041 chk_klMinTree875_t2_n1045 chk_klMinTree875_t2_n1049

private theorem chk_klMinTree875_t2_n1051 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 43 klMinTree875_t2_n1051 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1024 chk_klMinTree875_t2_n1037 chk_klMinTree875_t2_n1050

private theorem chk_klMinTree875_t2_c1052 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 70 klMinTree875_t2_c1052 = true := rfl

private theorem chk_klMinTree875_t2_c1053 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 799 klMinTree875_t2_c1053 = true := rfl

private theorem chk_klMinTree875_t2_c1054 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1528 klMinTree875_t2_c1054 = true := rfl

private theorem chk_klMinTree875_t2_n1055 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 70 klMinTree875_t2_n1055 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1052 chk_klMinTree875_t2_c1053 chk_klMinTree875_t2_c1054

private theorem chk_klMinTree875_t2_c1056 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 313 klMinTree875_t2_c1056 = true := rfl

private theorem chk_klMinTree875_t2_c1057 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1042 klMinTree875_t2_c1057 = true := rfl

private theorem chk_klMinTree875_t2_c1058 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1771 klMinTree875_t2_c1058 = true := rfl

private theorem chk_klMinTree875_t2_n1059 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 313 klMinTree875_t2_n1059 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1056 chk_klMinTree875_t2_c1057 chk_klMinTree875_t2_c1058

private theorem chk_klMinTree875_t2_c1060 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 556 klMinTree875_t2_c1060 = true := rfl

private theorem chk_klMinTree875_t2_c1061 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1285 klMinTree875_t2_c1061 = true := rfl

private theorem chk_klMinTree875_t2_c1062 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2014 klMinTree875_t2_c1062 = true := rfl

private theorem chk_klMinTree875_t2_n1063 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 556 klMinTree875_t2_n1063 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1060 chk_klMinTree875_t2_c1061 chk_klMinTree875_t2_c1062

private theorem chk_klMinTree875_t2_n1064 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 70 klMinTree875_t2_n1064 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1055 chk_klMinTree875_t2_n1059 chk_klMinTree875_t2_n1063

private theorem chk_klMinTree875_t2_c1065 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 151 klMinTree875_t2_c1065 = true := rfl

private theorem chk_klMinTree875_t2_c1066 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 880 klMinTree875_t2_c1066 = true := rfl

private theorem chk_klMinTree875_t2_c1067 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1609 klMinTree875_t2_c1067 = true := rfl

private theorem chk_klMinTree875_t2_n1068 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 151 klMinTree875_t2_n1068 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1065 chk_klMinTree875_t2_c1066 chk_klMinTree875_t2_c1067

private theorem chk_klMinTree875_t2_c1069 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 394 klMinTree875_t2_c1069 = true := rfl

private theorem chk_klMinTree875_t2_c1070 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1123 klMinTree875_t2_c1070 = true := rfl

private theorem chk_klMinTree875_t2_c1071 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1852 klMinTree875_t2_c1071 = true := rfl

private theorem chk_klMinTree875_t2_n1072 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 394 klMinTree875_t2_n1072 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1069 chk_klMinTree875_t2_c1070 chk_klMinTree875_t2_c1071

private theorem chk_klMinTree875_t2_c1073 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 637 klMinTree875_t2_c1073 = true := rfl

private theorem chk_klMinTree875_t2_c1074 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1366 klMinTree875_t2_c1074 = true := rfl

private theorem chk_klMinTree875_t2_c1075 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2095 klMinTree875_t2_c1075 = true := rfl

private theorem chk_klMinTree875_t2_n1076 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 637 klMinTree875_t2_n1076 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1073 chk_klMinTree875_t2_c1074 chk_klMinTree875_t2_c1075

private theorem chk_klMinTree875_t2_n1077 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 151 klMinTree875_t2_n1077 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1068 chk_klMinTree875_t2_n1072 chk_klMinTree875_t2_n1076

private theorem chk_klMinTree875_t2_c1078 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 232 klMinTree875_t2_c1078 = true := rfl

private theorem chk_klMinTree875_t2_c1079 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 961 klMinTree875_t2_c1079 = true := rfl

private theorem chk_klMinTree875_t2_c1080 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1690 klMinTree875_t2_c1080 = true := rfl

private theorem chk_klMinTree875_t2_n1081 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 232 klMinTree875_t2_n1081 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1078 chk_klMinTree875_t2_c1079 chk_klMinTree875_t2_c1080

private theorem chk_klMinTree875_t2_c1082 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 475 klMinTree875_t2_c1082 = true := rfl

private theorem chk_klMinTree875_t2_c1083 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1204 klMinTree875_t2_c1083 = true := rfl

private theorem chk_klMinTree875_t2_c1084 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1933 klMinTree875_t2_c1084 = true := rfl

private theorem chk_klMinTree875_t2_n1085 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 475 klMinTree875_t2_n1085 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1082 chk_klMinTree875_t2_c1083 chk_klMinTree875_t2_c1084

private theorem chk_klMinTree875_t2_c1086 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 718 klMinTree875_t2_c1086 = true := rfl

private theorem chk_klMinTree875_t2_n1087 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 232 klMinTree875_t2_n1087 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1081 chk_klMinTree875_t2_n1085 chk_klMinTree875_t2_c1086

private theorem chk_klMinTree875_t2_n1088 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 70 klMinTree875_t2_n1088 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1064 chk_klMinTree875_t2_n1077 chk_klMinTree875_t2_n1087

private theorem chk_klMinTree875_t2_p121 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 16 klMinTree875_t2_p121 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1014 chk_klMinTree875_t2_n1051 chk_klMinTree875_t2_n1088

private theorem chk_klMinTree875_t2_c1089 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 25 klMinTree875_t2_c1089 = true := rfl

private theorem chk_klMinTree875_t2_c1090 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 754 klMinTree875_t2_c1090 = true := rfl

private theorem chk_klMinTree875_t2_c1091 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1483 klMinTree875_t2_c1091 = true := rfl

private theorem chk_klMinTree875_t2_n1092 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 25 klMinTree875_t2_n1092 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1089 chk_klMinTree875_t2_c1090 chk_klMinTree875_t2_c1091

private theorem chk_klMinTree875_t2_c1093 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 268 klMinTree875_t2_c1093 = true := rfl

private theorem chk_klMinTree875_t2_c1094 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 997 klMinTree875_t2_c1094 = true := rfl

private theorem chk_klMinTree875_t2_c1095 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1726 klMinTree875_t2_c1095 = true := rfl

private theorem chk_klMinTree875_t2_n1096 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 268 klMinTree875_t2_n1096 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1093 chk_klMinTree875_t2_c1094 chk_klMinTree875_t2_c1095

private theorem chk_klMinTree875_t2_c1097 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 511 klMinTree875_t2_c1097 = true := rfl

private theorem chk_klMinTree875_t2_c1098 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1240 klMinTree875_t2_c1098 = true := rfl

private theorem chk_klMinTree875_t2_c1099 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1969 klMinTree875_t2_c1099 = true := rfl

private theorem chk_klMinTree875_t2_n1100 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 511 klMinTree875_t2_n1100 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1097 chk_klMinTree875_t2_c1098 chk_klMinTree875_t2_c1099

private theorem chk_klMinTree875_t2_n1101 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 25 klMinTree875_t2_n1101 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1092 chk_klMinTree875_t2_n1096 chk_klMinTree875_t2_n1100

private theorem chk_klMinTree875_t2_c1102 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 106 klMinTree875_t2_c1102 = true := rfl

private theorem chk_klMinTree875_t2_c1103 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 835 klMinTree875_t2_c1103 = true := rfl

private theorem chk_klMinTree875_t2_c1104 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1564 klMinTree875_t2_c1104 = true := rfl

private theorem chk_klMinTree875_t2_n1105 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 106 klMinTree875_t2_n1105 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1102 chk_klMinTree875_t2_c1103 chk_klMinTree875_t2_c1104

private theorem chk_klMinTree875_t2_c1106 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 349 klMinTree875_t2_c1106 = true := rfl

private theorem chk_klMinTree875_t2_c1107 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 592 klMinTree875_t2_c1107 = true := rfl

private theorem chk_klMinTree875_t2_c1108 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1321 klMinTree875_t2_c1108 = true := rfl

private theorem chk_klMinTree875_t2_c1109 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2050 klMinTree875_t2_c1109 = true := rfl

private theorem chk_klMinTree875_t2_n1110 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 592 klMinTree875_t2_n1110 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1107 chk_klMinTree875_t2_c1108 chk_klMinTree875_t2_c1109

private theorem chk_klMinTree875_t2_n1111 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 106 klMinTree875_t2_n1111 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1105 chk_klMinTree875_t2_c1106 chk_klMinTree875_t2_n1110

private theorem chk_klMinTree875_t2_c1112 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 187 klMinTree875_t2_c1112 = true := rfl

private theorem chk_klMinTree875_t2_c1113 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 916 klMinTree875_t2_c1113 = true := rfl

private theorem chk_klMinTree875_t2_c1114 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1645 klMinTree875_t2_c1114 = true := rfl

private theorem chk_klMinTree875_t2_n1115 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 187 klMinTree875_t2_n1115 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1112 chk_klMinTree875_t2_c1113 chk_klMinTree875_t2_c1114

private theorem chk_klMinTree875_t2_c1116 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 430 klMinTree875_t2_c1116 = true := rfl

private theorem chk_klMinTree875_t2_c1117 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1159 klMinTree875_t2_c1117 = true := rfl

private theorem chk_klMinTree875_t2_c1118 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1888 klMinTree875_t2_c1118 = true := rfl

private theorem chk_klMinTree875_t2_n1119 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 430 klMinTree875_t2_n1119 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1116 chk_klMinTree875_t2_c1117 chk_klMinTree875_t2_c1118

private theorem chk_klMinTree875_t2_c1120 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 673 klMinTree875_t2_c1120 = true := rfl

private theorem chk_klMinTree875_t2_c1121 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1402 klMinTree875_t2_c1121 = true := rfl

private theorem chk_klMinTree875_t2_c1122 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2131 klMinTree875_t2_c1122 = true := rfl

private theorem chk_klMinTree875_t2_n1123 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 673 klMinTree875_t2_n1123 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1120 chk_klMinTree875_t2_c1121 chk_klMinTree875_t2_c1122

private theorem chk_klMinTree875_t2_n1124 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 187 klMinTree875_t2_n1124 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1115 chk_klMinTree875_t2_n1119 chk_klMinTree875_t2_n1123

private theorem chk_klMinTree875_t2_n1125 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 25 klMinTree875_t2_n1125 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1101 chk_klMinTree875_t2_n1111 chk_klMinTree875_t2_n1124

private theorem chk_klMinTree875_t2_c1126 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 52 klMinTree875_t2_c1126 = true := rfl

private theorem chk_klMinTree875_t2_c1127 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 295 klMinTree875_t2_c1127 = true := rfl

private theorem chk_klMinTree875_t2_c1128 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1024 klMinTree875_t2_c1128 = true := rfl

private theorem chk_klMinTree875_t2_c1129 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1753 klMinTree875_t2_c1129 = true := rfl

private theorem chk_klMinTree875_t2_n1130 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 295 klMinTree875_t2_n1130 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1127 chk_klMinTree875_t2_c1128 chk_klMinTree875_t2_c1129

private theorem chk_klMinTree875_t2_c1131 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 538 klMinTree875_t2_c1131 = true := rfl

private theorem chk_klMinTree875_t2_c1132 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1267 klMinTree875_t2_c1132 = true := rfl

private theorem chk_klMinTree875_t2_c1133 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1996 klMinTree875_t2_c1133 = true := rfl

private theorem chk_klMinTree875_t2_n1134 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 538 klMinTree875_t2_n1134 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1131 chk_klMinTree875_t2_c1132 chk_klMinTree875_t2_c1133

private theorem chk_klMinTree875_t2_n1135 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 52 klMinTree875_t2_n1135 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1126 chk_klMinTree875_t2_n1130 chk_klMinTree875_t2_n1134

private theorem chk_klMinTree875_t2_c1136 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 133 klMinTree875_t2_c1136 = true := rfl

private theorem chk_klMinTree875_t2_c1137 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 862 klMinTree875_t2_c1137 = true := rfl

private theorem chk_klMinTree875_t2_c1138 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1591 klMinTree875_t2_c1138 = true := rfl

private theorem chk_klMinTree875_t2_n1139 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 133 klMinTree875_t2_n1139 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1136 chk_klMinTree875_t2_c1137 chk_klMinTree875_t2_c1138

private theorem chk_klMinTree875_t2_c1140 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 376 klMinTree875_t2_c1140 = true := rfl

private theorem chk_klMinTree875_t2_c1141 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1105 klMinTree875_t2_c1141 = true := rfl

private theorem chk_klMinTree875_t2_c1142 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1834 klMinTree875_t2_c1142 = true := rfl

private theorem chk_klMinTree875_t2_n1143 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 376 klMinTree875_t2_n1143 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1140 chk_klMinTree875_t2_c1141 chk_klMinTree875_t2_c1142

private theorem chk_klMinTree875_t2_c1144 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 619 klMinTree875_t2_c1144 = true := rfl

private theorem chk_klMinTree875_t2_c1145 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1348 klMinTree875_t2_c1145 = true := rfl

private theorem chk_klMinTree875_t2_c1146 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2077 klMinTree875_t2_c1146 = true := rfl

private theorem chk_klMinTree875_t2_n1147 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 619 klMinTree875_t2_n1147 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1144 chk_klMinTree875_t2_c1145 chk_klMinTree875_t2_c1146

private theorem chk_klMinTree875_t2_n1148 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 133 klMinTree875_t2_n1148 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1139 chk_klMinTree875_t2_n1143 chk_klMinTree875_t2_n1147

private theorem chk_klMinTree875_t2_c1149 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 214 klMinTree875_t2_c1149 = true := rfl

private theorem chk_klMinTree875_t2_c1150 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 457 klMinTree875_t2_c1150 = true := rfl

private theorem chk_klMinTree875_t2_c1151 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1186 klMinTree875_t2_c1151 = true := rfl

private theorem chk_klMinTree875_t2_c1152 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1915 klMinTree875_t2_c1152 = true := rfl

private theorem chk_klMinTree875_t2_n1153 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 457 klMinTree875_t2_n1153 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1150 chk_klMinTree875_t2_c1151 chk_klMinTree875_t2_c1152

private theorem chk_klMinTree875_t2_c1154 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 700 klMinTree875_t2_c1154 = true := rfl

private theorem chk_klMinTree875_t2_n1155 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 214 klMinTree875_t2_n1155 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1149 chk_klMinTree875_t2_n1153 chk_klMinTree875_t2_c1154

private theorem chk_klMinTree875_t2_n1156 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 52 klMinTree875_t2_n1156 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1135 chk_klMinTree875_t2_n1148 chk_klMinTree875_t2_n1155

private theorem chk_klMinTree875_t2_c1157 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 79 klMinTree875_t2_c1157 = true := rfl

private theorem chk_klMinTree875_t2_c1158 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 808 klMinTree875_t2_c1158 = true := rfl

private theorem chk_klMinTree875_t2_c1159 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1537 klMinTree875_t2_c1159 = true := rfl

private theorem chk_klMinTree875_t2_n1160 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 79 klMinTree875_t2_n1160 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1157 chk_klMinTree875_t2_c1158 chk_klMinTree875_t2_c1159

private theorem chk_klMinTree875_t2_c1161 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 322 klMinTree875_t2_c1161 = true := rfl

private theorem chk_klMinTree875_t2_c1162 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1051 klMinTree875_t2_c1162 = true := rfl

private theorem chk_klMinTree875_t2_c1163 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1780 klMinTree875_t2_c1163 = true := rfl

private theorem chk_klMinTree875_t2_n1164 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 322 klMinTree875_t2_n1164 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1161 chk_klMinTree875_t2_c1162 chk_klMinTree875_t2_c1163

private theorem chk_klMinTree875_t2_c1165 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 565 klMinTree875_t2_c1165 = true := rfl

private theorem chk_klMinTree875_t2_c1166 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1294 klMinTree875_t2_c1166 = true := rfl

private theorem chk_klMinTree875_t2_c1167 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2023 klMinTree875_t2_c1167 = true := rfl

private theorem chk_klMinTree875_t2_n1168 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 565 klMinTree875_t2_n1168 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1165 chk_klMinTree875_t2_c1166 chk_klMinTree875_t2_c1167

private theorem chk_klMinTree875_t2_n1169 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 79 klMinTree875_t2_n1169 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1160 chk_klMinTree875_t2_n1164 chk_klMinTree875_t2_n1168

private theorem chk_klMinTree875_t2_c1170 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 160 klMinTree875_t2_c1170 = true := rfl

private theorem chk_klMinTree875_t2_c1171 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 889 klMinTree875_t2_c1171 = true := rfl

private theorem chk_klMinTree875_t2_c1172 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1618 klMinTree875_t2_c1172 = true := rfl

private theorem chk_klMinTree875_t2_n1173 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 160 klMinTree875_t2_n1173 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1170 chk_klMinTree875_t2_c1171 chk_klMinTree875_t2_c1172

private theorem chk_klMinTree875_t2_c1174 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 403 klMinTree875_t2_c1174 = true := rfl

private theorem chk_klMinTree875_t2_c1175 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1132 klMinTree875_t2_c1175 = true := rfl

private theorem chk_klMinTree875_t2_c1176 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1861 klMinTree875_t2_c1176 = true := rfl

private theorem chk_klMinTree875_t2_n1177 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 403 klMinTree875_t2_n1177 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1174 chk_klMinTree875_t2_c1175 chk_klMinTree875_t2_c1176

private theorem chk_klMinTree875_t2_c1178 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 646 klMinTree875_t2_c1178 = true := rfl

private theorem chk_klMinTree875_t2_n1179 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 160 klMinTree875_t2_n1179 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1173 chk_klMinTree875_t2_n1177 chk_klMinTree875_t2_c1178

private theorem chk_klMinTree875_t2_c1180 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 241 klMinTree875_t2_c1180 = true := rfl

private theorem chk_klMinTree875_t2_c1181 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 970 klMinTree875_t2_c1181 = true := rfl

private theorem chk_klMinTree875_t2_c1182 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1699 klMinTree875_t2_c1182 = true := rfl

private theorem chk_klMinTree875_t2_n1183 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 241 klMinTree875_t2_n1183 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1180 chk_klMinTree875_t2_c1181 chk_klMinTree875_t2_c1182

private theorem chk_klMinTree875_t2_c1184 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 484 klMinTree875_t2_c1184 = true := rfl

private theorem chk_klMinTree875_t2_c1185 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1213 klMinTree875_t2_c1185 = true := rfl

private theorem chk_klMinTree875_t2_c1186 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1942 klMinTree875_t2_c1186 = true := rfl

private theorem chk_klMinTree875_t2_n1187 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 484 klMinTree875_t2_n1187 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1184 chk_klMinTree875_t2_c1185 chk_klMinTree875_t2_c1186

private theorem chk_klMinTree875_t2_c1188 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 727 klMinTree875_t2_c1188 = true := rfl

private theorem chk_klMinTree875_t2_n1189 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 241 klMinTree875_t2_n1189 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1183 chk_klMinTree875_t2_n1187 chk_klMinTree875_t2_c1188

private theorem chk_klMinTree875_t2_n1190 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 79 klMinTree875_t2_n1190 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1169 chk_klMinTree875_t2_n1179 chk_klMinTree875_t2_n1189

private theorem chk_klMinTree875_t2_p122 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 25 klMinTree875_t2_p122 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1125 chk_klMinTree875_t2_n1156 chk_klMinTree875_t2_n1190

/-- Verified `klMinCheckSub2` certificate shard `TwoE` (`64,627` leaves). -/
theorem klMinTree875_checkTwoE :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 7 klMinTree875_t2_p120 = true ∧
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 16 klMinTree875_t2_p121 = true ∧
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 25 klMinTree875_t2_p122 = true :=
  ⟨chk_klMinTree875_t2_p120, chk_klMinTree875_t2_p121, chk_klMinTree875_t2_p122⟩

end
