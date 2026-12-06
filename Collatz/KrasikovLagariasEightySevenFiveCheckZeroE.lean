module

public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightySevenFiveTreeZero
public import Collatz.KrasikovLagariasEightySevenFiveTreeTwo

/-!
# Krasikov–Lagarias `γ = 7/8` (`0.875`) Check Shard `ZeroE`

Kernel-verified `klMinCheckSub0` leaf-inequality shard covering `4` depth-3 subtrees
(`p121`, `p122`, `p200`, `p201`; `70,260` leaves) of `klMinTree875_t0`.
-/

@[expose] public section

private theorem chk_klMinTree875_t0_c885 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 16 klMinTree875_t0_c885 = true := rfl

private theorem chk_klMinTree875_t0_c886 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 259 klMinTree875_t0_c886 = true := rfl

private theorem chk_klMinTree875_t0_c887 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 502 klMinTree875_t0_c887 = true := rfl

private theorem chk_klMinTree875_t0_n888 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 16 klMinTree875_t0_n888 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c885 chk_klMinTree875_t0_c886 chk_klMinTree875_t0_c887

private theorem chk_klMinTree875_t0_c889 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 97 klMinTree875_t0_c889 = true := rfl

private theorem chk_klMinTree875_t0_c890 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 340 klMinTree875_t0_c890 = true := rfl

private theorem chk_klMinTree875_t0_c891 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 583 klMinTree875_t0_c891 = true := rfl

private theorem chk_klMinTree875_t0_n892 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 97 klMinTree875_t0_n892 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c889 chk_klMinTree875_t0_c890 chk_klMinTree875_t0_c891

private theorem chk_klMinTree875_t0_c893 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 178 klMinTree875_t0_c893 = true := rfl

private theorem chk_klMinTree875_t0_c894 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 421 klMinTree875_t0_c894 = true := rfl

private theorem chk_klMinTree875_t0_c895 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 664 klMinTree875_t0_c895 = true := rfl

private theorem chk_klMinTree875_t0_n896 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 178 klMinTree875_t0_n896 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c893 chk_klMinTree875_t0_c894 chk_klMinTree875_t0_c895

private theorem chk_klMinTree875_t0_n897 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 16 klMinTree875_t0_n897 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n888 chk_klMinTree875_t0_n892 chk_klMinTree875_t0_n896

private theorem chk_klMinTree875_t0_c898 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 43 klMinTree875_t0_c898 = true := rfl

private theorem chk_klMinTree875_t0_c899 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 286 klMinTree875_t0_c899 = true := rfl

private theorem chk_klMinTree875_t0_c900 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 529 klMinTree875_t0_c900 = true := rfl

private theorem chk_klMinTree875_t0_n901 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 43 klMinTree875_t0_n901 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c898 chk_klMinTree875_t0_c899 chk_klMinTree875_t0_c900

private theorem chk_klMinTree875_t0_c902 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 124 klMinTree875_t0_c902 = true := rfl

private theorem chk_klMinTree875_t0_c903 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 367 klMinTree875_t0_c903 = true := rfl

private theorem chk_klMinTree875_t0_c904 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 610 klMinTree875_t0_c904 = true := rfl

private theorem chk_klMinTree875_t0_n905 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 124 klMinTree875_t0_n905 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c902 chk_klMinTree875_t0_c903 chk_klMinTree875_t0_c904

private theorem chk_klMinTree875_t0_c906 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 205 klMinTree875_t0_c906 = true := rfl

private theorem chk_klMinTree875_t0_c907 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 448 klMinTree875_t0_c907 = true := rfl

private theorem chk_klMinTree875_t0_c908 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 691 klMinTree875_t0_c908 = true := rfl

private theorem chk_klMinTree875_t0_n909 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 205 klMinTree875_t0_n909 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c906 chk_klMinTree875_t0_c907 chk_klMinTree875_t0_c908

private theorem chk_klMinTree875_t0_n910 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 43 klMinTree875_t0_n910 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n901 chk_klMinTree875_t0_n905 chk_klMinTree875_t0_n909

private theorem chk_klMinTree875_t0_c911 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 70 klMinTree875_t0_c911 = true := rfl

private theorem chk_klMinTree875_t0_c912 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 313 klMinTree875_t0_c912 = true := rfl

private theorem chk_klMinTree875_t0_c913 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 556 klMinTree875_t0_c913 = true := rfl

private theorem chk_klMinTree875_t0_n914 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 70 klMinTree875_t0_n914 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c911 chk_klMinTree875_t0_c912 chk_klMinTree875_t0_c913

private theorem chk_klMinTree875_t0_c915 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 151 klMinTree875_t0_c915 = true := rfl

private theorem chk_klMinTree875_t0_c916 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 394 klMinTree875_t0_c916 = true := rfl

private theorem chk_klMinTree875_t0_c917 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1123 klMinTree875_t0_c917 = true := rfl

private theorem chk_klMinTree875_t0_c918 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1852 klMinTree875_t0_c918 = true := rfl

private theorem chk_klMinTree875_t0_n919 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 394 klMinTree875_t0_n919 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c916 chk_klMinTree875_t0_c917 chk_klMinTree875_t0_c918

private theorem chk_klMinTree875_t0_c920 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 637 klMinTree875_t0_c920 = true := rfl

private theorem chk_klMinTree875_t0_n921 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 151 klMinTree875_t0_n921 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c915 chk_klMinTree875_t0_n919 chk_klMinTree875_t0_c920

private theorem chk_klMinTree875_t0_c922 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 232 klMinTree875_t0_c922 = true := rfl

private theorem chk_klMinTree875_t0_c923 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 475 klMinTree875_t0_c923 = true := rfl

private theorem chk_klMinTree875_t0_c924 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 718 klMinTree875_t0_c924 = true := rfl

private theorem chk_klMinTree875_t0_n925 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 232 klMinTree875_t0_n925 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c922 chk_klMinTree875_t0_c923 chk_klMinTree875_t0_c924

private theorem chk_klMinTree875_t0_n926 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 70 klMinTree875_t0_n926 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n914 chk_klMinTree875_t0_n921 chk_klMinTree875_t0_n925

private theorem chk_klMinTree875_t0_p121 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 16 klMinTree875_t0_p121 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n897 chk_klMinTree875_t0_n910 chk_klMinTree875_t0_n926

private theorem chk_klMinTree875_t0_c927 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 25 klMinTree875_t0_c927 = true := rfl

private theorem chk_klMinTree875_t0_c928 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 268 klMinTree875_t0_c928 = true := rfl

private theorem chk_klMinTree875_t0_c929 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 511 klMinTree875_t0_c929 = true := rfl

private theorem chk_klMinTree875_t0_n930 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 25 klMinTree875_t0_n930 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c927 chk_klMinTree875_t0_c928 chk_klMinTree875_t0_c929

private theorem chk_klMinTree875_t0_c931 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 106 klMinTree875_t0_c931 = true := rfl

private theorem chk_klMinTree875_t0_c932 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 349 klMinTree875_t0_c932 = true := rfl

private theorem chk_klMinTree875_t0_c933 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 592 klMinTree875_t0_c933 = true := rfl

private theorem chk_klMinTree875_t0_n934 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 106 klMinTree875_t0_n934 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c931 chk_klMinTree875_t0_c932 chk_klMinTree875_t0_c933

private theorem chk_klMinTree875_t0_c935 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 187 klMinTree875_t0_c935 = true := rfl

private theorem chk_klMinTree875_t0_c936 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 430 klMinTree875_t0_c936 = true := rfl

private theorem chk_klMinTree875_t0_c937 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 673 klMinTree875_t0_c937 = true := rfl

private theorem chk_klMinTree875_t0_n938 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 187 klMinTree875_t0_n938 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c935 chk_klMinTree875_t0_c936 chk_klMinTree875_t0_c937

private theorem chk_klMinTree875_t0_n939 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 25 klMinTree875_t0_n939 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n930 chk_klMinTree875_t0_n934 chk_klMinTree875_t0_n938

private theorem chk_klMinTree875_t0_c940 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 52 klMinTree875_t0_c940 = true := rfl

private theorem chk_klMinTree875_t0_c941 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 295 klMinTree875_t0_c941 = true := rfl

private theorem chk_klMinTree875_t0_c942 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 538 klMinTree875_t0_c942 = true := rfl

private theorem chk_klMinTree875_t0_n943 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 52 klMinTree875_t0_n943 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c940 chk_klMinTree875_t0_c941 chk_klMinTree875_t0_c942

private theorem chk_klMinTree875_t0_c944 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 133 klMinTree875_t0_c944 = true := rfl

private theorem chk_klMinTree875_t0_c945 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 376 klMinTree875_t0_c945 = true := rfl

private theorem chk_klMinTree875_t0_c946 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 619 klMinTree875_t0_c946 = true := rfl

private theorem chk_klMinTree875_t0_n947 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 133 klMinTree875_t0_n947 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c944 chk_klMinTree875_t0_c945 chk_klMinTree875_t0_c946

private theorem chk_klMinTree875_t0_c948 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 214 klMinTree875_t0_c948 = true := rfl

private theorem chk_klMinTree875_t0_c949 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 457 klMinTree875_t0_c949 = true := rfl

private theorem chk_klMinTree875_t0_c950 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 700 klMinTree875_t0_c950 = true := rfl

private theorem chk_klMinTree875_t0_n951 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 214 klMinTree875_t0_n951 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c948 chk_klMinTree875_t0_c949 chk_klMinTree875_t0_c950

private theorem chk_klMinTree875_t0_n952 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 52 klMinTree875_t0_n952 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n943 chk_klMinTree875_t0_n947 chk_klMinTree875_t0_n951

private theorem chk_klMinTree875_t0_c953 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 79 klMinTree875_t0_c953 = true := rfl

private theorem chk_klMinTree875_t0_c954 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 322 klMinTree875_t0_c954 = true := rfl

private theorem chk_klMinTree875_t0_c955 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 565 klMinTree875_t0_c955 = true := rfl

private theorem chk_klMinTree875_t0_n956 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 79 klMinTree875_t0_n956 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c953 chk_klMinTree875_t0_c954 chk_klMinTree875_t0_c955

private theorem chk_klMinTree875_t0_c957 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 160 klMinTree875_t0_c957 = true := rfl

private theorem chk_klMinTree875_t0_c958 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 403 klMinTree875_t0_c958 = true := rfl

private theorem chk_klMinTree875_t0_c959 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 646 klMinTree875_t0_c959 = true := rfl

private theorem chk_klMinTree875_t0_n960 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 160 klMinTree875_t0_n960 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c957 chk_klMinTree875_t0_c958 chk_klMinTree875_t0_c959

private theorem chk_klMinTree875_t0_c961 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 241 klMinTree875_t0_c961 = true := rfl

private theorem chk_klMinTree875_t0_c962 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 484 klMinTree875_t0_c962 = true := rfl

private theorem chk_klMinTree875_t0_c963 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 727 klMinTree875_t0_c963 = true := rfl

private theorem chk_klMinTree875_t0_n964 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 241 klMinTree875_t0_n964 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c961 chk_klMinTree875_t0_c962 chk_klMinTree875_t0_c963

private theorem chk_klMinTree875_t0_n965 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 79 klMinTree875_t0_n965 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n956 chk_klMinTree875_t0_n960 chk_klMinTree875_t0_n964

private theorem chk_klMinTree875_t0_p122 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 25 klMinTree875_t0_p122 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n939 chk_klMinTree875_t0_n952 chk_klMinTree875_t0_n965

private theorem chk_klMinTree875_t0_c966 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 2 klMinTree875_t0_c966 = true := rfl

private theorem chk_klMinTree875_t0_c967 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 245 klMinTree875_t0_c967 = true := rfl

private theorem chk_klMinTree875_t0_c968 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 488 klMinTree875_t0_c968 = true := rfl

private theorem chk_klMinTree875_t0_n969 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 2 klMinTree875_t0_n969 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c966 chk_klMinTree875_t0_c967 chk_klMinTree875_t0_c968

private theorem chk_klMinTree875_t0_c970 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 83 klMinTree875_t0_c970 = true := rfl

private theorem chk_klMinTree875_t0_c971 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 812 klMinTree875_t0_c971 = true := rfl

private theorem chk_klMinTree875_t0_c972 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1541 klMinTree875_t0_c972 = true := rfl

private theorem chk_klMinTree875_t0_n973 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 83 klMinTree875_t0_n973 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c970 chk_klMinTree875_t0_c971 chk_klMinTree875_t0_c972

private theorem chk_klMinTree875_t0_c974 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 326 klMinTree875_t0_c974 = true := rfl

private theorem chk_klMinTree875_t0_c975 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 569 klMinTree875_t0_c975 = true := rfl

private theorem chk_klMinTree875_t0_n976 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 83 klMinTree875_t0_n976 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n973 chk_klMinTree875_t0_c974 chk_klMinTree875_t0_c975

private theorem chk_klMinTree875_t0_c977 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 164 klMinTree875_t0_c977 = true := rfl

private theorem chk_klMinTree875_t0_c978 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 893 klMinTree875_t0_c978 = true := rfl

private theorem chk_klMinTree875_t0_c979 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1622 klMinTree875_t0_c979 = true := rfl

private theorem chk_klMinTree875_t0_n980 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 164 klMinTree875_t0_n980 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c977 chk_klMinTree875_t0_c978 chk_klMinTree875_t0_c979

private theorem chk_klMinTree875_t0_c981 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 407 klMinTree875_t0_c981 = true := rfl

private theorem chk_klMinTree875_t0_c982 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 650 klMinTree875_t0_c982 = true := rfl

private theorem chk_klMinTree875_t0_n983 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 164 klMinTree875_t0_n983 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n980 chk_klMinTree875_t0_c981 chk_klMinTree875_t0_c982

private theorem chk_klMinTree875_t0_n984 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 2 klMinTree875_t0_n984 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n969 chk_klMinTree875_t0_n976 chk_klMinTree875_t0_n983

private theorem chk_klMinTree875_t0_c985 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 29 klMinTree875_t0_c985 = true := rfl

private theorem chk_klMinTree875_t0_c986 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 758 klMinTree875_t0_c986 = true := rfl

private theorem chk_klMinTree875_t0_c987 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1487 klMinTree875_t0_c987 = true := rfl

private theorem chk_klMinTree875_t0_n988 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 29 klMinTree875_t0_n988 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c985 chk_klMinTree875_t0_c986 chk_klMinTree875_t0_c987

private theorem chk_klMinTree875_t0_c989 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 272 klMinTree875_t0_c989 = true := rfl

private theorem chk_klMinTree875_t0_c990 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1001 klMinTree875_t0_c990 = true := rfl

private theorem chk_klMinTree875_t0_c991 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1730 klMinTree875_t0_c991 = true := rfl

private theorem chk_klMinTree875_t0_n992 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 272 klMinTree875_t0_n992 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c989 chk_klMinTree875_t0_c990 chk_klMinTree875_t0_c991

private theorem chk_klMinTree875_t0_c993 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 515 klMinTree875_t0_c993 = true := rfl

private theorem chk_klMinTree875_t0_c994 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1244 klMinTree875_t0_c994 = true := rfl

private theorem chk_klMinTree875_t0_c995 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1973 klMinTree875_t0_c995 = true := rfl

private theorem chk_klMinTree875_t0_n996 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 515 klMinTree875_t0_n996 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c993 chk_klMinTree875_t0_c994 chk_klMinTree875_t0_c995

private theorem chk_klMinTree875_t0_n997 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 29 klMinTree875_t0_n997 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n988 chk_klMinTree875_t0_n992 chk_klMinTree875_t0_n996

private theorem chk_klMinTree875_t0_c998 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 110 klMinTree875_t0_c998 = true := rfl

private theorem chk_klMinTree875_t0_c999 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 839 klMinTree875_t0_c999 = true := rfl

private theorem chk_klMinTree875_t0_c1000 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1568 klMinTree875_t0_c1000 = true := rfl

private theorem chk_klMinTree875_t0_n1001 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 110 klMinTree875_t0_n1001 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c998 chk_klMinTree875_t0_c999 chk_klMinTree875_t0_c1000

private theorem chk_klMinTree875_t0_c1002 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 353 klMinTree875_t0_c1002 = true := rfl

private theorem chk_klMinTree875_t0_c1003 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 596 klMinTree875_t0_c1003 = true := rfl

private theorem chk_klMinTree875_t0_c1004 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1325 klMinTree875_t0_c1004 = true := rfl

private theorem chk_klMinTree875_t0_c1005 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 2054 klMinTree875_t0_c1005 = true := rfl

private theorem chk_klMinTree875_t0_n1006 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 596 klMinTree875_t0_n1006 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1003 chk_klMinTree875_t0_c1004 chk_klMinTree875_t0_c1005

private theorem chk_klMinTree875_t0_n1007 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 110 klMinTree875_t0_n1007 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1001 chk_klMinTree875_t0_c1002 chk_klMinTree875_t0_n1006

private theorem chk_klMinTree875_t0_c1008 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 191 klMinTree875_t0_c1008 = true := rfl

private theorem chk_klMinTree875_t0_c1009 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 434 klMinTree875_t0_c1009 = true := rfl

private theorem chk_klMinTree875_t0_c1010 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 677 klMinTree875_t0_c1010 = true := rfl

private theorem chk_klMinTree875_t0_c1011 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1406 klMinTree875_t0_c1011 = true := rfl

private theorem chk_klMinTree875_t0_c1012 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 2135 klMinTree875_t0_c1012 = true := rfl

private theorem chk_klMinTree875_t0_n1013 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 677 klMinTree875_t0_n1013 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1010 chk_klMinTree875_t0_c1011 chk_klMinTree875_t0_c1012

private theorem chk_klMinTree875_t0_n1014 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 191 klMinTree875_t0_n1014 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1008 chk_klMinTree875_t0_c1009 chk_klMinTree875_t0_n1013

private theorem chk_klMinTree875_t0_n1015 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 29 klMinTree875_t0_n1015 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n997 chk_klMinTree875_t0_n1007 chk_klMinTree875_t0_n1014

private theorem chk_klMinTree875_t0_c1016 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 56 klMinTree875_t0_c1016 = true := rfl

private theorem chk_klMinTree875_t0_c1017 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 785 klMinTree875_t0_c1017 = true := rfl

private theorem chk_klMinTree875_t0_c1018 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1514 klMinTree875_t0_c1018 = true := rfl

private theorem chk_klMinTree875_t0_n1019 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 56 klMinTree875_t0_n1019 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1016 chk_klMinTree875_t0_c1017 chk_klMinTree875_t0_c1018

private theorem chk_klMinTree875_t0_c1020 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 299 klMinTree875_t0_c1020 = true := rfl

private theorem chk_klMinTree875_t0_c1021 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1028 klMinTree875_t0_c1021 = true := rfl

private theorem chk_klMinTree875_t0_c1022 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1757 klMinTree875_t0_c1022 = true := rfl

private theorem chk_klMinTree875_t0_n1023 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 299 klMinTree875_t0_n1023 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1020 chk_klMinTree875_t0_c1021 chk_klMinTree875_t0_c1022

private theorem chk_klMinTree875_t0_c1024 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 542 klMinTree875_t0_c1024 = true := rfl

private theorem chk_klMinTree875_t0_n1025 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 56 klMinTree875_t0_n1025 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1019 chk_klMinTree875_t0_n1023 chk_klMinTree875_t0_c1024

private theorem chk_klMinTree875_t0_c1026 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 137 klMinTree875_t0_c1026 = true := rfl

private theorem chk_klMinTree875_t0_c1027 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 866 klMinTree875_t0_c1027 = true := rfl

private theorem chk_klMinTree875_t0_c1028 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1595 klMinTree875_t0_c1028 = true := rfl

private theorem chk_klMinTree875_t0_n1029 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 137 klMinTree875_t0_n1029 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1026 chk_klMinTree875_t0_c1027 chk_klMinTree875_t0_c1028

private theorem chk_klMinTree875_t0_c1030 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 380 klMinTree875_t0_c1030 = true := rfl

private theorem chk_klMinTree875_t0_c1031 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1109 klMinTree875_t0_c1031 = true := rfl

private theorem chk_klMinTree875_t0_c1032 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1838 klMinTree875_t0_c1032 = true := rfl

private theorem chk_klMinTree875_t0_n1033 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 380 klMinTree875_t0_n1033 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1030 chk_klMinTree875_t0_c1031 chk_klMinTree875_t0_c1032

private theorem chk_klMinTree875_t0_c1034 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 623 klMinTree875_t0_c1034 = true := rfl

private theorem chk_klMinTree875_t0_n1035 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 137 klMinTree875_t0_n1035 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1029 chk_klMinTree875_t0_n1033 chk_klMinTree875_t0_c1034

private theorem chk_klMinTree875_t0_c1036 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 218 klMinTree875_t0_c1036 = true := rfl

private theorem chk_klMinTree875_t0_c1037 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 947 klMinTree875_t0_c1037 = true := rfl

private theorem chk_klMinTree875_t0_c1038 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1676 klMinTree875_t0_c1038 = true := rfl

private theorem chk_klMinTree875_t0_n1039 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 218 klMinTree875_t0_n1039 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1036 chk_klMinTree875_t0_c1037 chk_klMinTree875_t0_c1038

private theorem chk_klMinTree875_t0_c1040 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 461 klMinTree875_t0_c1040 = true := rfl

private theorem chk_klMinTree875_t0_c1041 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1190 klMinTree875_t0_c1041 = true := rfl

private theorem chk_klMinTree875_t0_c1042 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1919 klMinTree875_t0_c1042 = true := rfl

private theorem chk_klMinTree875_t0_n1043 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 461 klMinTree875_t0_n1043 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1040 chk_klMinTree875_t0_c1041 chk_klMinTree875_t0_c1042

private theorem chk_klMinTree875_t0_c1044 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 704 klMinTree875_t0_c1044 = true := rfl

private theorem chk_klMinTree875_t0_n1045 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 218 klMinTree875_t0_n1045 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1039 chk_klMinTree875_t0_n1043 chk_klMinTree875_t0_c1044

private theorem chk_klMinTree875_t0_n1046 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 56 klMinTree875_t0_n1046 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1025 chk_klMinTree875_t0_n1035 chk_klMinTree875_t0_n1045

private theorem chk_klMinTree875_t0_p200 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 2 klMinTree875_t0_p200 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n984 chk_klMinTree875_t0_n1015 chk_klMinTree875_t0_n1046

private theorem chk_klMinTree875_t0_c1047 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 11 klMinTree875_t0_c1047 = true := rfl

private theorem chk_klMinTree875_t0_c1048 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 740 klMinTree875_t0_c1048 = true := rfl

private theorem chk_klMinTree875_t0_c1049 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1469 klMinTree875_t0_c1049 = true := rfl

private theorem chk_klMinTree875_t0_n1050 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 11 klMinTree875_t0_n1050 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1047 chk_klMinTree875_t0_c1048 chk_klMinTree875_t0_c1049

private theorem chk_klMinTree875_t0_c1051 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 254 klMinTree875_t0_c1051 = true := rfl

private theorem chk_klMinTree875_t0_c1052 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 497 klMinTree875_t0_c1052 = true := rfl

private theorem chk_klMinTree875_t0_n1053 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 11 klMinTree875_t0_n1053 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1050 chk_klMinTree875_t0_c1051 chk_klMinTree875_t0_c1052

private theorem chk_klMinTree875_t0_c1054 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 92 klMinTree875_t0_c1054 = true := rfl

private theorem chk_klMinTree875_t0_c1055 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 335 klMinTree875_t0_c1055 = true := rfl

private theorem chk_klMinTree875_t0_c1056 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1064 klMinTree875_t0_c1056 = true := rfl

private theorem chk_klMinTree875_t0_c1057 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1793 klMinTree875_t0_c1057 = true := rfl

private theorem chk_klMinTree875_t0_n1058 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 335 klMinTree875_t0_n1058 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1055 chk_klMinTree875_t0_c1056 chk_klMinTree875_t0_c1057

private theorem chk_klMinTree875_t0_c1059 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 578 klMinTree875_t0_c1059 = true := rfl

private theorem chk_klMinTree875_t0_c1060 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1307 klMinTree875_t0_c1060 = true := rfl

private theorem chk_klMinTree875_t0_c1061 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 2036 klMinTree875_t0_c1061 = true := rfl

private theorem chk_klMinTree875_t0_n1062 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 578 klMinTree875_t0_n1062 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1059 chk_klMinTree875_t0_c1060 chk_klMinTree875_t0_c1061

private theorem chk_klMinTree875_t0_n1063 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 92 klMinTree875_t0_n1063 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1054 chk_klMinTree875_t0_n1058 chk_klMinTree875_t0_n1062

private theorem chk_klMinTree875_t0_c1064 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 173 klMinTree875_t0_c1064 = true := rfl

private theorem chk_klMinTree875_t0_c1065 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 902 klMinTree875_t0_c1065 = true := rfl

private theorem chk_klMinTree875_t0_c1066 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1631 klMinTree875_t0_c1066 = true := rfl

private theorem chk_klMinTree875_t0_n1067 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 173 klMinTree875_t0_n1067 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1064 chk_klMinTree875_t0_c1065 chk_klMinTree875_t0_c1066

private theorem chk_klMinTree875_t0_c1068 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 416 klMinTree875_t0_c1068 = true := rfl

private theorem chk_klMinTree875_t0_c1069 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 659 klMinTree875_t0_c1069 = true := rfl

private theorem chk_klMinTree875_t0_c1070 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1388 klMinTree875_t0_c1070 = true := rfl

private theorem chk_klMinTree875_t0_c1071 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 2117 klMinTree875_t0_c1071 = true := rfl

private theorem chk_klMinTree875_t0_n1072 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 659 klMinTree875_t0_n1072 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1069 chk_klMinTree875_t0_c1070 chk_klMinTree875_t0_c1071

private theorem chk_klMinTree875_t0_n1073 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 173 klMinTree875_t0_n1073 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1067 chk_klMinTree875_t0_c1068 chk_klMinTree875_t0_n1072

private theorem chk_klMinTree875_t0_n1074 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 11 klMinTree875_t0_n1074 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1053 chk_klMinTree875_t0_n1063 chk_klMinTree875_t0_n1073

private theorem chk_klMinTree875_t0_c1075 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 38 klMinTree875_t0_c1075 = true := rfl

private theorem chk_klMinTree875_t0_c1076 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 767 klMinTree875_t0_c1076 = true := rfl

private theorem chk_klMinTree875_t0_c1077 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1496 klMinTree875_t0_c1077 = true := rfl

private theorem chk_klMinTree875_t0_n1078 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 38 klMinTree875_t0_n1078 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1075 chk_klMinTree875_t0_c1076 chk_klMinTree875_t0_c1077

private theorem chk_klMinTree875_t0_c1079 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 281 klMinTree875_t0_c1079 = true := rfl

private theorem chk_klMinTree875_t0_c1080 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1010 klMinTree875_t0_c1080 = true := rfl

private theorem chk_klMinTree875_t0_c1081 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1739 klMinTree875_t0_c1081 = true := rfl

private theorem chk_klMinTree875_t0_n1082 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 281 klMinTree875_t0_n1082 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1079 chk_klMinTree875_t0_c1080 chk_klMinTree875_t0_c1081

private theorem chk_klMinTree875_t0_c1083 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 524 klMinTree875_t0_c1083 = true := rfl

private theorem chk_klMinTree875_t0_c1084 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1253 klMinTree875_t0_c1084 = true := rfl

private theorem chk_klMinTree875_t0_c1085 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1982 klMinTree875_t0_c1085 = true := rfl

private theorem chk_klMinTree875_t0_n1086 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 524 klMinTree875_t0_n1086 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1083 chk_klMinTree875_t0_c1084 chk_klMinTree875_t0_c1085

private theorem chk_klMinTree875_t0_n1087 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 38 klMinTree875_t0_n1087 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1078 chk_klMinTree875_t0_n1082 chk_klMinTree875_t0_n1086

private theorem chk_klMinTree875_t0_c1088 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 119 klMinTree875_t0_c1088 = true := rfl

private theorem chk_klMinTree875_t0_c1089 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 848 klMinTree875_t0_c1089 = true := rfl

private theorem chk_klMinTree875_t0_c1090 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1577 klMinTree875_t0_c1090 = true := rfl

private theorem chk_klMinTree875_t0_n1091 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 119 klMinTree875_t0_n1091 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1088 chk_klMinTree875_t0_c1089 chk_klMinTree875_t0_c1090

private theorem chk_klMinTree875_t0_c1092 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 362 klMinTree875_t0_c1092 = true := rfl

private theorem chk_klMinTree875_t0_c1093 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 605 klMinTree875_t0_c1093 = true := rfl

private theorem chk_klMinTree875_t0_c1094 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1334 klMinTree875_t0_c1094 = true := rfl

private theorem chk_klMinTree875_t0_c1095 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 2063 klMinTree875_t0_c1095 = true := rfl

private theorem chk_klMinTree875_t0_n1096 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 605 klMinTree875_t0_n1096 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1093 chk_klMinTree875_t0_c1094 chk_klMinTree875_t0_c1095

private theorem chk_klMinTree875_t0_n1097 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 119 klMinTree875_t0_n1097 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1091 chk_klMinTree875_t0_c1092 chk_klMinTree875_t0_n1096

private theorem chk_klMinTree875_t0_c1098 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 200 klMinTree875_t0_c1098 = true := rfl

private theorem chk_klMinTree875_t0_c1099 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 929 klMinTree875_t0_c1099 = true := rfl

private theorem chk_klMinTree875_t0_c1100 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1658 klMinTree875_t0_c1100 = true := rfl

private theorem chk_klMinTree875_t0_n1101 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 200 klMinTree875_t0_n1101 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1098 chk_klMinTree875_t0_c1099 chk_klMinTree875_t0_c1100

private theorem chk_klMinTree875_t0_c1102 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 443 klMinTree875_t0_c1102 = true := rfl

private theorem chk_klMinTree875_t0_c1103 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1172 klMinTree875_t0_c1103 = true := rfl

private theorem chk_klMinTree875_t0_c1104 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1901 klMinTree875_t0_c1104 = true := rfl

private theorem chk_klMinTree875_t0_n1105 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 443 klMinTree875_t0_n1105 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1102 chk_klMinTree875_t0_c1103 chk_klMinTree875_t0_c1104

private theorem chk_klMinTree875_t0_c1106 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 686 klMinTree875_t0_c1106 = true := rfl

private theorem chk_klMinTree875_t0_c1107 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1415 klMinTree875_t0_c1107 = true := rfl

private theorem chk_klMinTree875_t0_c1108 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 2144 klMinTree875_t0_c1108 = true := rfl

private theorem chk_klMinTree875_t0_n1109 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 686 klMinTree875_t0_n1109 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1106 chk_klMinTree875_t0_c1107 chk_klMinTree875_t0_c1108

private theorem chk_klMinTree875_t0_n1110 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 200 klMinTree875_t0_n1110 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1101 chk_klMinTree875_t0_n1105 chk_klMinTree875_t0_n1109

private theorem chk_klMinTree875_t0_n1111 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 38 klMinTree875_t0_n1111 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1087 chk_klMinTree875_t0_n1097 chk_klMinTree875_t0_n1110

private theorem chk_klMinTree875_t0_c1112 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 65 klMinTree875_t0_c1112 = true := rfl

private theorem chk_klMinTree875_t0_c1113 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 794 klMinTree875_t0_c1113 = true := rfl

private theorem chk_klMinTree875_t0_c1114 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1523 klMinTree875_t0_c1114 = true := rfl

private theorem chk_klMinTree875_t0_n1115 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 65 klMinTree875_t0_n1115 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1112 chk_klMinTree875_t0_c1113 chk_klMinTree875_t0_c1114

private theorem chk_klMinTree875_t0_c1116 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 308 klMinTree875_t0_c1116 = true := rfl

private theorem chk_klMinTree875_t0_c1117 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1037 klMinTree875_t0_c1117 = true := rfl

private theorem chk_klMinTree875_t0_c1118 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1766 klMinTree875_t0_c1118 = true := rfl

private theorem chk_klMinTree875_t0_n1119 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 308 klMinTree875_t0_n1119 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1116 chk_klMinTree875_t0_c1117 chk_klMinTree875_t0_c1118

private theorem chk_klMinTree875_t0_c1120 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 551 klMinTree875_t0_c1120 = true := rfl

private theorem chk_klMinTree875_t0_n1121 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 65 klMinTree875_t0_n1121 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1115 chk_klMinTree875_t0_n1119 chk_klMinTree875_t0_c1120

private theorem chk_klMinTree875_t0_c1122 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 146 klMinTree875_t0_c1122 = true := rfl

private theorem chk_klMinTree875_t0_c1123 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 875 klMinTree875_t0_c1123 = true := rfl

private theorem chk_klMinTree875_t0_c1124 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1604 klMinTree875_t0_c1124 = true := rfl

private theorem chk_klMinTree875_t0_n1125 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 146 klMinTree875_t0_n1125 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1122 chk_klMinTree875_t0_c1123 chk_klMinTree875_t0_c1124

private theorem chk_klMinTree875_t0_c1126 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 389 klMinTree875_t0_c1126 = true := rfl

private theorem chk_klMinTree875_t0_c1127 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1118 klMinTree875_t0_c1127 = true := rfl

private theorem chk_klMinTree875_t0_c1128 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1847 klMinTree875_t0_c1128 = true := rfl

private theorem chk_klMinTree875_t0_n1129 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 389 klMinTree875_t0_n1129 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1126 chk_klMinTree875_t0_c1127 chk_klMinTree875_t0_c1128

private theorem chk_klMinTree875_t0_c1130 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 632 klMinTree875_t0_c1130 = true := rfl

private theorem chk_klMinTree875_t0_n1131 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 146 klMinTree875_t0_n1131 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1125 chk_klMinTree875_t0_n1129 chk_klMinTree875_t0_c1130

private theorem chk_klMinTree875_t0_c1132 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 227 klMinTree875_t0_c1132 = true := rfl

private theorem chk_klMinTree875_t0_c1133 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 470 klMinTree875_t0_c1133 = true := rfl

private theorem chk_klMinTree875_t0_c1134 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1199 klMinTree875_t0_c1134 = true := rfl

private theorem chk_klMinTree875_t0_c1135 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1928 klMinTree875_t0_c1135 = true := rfl

private theorem chk_klMinTree875_t0_n1136 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 470 klMinTree875_t0_n1136 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1133 chk_klMinTree875_t0_c1134 chk_klMinTree875_t0_c1135

private theorem chk_klMinTree875_t0_c1137 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 713 klMinTree875_t0_c1137 = true := rfl

private theorem chk_klMinTree875_t0_n1138 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 227 klMinTree875_t0_n1138 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1132 chk_klMinTree875_t0_n1136 chk_klMinTree875_t0_c1137

private theorem chk_klMinTree875_t0_n1139 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 65 klMinTree875_t0_n1139 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1121 chk_klMinTree875_t0_n1131 chk_klMinTree875_t0_n1138

private theorem chk_klMinTree875_t0_p201 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 11 klMinTree875_t0_p201 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1074 chk_klMinTree875_t0_n1111 chk_klMinTree875_t0_n1139

/-- Verified `klMinCheckSub0` certificate shard `ZeroE` (`70,260` leaves). -/
theorem klMinTree875_checkZeroE :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 16 klMinTree875_t0_p121 = true ∧
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 25 klMinTree875_t0_p122 = true ∧
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 2 klMinTree875_t0_p200 = true ∧
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 11 klMinTree875_t0_p201 = true :=
  ⟨chk_klMinTree875_t0_p121, chk_klMinTree875_t0_p122, chk_klMinTree875_t0_p200, chk_klMinTree875_t0_p201⟩

end
