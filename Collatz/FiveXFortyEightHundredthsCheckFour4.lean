module

public import Collatz.FiveXFortyEightHundredthsTreeZero
public import Collatz.FiveXFortyEightHundredthsTreeOne
public import Collatz.FiveXFortyEightHundredthsTreeThree
public import Collatz.FiveXFortyEightHundredthsTreeFour

/-! # `5x + 1` `0.480` Check Shard `t4_c4` (75,417 leaves) -/

@[expose] public section

private theorem chk_kl5Tree480_t4_b4_c3 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 4 3125 kl5Tree480_t4_b4_c3 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c4 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 629 3125 kl5Tree480_t4_b4_c4 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c5 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1254 3125 kl5Tree480_t4_b4_c5 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c6 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1879 3125 kl5Tree480_t4_b4_c6 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c7 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2504 3125 kl5Tree480_t4_b4_c7 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n2 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 4 625 kl5Tree480_t4_b4_n2 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c3 chk_kl5Tree480_t4_b4_c4 chk_kl5Tree480_t4_b4_c5 chk_kl5Tree480_t4_b4_c6 chk_kl5Tree480_t4_b4_c7
private theorem chk_kl5Tree480_t4_b4_c9 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 129 3125 kl5Tree480_t4_b4_c9 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c10 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 754 3125 kl5Tree480_t4_b4_c10 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c11 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1379 3125 kl5Tree480_t4_b4_c11 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c12 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2004 3125 kl5Tree480_t4_b4_c12 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c13 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2629 3125 kl5Tree480_t4_b4_c13 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n8 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 129 625 kl5Tree480_t4_b4_n8 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c9 chk_kl5Tree480_t4_b4_c10 chk_kl5Tree480_t4_b4_c11 chk_kl5Tree480_t4_b4_c12 chk_kl5Tree480_t4_b4_c13
private theorem chk_kl5Tree480_t4_b4_c15 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 254 3125 kl5Tree480_t4_b4_c15 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c16 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 879 3125 kl5Tree480_t4_b4_c16 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c17 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1504 3125 kl5Tree480_t4_b4_c17 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c18 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2129 3125 kl5Tree480_t4_b4_c18 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c19 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2754 3125 kl5Tree480_t4_b4_c19 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n14 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 254 625 kl5Tree480_t4_b4_n14 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c15 chk_kl5Tree480_t4_b4_c16 chk_kl5Tree480_t4_b4_c17 chk_kl5Tree480_t4_b4_c18 chk_kl5Tree480_t4_b4_c19
private theorem chk_kl5Tree480_t4_b4_c21 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 379 3125 kl5Tree480_t4_b4_c21 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c22 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1004 3125 kl5Tree480_t4_b4_c22 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c23 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1629 3125 kl5Tree480_t4_b4_c23 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c24 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2254 3125 kl5Tree480_t4_b4_c24 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c25 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2879 3125 kl5Tree480_t4_b4_c25 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n20 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 379 625 kl5Tree480_t4_b4_n20 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c21 chk_kl5Tree480_t4_b4_c22 chk_kl5Tree480_t4_b4_c23 chk_kl5Tree480_t4_b4_c24 chk_kl5Tree480_t4_b4_c25
private theorem chk_kl5Tree480_t4_b4_c27 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 504 3125 kl5Tree480_t4_b4_c27 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c28 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1129 3125 kl5Tree480_t4_b4_c28 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c29 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1754 3125 kl5Tree480_t4_b4_c29 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c30 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2379 3125 kl5Tree480_t4_b4_c30 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c31 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3004 3125 kl5Tree480_t4_b4_c31 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n26 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 504 625 kl5Tree480_t4_b4_n26 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c27 chk_kl5Tree480_t4_b4_c28 chk_kl5Tree480_t4_b4_c29 chk_kl5Tree480_t4_b4_c30 chk_kl5Tree480_t4_b4_c31
private theorem chk_kl5Tree480_t4_b4_n1 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 4 125 kl5Tree480_t4_b4_n1 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_n2 chk_kl5Tree480_t4_b4_n8 chk_kl5Tree480_t4_b4_n14 chk_kl5Tree480_t4_b4_n20 chk_kl5Tree480_t4_b4_n26
private theorem chk_kl5Tree480_t4_b4_c34 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 29 3125 kl5Tree480_t4_b4_c34 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c35 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 654 3125 kl5Tree480_t4_b4_c35 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c36 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1279 3125 kl5Tree480_t4_b4_c36 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c37 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1904 3125 kl5Tree480_t4_b4_c37 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c38 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2529 3125 kl5Tree480_t4_b4_c38 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n33 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 29 625 kl5Tree480_t4_b4_n33 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c34 chk_kl5Tree480_t4_b4_c35 chk_kl5Tree480_t4_b4_c36 chk_kl5Tree480_t4_b4_c37 chk_kl5Tree480_t4_b4_c38
private theorem chk_kl5Tree480_t4_b4_c40 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 154 3125 kl5Tree480_t4_b4_c40 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c41 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 779 3125 kl5Tree480_t4_b4_c41 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c42 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1404 3125 kl5Tree480_t4_b4_c42 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c43 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2029 3125 kl5Tree480_t4_b4_c43 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c44 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2654 3125 kl5Tree480_t4_b4_c44 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n39 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 154 625 kl5Tree480_t4_b4_n39 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c40 chk_kl5Tree480_t4_b4_c41 chk_kl5Tree480_t4_b4_c42 chk_kl5Tree480_t4_b4_c43 chk_kl5Tree480_t4_b4_c44
private theorem chk_kl5Tree480_t4_b4_c46 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 279 3125 kl5Tree480_t4_b4_c46 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c47 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 904 3125 kl5Tree480_t4_b4_c47 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c48 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1529 3125 kl5Tree480_t4_b4_c48 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c49 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2154 3125 kl5Tree480_t4_b4_c49 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c50 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2779 3125 kl5Tree480_t4_b4_c50 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n45 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 279 625 kl5Tree480_t4_b4_n45 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c46 chk_kl5Tree480_t4_b4_c47 chk_kl5Tree480_t4_b4_c48 chk_kl5Tree480_t4_b4_c49 chk_kl5Tree480_t4_b4_c50
private theorem chk_kl5Tree480_t4_b4_c52 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 404 3125 kl5Tree480_t4_b4_c52 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c53 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1029 3125 kl5Tree480_t4_b4_c53 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c54 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1654 3125 kl5Tree480_t4_b4_c54 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c55 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2279 3125 kl5Tree480_t4_b4_c55 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c56 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2904 3125 kl5Tree480_t4_b4_c56 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n51 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 404 625 kl5Tree480_t4_b4_n51 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c52 chk_kl5Tree480_t4_b4_c53 chk_kl5Tree480_t4_b4_c54 chk_kl5Tree480_t4_b4_c55 chk_kl5Tree480_t4_b4_c56
private theorem chk_kl5Tree480_t4_b4_c58 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 529 3125 kl5Tree480_t4_b4_c58 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c59 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1154 3125 kl5Tree480_t4_b4_c59 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c60 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1779 3125 kl5Tree480_t4_b4_c60 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c61 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2404 3125 kl5Tree480_t4_b4_c61 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c62 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3029 3125 kl5Tree480_t4_b4_c62 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n57 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 529 625 kl5Tree480_t4_b4_n57 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c58 chk_kl5Tree480_t4_b4_c59 chk_kl5Tree480_t4_b4_c60 chk_kl5Tree480_t4_b4_c61 chk_kl5Tree480_t4_b4_c62
private theorem chk_kl5Tree480_t4_b4_n32 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 29 125 kl5Tree480_t4_b4_n32 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_n33 chk_kl5Tree480_t4_b4_n39 chk_kl5Tree480_t4_b4_n45 chk_kl5Tree480_t4_b4_n51 chk_kl5Tree480_t4_b4_n57
private theorem chk_kl5Tree480_t4_b4_c65 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 54 3125 kl5Tree480_t4_b4_c65 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c66 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 679 3125 kl5Tree480_t4_b4_c66 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c67 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1304 3125 kl5Tree480_t4_b4_c67 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c68 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1929 3125 kl5Tree480_t4_b4_c68 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c69 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2554 3125 kl5Tree480_t4_b4_c69 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n64 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 54 625 kl5Tree480_t4_b4_n64 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c65 chk_kl5Tree480_t4_b4_c66 chk_kl5Tree480_t4_b4_c67 chk_kl5Tree480_t4_b4_c68 chk_kl5Tree480_t4_b4_c69
private theorem chk_kl5Tree480_t4_b4_c71 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 179 3125 kl5Tree480_t4_b4_c71 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c72 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 804 3125 kl5Tree480_t4_b4_c72 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c73 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1429 3125 kl5Tree480_t4_b4_c73 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c74 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2054 3125 kl5Tree480_t4_b4_c74 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c75 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2679 3125 kl5Tree480_t4_b4_c75 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n70 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 179 625 kl5Tree480_t4_b4_n70 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c71 chk_kl5Tree480_t4_b4_c72 chk_kl5Tree480_t4_b4_c73 chk_kl5Tree480_t4_b4_c74 chk_kl5Tree480_t4_b4_c75
private theorem chk_kl5Tree480_t4_b4_c77 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 304 3125 kl5Tree480_t4_b4_c77 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c78 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 929 3125 kl5Tree480_t4_b4_c78 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c79 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1554 3125 kl5Tree480_t4_b4_c79 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c80 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2179 3125 kl5Tree480_t4_b4_c80 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c81 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2804 3125 kl5Tree480_t4_b4_c81 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n76 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 304 625 kl5Tree480_t4_b4_n76 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c77 chk_kl5Tree480_t4_b4_c78 chk_kl5Tree480_t4_b4_c79 chk_kl5Tree480_t4_b4_c80 chk_kl5Tree480_t4_b4_c81
private theorem chk_kl5Tree480_t4_b4_c83 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 429 3125 kl5Tree480_t4_b4_c83 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c84 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1054 3125 kl5Tree480_t4_b4_c84 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c85 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1679 3125 kl5Tree480_t4_b4_c85 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c86 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2304 3125 kl5Tree480_t4_b4_c86 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c87 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2929 3125 kl5Tree480_t4_b4_c87 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n82 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 429 625 kl5Tree480_t4_b4_n82 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c83 chk_kl5Tree480_t4_b4_c84 chk_kl5Tree480_t4_b4_c85 chk_kl5Tree480_t4_b4_c86 chk_kl5Tree480_t4_b4_c87
private theorem chk_kl5Tree480_t4_b4_c89 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 554 3125 kl5Tree480_t4_b4_c89 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c90 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1179 3125 kl5Tree480_t4_b4_c90 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c91 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1804 3125 kl5Tree480_t4_b4_c91 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c92 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2429 3125 kl5Tree480_t4_b4_c92 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c93 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3054 3125 kl5Tree480_t4_b4_c93 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n88 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 554 625 kl5Tree480_t4_b4_n88 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c89 chk_kl5Tree480_t4_b4_c90 chk_kl5Tree480_t4_b4_c91 chk_kl5Tree480_t4_b4_c92 chk_kl5Tree480_t4_b4_c93
private theorem chk_kl5Tree480_t4_b4_n63 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 54 125 kl5Tree480_t4_b4_n63 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_n64 chk_kl5Tree480_t4_b4_n70 chk_kl5Tree480_t4_b4_n76 chk_kl5Tree480_t4_b4_n82 chk_kl5Tree480_t4_b4_n88
private theorem chk_kl5Tree480_t4_b4_c96 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 79 3125 kl5Tree480_t4_b4_c96 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c97 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 704 3125 kl5Tree480_t4_b4_c97 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c98 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1329 3125 kl5Tree480_t4_b4_c98 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c99 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1954 3125 kl5Tree480_t4_b4_c99 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c100 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2579 3125 kl5Tree480_t4_b4_c100 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n95 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 79 625 kl5Tree480_t4_b4_n95 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c96 chk_kl5Tree480_t4_b4_c97 chk_kl5Tree480_t4_b4_c98 chk_kl5Tree480_t4_b4_c99 chk_kl5Tree480_t4_b4_c100
private theorem chk_kl5Tree480_t4_b4_c102 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 204 3125 kl5Tree480_t4_b4_c102 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c103 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 829 3125 kl5Tree480_t4_b4_c103 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c104 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1454 3125 kl5Tree480_t4_b4_c104 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c105 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2079 3125 kl5Tree480_t4_b4_c105 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c106 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2704 3125 kl5Tree480_t4_b4_c106 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n101 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 204 625 kl5Tree480_t4_b4_n101 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c102 chk_kl5Tree480_t4_b4_c103 chk_kl5Tree480_t4_b4_c104 chk_kl5Tree480_t4_b4_c105 chk_kl5Tree480_t4_b4_c106
private theorem chk_kl5Tree480_t4_b4_c108 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 329 3125 kl5Tree480_t4_b4_c108 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c109 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 954 3125 kl5Tree480_t4_b4_c109 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c110 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1579 3125 kl5Tree480_t4_b4_c110 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c111 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2204 3125 kl5Tree480_t4_b4_c111 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c112 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2829 3125 kl5Tree480_t4_b4_c112 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n107 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 329 625 kl5Tree480_t4_b4_n107 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c108 chk_kl5Tree480_t4_b4_c109 chk_kl5Tree480_t4_b4_c110 chk_kl5Tree480_t4_b4_c111 chk_kl5Tree480_t4_b4_c112
private theorem chk_kl5Tree480_t4_b4_c114 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 454 3125 kl5Tree480_t4_b4_c114 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c115 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1079 3125 kl5Tree480_t4_b4_c115 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c116 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1704 3125 kl5Tree480_t4_b4_c116 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c117 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2329 3125 kl5Tree480_t4_b4_c117 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c118 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2954 3125 kl5Tree480_t4_b4_c118 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n113 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 454 625 kl5Tree480_t4_b4_n113 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c114 chk_kl5Tree480_t4_b4_c115 chk_kl5Tree480_t4_b4_c116 chk_kl5Tree480_t4_b4_c117 chk_kl5Tree480_t4_b4_c118
private theorem chk_kl5Tree480_t4_b4_c120 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 579 3125 kl5Tree480_t4_b4_c120 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c121 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1204 3125 kl5Tree480_t4_b4_c121 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c122 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1829 3125 kl5Tree480_t4_b4_c122 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c123 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2454 3125 kl5Tree480_t4_b4_c123 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c124 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3079 3125 kl5Tree480_t4_b4_c124 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n119 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 579 625 kl5Tree480_t4_b4_n119 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c120 chk_kl5Tree480_t4_b4_c121 chk_kl5Tree480_t4_b4_c122 chk_kl5Tree480_t4_b4_c123 chk_kl5Tree480_t4_b4_c124
private theorem chk_kl5Tree480_t4_b4_n94 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 79 125 kl5Tree480_t4_b4_n94 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_n95 chk_kl5Tree480_t4_b4_n101 chk_kl5Tree480_t4_b4_n107 chk_kl5Tree480_t4_b4_n113 chk_kl5Tree480_t4_b4_n119
private theorem chk_kl5Tree480_t4_b4_c127 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 104 3125 kl5Tree480_t4_b4_c127 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c128 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 729 3125 kl5Tree480_t4_b4_c128 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c129 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1354 3125 kl5Tree480_t4_b4_c129 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c130 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1979 3125 kl5Tree480_t4_b4_c130 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c131 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2604 3125 kl5Tree480_t4_b4_c131 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n126 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 104 625 kl5Tree480_t4_b4_n126 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c127 chk_kl5Tree480_t4_b4_c128 chk_kl5Tree480_t4_b4_c129 chk_kl5Tree480_t4_b4_c130 chk_kl5Tree480_t4_b4_c131
private theorem chk_kl5Tree480_t4_b4_c133 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 229 3125 kl5Tree480_t4_b4_c133 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c134 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 854 3125 kl5Tree480_t4_b4_c134 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c135 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1479 3125 kl5Tree480_t4_b4_c135 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c136 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2104 3125 kl5Tree480_t4_b4_c136 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c137 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2729 3125 kl5Tree480_t4_b4_c137 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n132 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 229 625 kl5Tree480_t4_b4_n132 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c133 chk_kl5Tree480_t4_b4_c134 chk_kl5Tree480_t4_b4_c135 chk_kl5Tree480_t4_b4_c136 chk_kl5Tree480_t4_b4_c137
private theorem chk_kl5Tree480_t4_b4_c139 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 354 3125 kl5Tree480_t4_b4_c139 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c140 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 979 3125 kl5Tree480_t4_b4_c140 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c141 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1604 3125 kl5Tree480_t4_b4_c141 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c142 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2229 3125 kl5Tree480_t4_b4_c142 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c143 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2854 3125 kl5Tree480_t4_b4_c143 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n138 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 354 625 kl5Tree480_t4_b4_n138 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c139 chk_kl5Tree480_t4_b4_c140 chk_kl5Tree480_t4_b4_c141 chk_kl5Tree480_t4_b4_c142 chk_kl5Tree480_t4_b4_c143
private theorem chk_kl5Tree480_t4_b4_c145 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 479 3125 kl5Tree480_t4_b4_c145 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c146 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1104 3125 kl5Tree480_t4_b4_c146 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c147 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1729 3125 kl5Tree480_t4_b4_c147 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c148 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2354 3125 kl5Tree480_t4_b4_c148 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c149 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2979 3125 kl5Tree480_t4_b4_c149 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n144 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 479 625 kl5Tree480_t4_b4_n144 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c145 chk_kl5Tree480_t4_b4_c146 chk_kl5Tree480_t4_b4_c147 chk_kl5Tree480_t4_b4_c148 chk_kl5Tree480_t4_b4_c149
private theorem chk_kl5Tree480_t4_b4_c151 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 604 3125 kl5Tree480_t4_b4_c151 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c152 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1229 3125 kl5Tree480_t4_b4_c152 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c153 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1854 3125 kl5Tree480_t4_b4_c153 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c154 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2479 3125 kl5Tree480_t4_b4_c154 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c155 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3104 3125 kl5Tree480_t4_b4_c155 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n150 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 604 625 kl5Tree480_t4_b4_n150 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c151 chk_kl5Tree480_t4_b4_c152 chk_kl5Tree480_t4_b4_c153 chk_kl5Tree480_t4_b4_c154 chk_kl5Tree480_t4_b4_c155
private theorem chk_kl5Tree480_t4_b4_n125 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 104 125 kl5Tree480_t4_b4_n125 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_n126 chk_kl5Tree480_t4_b4_n132 chk_kl5Tree480_t4_b4_n138 chk_kl5Tree480_t4_b4_n144 chk_kl5Tree480_t4_b4_n150
private theorem chk_kl5Tree480_t4_b4_n0 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 2 4 25 kl5Tree480_t4_b4_n0 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_n1 chk_kl5Tree480_t4_b4_n32 chk_kl5Tree480_t4_b4_n63 chk_kl5Tree480_t4_b4_n94 chk_kl5Tree480_t4_b4_n125
private theorem chk_kl5Tree480_t4_b4_c159 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 9 3125 kl5Tree480_t4_b4_c159 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c160 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 634 3125 kl5Tree480_t4_b4_c160 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c161 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1259 3125 kl5Tree480_t4_b4_c161 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c162 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1884 3125 kl5Tree480_t4_b4_c162 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c163 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2509 3125 kl5Tree480_t4_b4_c163 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n158 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 9 625 kl5Tree480_t4_b4_n158 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c159 chk_kl5Tree480_t4_b4_c160 chk_kl5Tree480_t4_b4_c161 chk_kl5Tree480_t4_b4_c162 chk_kl5Tree480_t4_b4_c163
private theorem chk_kl5Tree480_t4_b4_c165 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 134 3125 kl5Tree480_t4_b4_c165 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c166 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 759 3125 kl5Tree480_t4_b4_c166 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c167 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1384 3125 kl5Tree480_t4_b4_c167 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c168 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2009 3125 kl5Tree480_t4_b4_c168 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c169 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2634 3125 kl5Tree480_t4_b4_c169 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n164 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 134 625 kl5Tree480_t4_b4_n164 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c165 chk_kl5Tree480_t4_b4_c166 chk_kl5Tree480_t4_b4_c167 chk_kl5Tree480_t4_b4_c168 chk_kl5Tree480_t4_b4_c169
private theorem chk_kl5Tree480_t4_b4_c171 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 259 3125 kl5Tree480_t4_b4_c171 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c172 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 884 3125 kl5Tree480_t4_b4_c172 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c173 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1509 3125 kl5Tree480_t4_b4_c173 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c174 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2134 3125 kl5Tree480_t4_b4_c174 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c175 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2759 3125 kl5Tree480_t4_b4_c175 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n170 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 259 625 kl5Tree480_t4_b4_n170 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c171 chk_kl5Tree480_t4_b4_c172 chk_kl5Tree480_t4_b4_c173 chk_kl5Tree480_t4_b4_c174 chk_kl5Tree480_t4_b4_c175
private theorem chk_kl5Tree480_t4_b4_c177 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 384 3125 kl5Tree480_t4_b4_c177 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c178 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1009 3125 kl5Tree480_t4_b4_c178 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c179 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1634 3125 kl5Tree480_t4_b4_c179 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c180 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2259 3125 kl5Tree480_t4_b4_c180 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c181 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2884 3125 kl5Tree480_t4_b4_c181 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n176 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 384 625 kl5Tree480_t4_b4_n176 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c177 chk_kl5Tree480_t4_b4_c178 chk_kl5Tree480_t4_b4_c179 chk_kl5Tree480_t4_b4_c180 chk_kl5Tree480_t4_b4_c181
private theorem chk_kl5Tree480_t4_b4_c183 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 509 3125 kl5Tree480_t4_b4_c183 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c184 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1134 3125 kl5Tree480_t4_b4_c184 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c185 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1759 3125 kl5Tree480_t4_b4_c185 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c186 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2384 3125 kl5Tree480_t4_b4_c186 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c187 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3009 3125 kl5Tree480_t4_b4_c187 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n182 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 509 625 kl5Tree480_t4_b4_n182 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c183 chk_kl5Tree480_t4_b4_c184 chk_kl5Tree480_t4_b4_c185 chk_kl5Tree480_t4_b4_c186 chk_kl5Tree480_t4_b4_c187
private theorem chk_kl5Tree480_t4_b4_n157 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 9 125 kl5Tree480_t4_b4_n157 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_n158 chk_kl5Tree480_t4_b4_n164 chk_kl5Tree480_t4_b4_n170 chk_kl5Tree480_t4_b4_n176 chk_kl5Tree480_t4_b4_n182
private theorem chk_kl5Tree480_t4_b4_c190 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 34 3125 kl5Tree480_t4_b4_c190 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c191 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 659 3125 kl5Tree480_t4_b4_c191 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c192 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1284 3125 kl5Tree480_t4_b4_c192 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c193 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1909 3125 kl5Tree480_t4_b4_c193 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c194 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2534 3125 kl5Tree480_t4_b4_c194 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n189 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 34 625 kl5Tree480_t4_b4_n189 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c190 chk_kl5Tree480_t4_b4_c191 chk_kl5Tree480_t4_b4_c192 chk_kl5Tree480_t4_b4_c193 chk_kl5Tree480_t4_b4_c194
private theorem chk_kl5Tree480_t4_b4_c196 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 159 3125 kl5Tree480_t4_b4_c196 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c197 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 784 3125 kl5Tree480_t4_b4_c197 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c198 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1409 3125 kl5Tree480_t4_b4_c198 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c199 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2034 3125 kl5Tree480_t4_b4_c199 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c200 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2659 3125 kl5Tree480_t4_b4_c200 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n195 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 159 625 kl5Tree480_t4_b4_n195 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c196 chk_kl5Tree480_t4_b4_c197 chk_kl5Tree480_t4_b4_c198 chk_kl5Tree480_t4_b4_c199 chk_kl5Tree480_t4_b4_c200
private theorem chk_kl5Tree480_t4_b4_c202 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 284 3125 kl5Tree480_t4_b4_c202 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c203 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 909 3125 kl5Tree480_t4_b4_c203 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c204 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1534 3125 kl5Tree480_t4_b4_c204 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c205 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2159 3125 kl5Tree480_t4_b4_c205 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c206 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2784 3125 kl5Tree480_t4_b4_c206 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n201 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 284 625 kl5Tree480_t4_b4_n201 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c202 chk_kl5Tree480_t4_b4_c203 chk_kl5Tree480_t4_b4_c204 chk_kl5Tree480_t4_b4_c205 chk_kl5Tree480_t4_b4_c206
private theorem chk_kl5Tree480_t4_b4_c208 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 409 3125 kl5Tree480_t4_b4_c208 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c209 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1034 3125 kl5Tree480_t4_b4_c209 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c210 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1659 3125 kl5Tree480_t4_b4_c210 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c211 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2284 3125 kl5Tree480_t4_b4_c211 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c212 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2909 3125 kl5Tree480_t4_b4_c212 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n207 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 409 625 kl5Tree480_t4_b4_n207 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c208 chk_kl5Tree480_t4_b4_c209 chk_kl5Tree480_t4_b4_c210 chk_kl5Tree480_t4_b4_c211 chk_kl5Tree480_t4_b4_c212
private theorem chk_kl5Tree480_t4_b4_c214 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 534 3125 kl5Tree480_t4_b4_c214 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c215 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1159 3125 kl5Tree480_t4_b4_c215 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c216 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1784 3125 kl5Tree480_t4_b4_c216 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c217 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2409 3125 kl5Tree480_t4_b4_c217 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c218 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3034 3125 kl5Tree480_t4_b4_c218 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n213 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 534 625 kl5Tree480_t4_b4_n213 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c214 chk_kl5Tree480_t4_b4_c215 chk_kl5Tree480_t4_b4_c216 chk_kl5Tree480_t4_b4_c217 chk_kl5Tree480_t4_b4_c218
private theorem chk_kl5Tree480_t4_b4_n188 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 34 125 kl5Tree480_t4_b4_n188 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_n189 chk_kl5Tree480_t4_b4_n195 chk_kl5Tree480_t4_b4_n201 chk_kl5Tree480_t4_b4_n207 chk_kl5Tree480_t4_b4_n213
private theorem chk_kl5Tree480_t4_b4_c221 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 59 3125 kl5Tree480_t4_b4_c221 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c222 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 684 3125 kl5Tree480_t4_b4_c222 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c223 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1309 3125 kl5Tree480_t4_b4_c223 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c224 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1934 3125 kl5Tree480_t4_b4_c224 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c225 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2559 3125 kl5Tree480_t4_b4_c225 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n220 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 59 625 kl5Tree480_t4_b4_n220 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c221 chk_kl5Tree480_t4_b4_c222 chk_kl5Tree480_t4_b4_c223 chk_kl5Tree480_t4_b4_c224 chk_kl5Tree480_t4_b4_c225
private theorem chk_kl5Tree480_t4_b4_c227 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 184 3125 kl5Tree480_t4_b4_c227 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c228 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 809 3125 kl5Tree480_t4_b4_c228 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c229 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1434 3125 kl5Tree480_t4_b4_c229 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c230 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2059 3125 kl5Tree480_t4_b4_c230 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c231 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2684 3125 kl5Tree480_t4_b4_c231 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n226 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 184 625 kl5Tree480_t4_b4_n226 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c227 chk_kl5Tree480_t4_b4_c228 chk_kl5Tree480_t4_b4_c229 chk_kl5Tree480_t4_b4_c230 chk_kl5Tree480_t4_b4_c231
private theorem chk_kl5Tree480_t4_b4_c233 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 309 3125 kl5Tree480_t4_b4_c233 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c234 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 934 3125 kl5Tree480_t4_b4_c234 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c235 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1559 3125 kl5Tree480_t4_b4_c235 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c236 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2184 3125 kl5Tree480_t4_b4_c236 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c237 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2809 3125 kl5Tree480_t4_b4_c237 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n232 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 309 625 kl5Tree480_t4_b4_n232 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c233 chk_kl5Tree480_t4_b4_c234 chk_kl5Tree480_t4_b4_c235 chk_kl5Tree480_t4_b4_c236 chk_kl5Tree480_t4_b4_c237
private theorem chk_kl5Tree480_t4_b4_c239 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 434 3125 kl5Tree480_t4_b4_c239 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c240 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1059 3125 kl5Tree480_t4_b4_c240 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c241 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1684 3125 kl5Tree480_t4_b4_c241 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c242 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2309 3125 kl5Tree480_t4_b4_c242 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c243 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2934 3125 kl5Tree480_t4_b4_c243 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n238 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 434 625 kl5Tree480_t4_b4_n238 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c239 chk_kl5Tree480_t4_b4_c240 chk_kl5Tree480_t4_b4_c241 chk_kl5Tree480_t4_b4_c242 chk_kl5Tree480_t4_b4_c243
private theorem chk_kl5Tree480_t4_b4_c245 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 559 3125 kl5Tree480_t4_b4_c245 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c246 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1184 3125 kl5Tree480_t4_b4_c246 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c247 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1809 3125 kl5Tree480_t4_b4_c247 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c248 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2434 3125 kl5Tree480_t4_b4_c248 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c249 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3059 3125 kl5Tree480_t4_b4_c249 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n244 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 559 625 kl5Tree480_t4_b4_n244 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c245 chk_kl5Tree480_t4_b4_c246 chk_kl5Tree480_t4_b4_c247 chk_kl5Tree480_t4_b4_c248 chk_kl5Tree480_t4_b4_c249
private theorem chk_kl5Tree480_t4_b4_n219 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 59 125 kl5Tree480_t4_b4_n219 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_n220 chk_kl5Tree480_t4_b4_n226 chk_kl5Tree480_t4_b4_n232 chk_kl5Tree480_t4_b4_n238 chk_kl5Tree480_t4_b4_n244
private theorem chk_kl5Tree480_t4_b4_c252 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 84 3125 kl5Tree480_t4_b4_c252 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c253 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 709 3125 kl5Tree480_t4_b4_c253 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c254 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1334 3125 kl5Tree480_t4_b4_c254 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c255 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1959 3125 kl5Tree480_t4_b4_c255 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c256 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2584 3125 kl5Tree480_t4_b4_c256 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n251 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 84 625 kl5Tree480_t4_b4_n251 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c252 chk_kl5Tree480_t4_b4_c253 chk_kl5Tree480_t4_b4_c254 chk_kl5Tree480_t4_b4_c255 chk_kl5Tree480_t4_b4_c256
private theorem chk_kl5Tree480_t4_b4_c258 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 209 3125 kl5Tree480_t4_b4_c258 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c259 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 834 3125 kl5Tree480_t4_b4_c259 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c260 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1459 3125 kl5Tree480_t4_b4_c260 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c261 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2084 3125 kl5Tree480_t4_b4_c261 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c262 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2709 3125 kl5Tree480_t4_b4_c262 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n257 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 209 625 kl5Tree480_t4_b4_n257 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c258 chk_kl5Tree480_t4_b4_c259 chk_kl5Tree480_t4_b4_c260 chk_kl5Tree480_t4_b4_c261 chk_kl5Tree480_t4_b4_c262
private theorem chk_kl5Tree480_t4_b4_c264 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 334 3125 kl5Tree480_t4_b4_c264 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c265 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 959 3125 kl5Tree480_t4_b4_c265 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c266 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1584 3125 kl5Tree480_t4_b4_c266 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c267 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2209 3125 kl5Tree480_t4_b4_c267 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c268 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2834 3125 kl5Tree480_t4_b4_c268 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n263 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 334 625 kl5Tree480_t4_b4_n263 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c264 chk_kl5Tree480_t4_b4_c265 chk_kl5Tree480_t4_b4_c266 chk_kl5Tree480_t4_b4_c267 chk_kl5Tree480_t4_b4_c268
private theorem chk_kl5Tree480_t4_b4_c270 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 459 3125 kl5Tree480_t4_b4_c270 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c271 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1084 3125 kl5Tree480_t4_b4_c271 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c272 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1709 3125 kl5Tree480_t4_b4_c272 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c273 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2334 3125 kl5Tree480_t4_b4_c273 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c274 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2959 3125 kl5Tree480_t4_b4_c274 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n269 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 459 625 kl5Tree480_t4_b4_n269 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c270 chk_kl5Tree480_t4_b4_c271 chk_kl5Tree480_t4_b4_c272 chk_kl5Tree480_t4_b4_c273 chk_kl5Tree480_t4_b4_c274
private theorem chk_kl5Tree480_t4_b4_c276 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 584 3125 kl5Tree480_t4_b4_c276 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c277 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1209 3125 kl5Tree480_t4_b4_c277 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c278 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1834 3125 kl5Tree480_t4_b4_c278 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c279 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2459 3125 kl5Tree480_t4_b4_c279 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c280 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3084 3125 kl5Tree480_t4_b4_c280 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n275 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 584 625 kl5Tree480_t4_b4_n275 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c276 chk_kl5Tree480_t4_b4_c277 chk_kl5Tree480_t4_b4_c278 chk_kl5Tree480_t4_b4_c279 chk_kl5Tree480_t4_b4_c280
private theorem chk_kl5Tree480_t4_b4_n250 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 84 125 kl5Tree480_t4_b4_n250 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_n251 chk_kl5Tree480_t4_b4_n257 chk_kl5Tree480_t4_b4_n263 chk_kl5Tree480_t4_b4_n269 chk_kl5Tree480_t4_b4_n275
private theorem chk_kl5Tree480_t4_b4_c283 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 109 3125 kl5Tree480_t4_b4_c283 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c284 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 734 3125 kl5Tree480_t4_b4_c284 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c285 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1359 3125 kl5Tree480_t4_b4_c285 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c286 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1984 3125 kl5Tree480_t4_b4_c286 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c287 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2609 3125 kl5Tree480_t4_b4_c287 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n282 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 109 625 kl5Tree480_t4_b4_n282 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c283 chk_kl5Tree480_t4_b4_c284 chk_kl5Tree480_t4_b4_c285 chk_kl5Tree480_t4_b4_c286 chk_kl5Tree480_t4_b4_c287
private theorem chk_kl5Tree480_t4_b4_c289 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 234 3125 kl5Tree480_t4_b4_c289 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c290 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 859 3125 kl5Tree480_t4_b4_c290 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c291 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1484 3125 kl5Tree480_t4_b4_c291 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c292 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2109 3125 kl5Tree480_t4_b4_c292 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c293 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2734 3125 kl5Tree480_t4_b4_c293 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n288 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 234 625 kl5Tree480_t4_b4_n288 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c289 chk_kl5Tree480_t4_b4_c290 chk_kl5Tree480_t4_b4_c291 chk_kl5Tree480_t4_b4_c292 chk_kl5Tree480_t4_b4_c293
private theorem chk_kl5Tree480_t4_b4_c295 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 359 3125 kl5Tree480_t4_b4_c295 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c296 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 984 3125 kl5Tree480_t4_b4_c296 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c297 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1609 3125 kl5Tree480_t4_b4_c297 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c298 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2234 3125 kl5Tree480_t4_b4_c298 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c299 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2859 3125 kl5Tree480_t4_b4_c299 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n294 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 359 625 kl5Tree480_t4_b4_n294 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c295 chk_kl5Tree480_t4_b4_c296 chk_kl5Tree480_t4_b4_c297 chk_kl5Tree480_t4_b4_c298 chk_kl5Tree480_t4_b4_c299
private theorem chk_kl5Tree480_t4_b4_c301 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 484 3125 kl5Tree480_t4_b4_c301 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c302 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1109 3125 kl5Tree480_t4_b4_c302 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c303 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1734 3125 kl5Tree480_t4_b4_c303 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c304 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2359 3125 kl5Tree480_t4_b4_c304 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c305 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2984 3125 kl5Tree480_t4_b4_c305 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n300 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 484 625 kl5Tree480_t4_b4_n300 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c301 chk_kl5Tree480_t4_b4_c302 chk_kl5Tree480_t4_b4_c303 chk_kl5Tree480_t4_b4_c304 chk_kl5Tree480_t4_b4_c305
private theorem chk_kl5Tree480_t4_b4_c307 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 609 3125 kl5Tree480_t4_b4_c307 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c308 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1234 3125 kl5Tree480_t4_b4_c308 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c309 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1859 3125 kl5Tree480_t4_b4_c309 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c310 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2484 3125 kl5Tree480_t4_b4_c310 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c311 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3109 3125 kl5Tree480_t4_b4_c311 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n306 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 609 625 kl5Tree480_t4_b4_n306 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c307 chk_kl5Tree480_t4_b4_c308 chk_kl5Tree480_t4_b4_c309 chk_kl5Tree480_t4_b4_c310 chk_kl5Tree480_t4_b4_c311
private theorem chk_kl5Tree480_t4_b4_n281 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 109 125 kl5Tree480_t4_b4_n281 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_n282 chk_kl5Tree480_t4_b4_n288 chk_kl5Tree480_t4_b4_n294 chk_kl5Tree480_t4_b4_n300 chk_kl5Tree480_t4_b4_n306
private theorem chk_kl5Tree480_t4_b4_n156 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 2 9 25 kl5Tree480_t4_b4_n156 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_n157 chk_kl5Tree480_t4_b4_n188 chk_kl5Tree480_t4_b4_n219 chk_kl5Tree480_t4_b4_n250 chk_kl5Tree480_t4_b4_n281
private theorem chk_kl5Tree480_t4_b4_c315 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 14 3125 kl5Tree480_t4_b4_c315 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c316 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 639 3125 kl5Tree480_t4_b4_c316 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c317 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1264 3125 kl5Tree480_t4_b4_c317 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c318 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1889 3125 kl5Tree480_t4_b4_c318 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c319 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2514 3125 kl5Tree480_t4_b4_c319 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n314 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 14 625 kl5Tree480_t4_b4_n314 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c315 chk_kl5Tree480_t4_b4_c316 chk_kl5Tree480_t4_b4_c317 chk_kl5Tree480_t4_b4_c318 chk_kl5Tree480_t4_b4_c319
private theorem chk_kl5Tree480_t4_b4_c321 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 139 3125 kl5Tree480_t4_b4_c321 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c322 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 764 3125 kl5Tree480_t4_b4_c322 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c323 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1389 3125 kl5Tree480_t4_b4_c323 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c324 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2014 3125 kl5Tree480_t4_b4_c324 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c325 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2639 3125 kl5Tree480_t4_b4_c325 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n320 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 139 625 kl5Tree480_t4_b4_n320 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c321 chk_kl5Tree480_t4_b4_c322 chk_kl5Tree480_t4_b4_c323 chk_kl5Tree480_t4_b4_c324 chk_kl5Tree480_t4_b4_c325
private theorem chk_kl5Tree480_t4_b4_c327 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 264 3125 kl5Tree480_t4_b4_c327 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c328 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 889 3125 kl5Tree480_t4_b4_c328 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c329 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1514 3125 kl5Tree480_t4_b4_c329 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c330 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2139 3125 kl5Tree480_t4_b4_c330 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c331 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2764 3125 kl5Tree480_t4_b4_c331 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n326 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 264 625 kl5Tree480_t4_b4_n326 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c327 chk_kl5Tree480_t4_b4_c328 chk_kl5Tree480_t4_b4_c329 chk_kl5Tree480_t4_b4_c330 chk_kl5Tree480_t4_b4_c331
private theorem chk_kl5Tree480_t4_b4_c333 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 389 3125 kl5Tree480_t4_b4_c333 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c334 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1014 3125 kl5Tree480_t4_b4_c334 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c335 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1639 3125 kl5Tree480_t4_b4_c335 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c336 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2264 3125 kl5Tree480_t4_b4_c336 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c337 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2889 3125 kl5Tree480_t4_b4_c337 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n332 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 389 625 kl5Tree480_t4_b4_n332 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c333 chk_kl5Tree480_t4_b4_c334 chk_kl5Tree480_t4_b4_c335 chk_kl5Tree480_t4_b4_c336 chk_kl5Tree480_t4_b4_c337
private theorem chk_kl5Tree480_t4_b4_c339 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 514 3125 kl5Tree480_t4_b4_c339 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c340 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1139 3125 kl5Tree480_t4_b4_c340 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c341 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1764 3125 kl5Tree480_t4_b4_c341 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c342 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2389 3125 kl5Tree480_t4_b4_c342 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c343 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3014 3125 kl5Tree480_t4_b4_c343 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n338 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 514 625 kl5Tree480_t4_b4_n338 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c339 chk_kl5Tree480_t4_b4_c340 chk_kl5Tree480_t4_b4_c341 chk_kl5Tree480_t4_b4_c342 chk_kl5Tree480_t4_b4_c343
private theorem chk_kl5Tree480_t4_b4_n313 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 14 125 kl5Tree480_t4_b4_n313 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_n314 chk_kl5Tree480_t4_b4_n320 chk_kl5Tree480_t4_b4_n326 chk_kl5Tree480_t4_b4_n332 chk_kl5Tree480_t4_b4_n338
private theorem chk_kl5Tree480_t4_b4_c346 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 39 3125 kl5Tree480_t4_b4_c346 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c347 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 664 3125 kl5Tree480_t4_b4_c347 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c348 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1289 3125 kl5Tree480_t4_b4_c348 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c349 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1914 3125 kl5Tree480_t4_b4_c349 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c350 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2539 3125 kl5Tree480_t4_b4_c350 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n345 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 39 625 kl5Tree480_t4_b4_n345 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c346 chk_kl5Tree480_t4_b4_c347 chk_kl5Tree480_t4_b4_c348 chk_kl5Tree480_t4_b4_c349 chk_kl5Tree480_t4_b4_c350
private theorem chk_kl5Tree480_t4_b4_c352 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 164 3125 kl5Tree480_t4_b4_c352 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c353 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 789 3125 kl5Tree480_t4_b4_c353 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c354 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1414 3125 kl5Tree480_t4_b4_c354 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c355 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2039 3125 kl5Tree480_t4_b4_c355 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c356 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2664 3125 kl5Tree480_t4_b4_c356 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n351 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 164 625 kl5Tree480_t4_b4_n351 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c352 chk_kl5Tree480_t4_b4_c353 chk_kl5Tree480_t4_b4_c354 chk_kl5Tree480_t4_b4_c355 chk_kl5Tree480_t4_b4_c356
private theorem chk_kl5Tree480_t4_b4_c358 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 289 3125 kl5Tree480_t4_b4_c358 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c359 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 914 3125 kl5Tree480_t4_b4_c359 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c360 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1539 3125 kl5Tree480_t4_b4_c360 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c361 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2164 3125 kl5Tree480_t4_b4_c361 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c362 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2789 3125 kl5Tree480_t4_b4_c362 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n357 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 289 625 kl5Tree480_t4_b4_n357 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c358 chk_kl5Tree480_t4_b4_c359 chk_kl5Tree480_t4_b4_c360 chk_kl5Tree480_t4_b4_c361 chk_kl5Tree480_t4_b4_c362
private theorem chk_kl5Tree480_t4_b4_c364 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 414 3125 kl5Tree480_t4_b4_c364 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c365 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1039 3125 kl5Tree480_t4_b4_c365 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c366 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1664 3125 kl5Tree480_t4_b4_c366 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c367 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2289 3125 kl5Tree480_t4_b4_c367 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c368 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2914 3125 kl5Tree480_t4_b4_c368 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n363 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 414 625 kl5Tree480_t4_b4_n363 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c364 chk_kl5Tree480_t4_b4_c365 chk_kl5Tree480_t4_b4_c366 chk_kl5Tree480_t4_b4_c367 chk_kl5Tree480_t4_b4_c368
private theorem chk_kl5Tree480_t4_b4_c370 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 539 3125 kl5Tree480_t4_b4_c370 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c371 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1164 3125 kl5Tree480_t4_b4_c371 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c372 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1789 3125 kl5Tree480_t4_b4_c372 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c373 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2414 3125 kl5Tree480_t4_b4_c373 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c374 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3039 3125 kl5Tree480_t4_b4_c374 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n369 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 539 625 kl5Tree480_t4_b4_n369 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c370 chk_kl5Tree480_t4_b4_c371 chk_kl5Tree480_t4_b4_c372 chk_kl5Tree480_t4_b4_c373 chk_kl5Tree480_t4_b4_c374
private theorem chk_kl5Tree480_t4_b4_n344 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 39 125 kl5Tree480_t4_b4_n344 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_n345 chk_kl5Tree480_t4_b4_n351 chk_kl5Tree480_t4_b4_n357 chk_kl5Tree480_t4_b4_n363 chk_kl5Tree480_t4_b4_n369
private theorem chk_kl5Tree480_t4_b4_c377 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 64 3125 kl5Tree480_t4_b4_c377 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c378 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 689 3125 kl5Tree480_t4_b4_c378 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c379 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1314 3125 kl5Tree480_t4_b4_c379 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c380 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1939 3125 kl5Tree480_t4_b4_c380 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c381 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2564 3125 kl5Tree480_t4_b4_c381 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n376 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 64 625 kl5Tree480_t4_b4_n376 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c377 chk_kl5Tree480_t4_b4_c378 chk_kl5Tree480_t4_b4_c379 chk_kl5Tree480_t4_b4_c380 chk_kl5Tree480_t4_b4_c381
private theorem chk_kl5Tree480_t4_b4_c383 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 189 3125 kl5Tree480_t4_b4_c383 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c384 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 814 3125 kl5Tree480_t4_b4_c384 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c385 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1439 3125 kl5Tree480_t4_b4_c385 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c386 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2064 3125 kl5Tree480_t4_b4_c386 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c387 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2689 3125 kl5Tree480_t4_b4_c387 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n382 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 189 625 kl5Tree480_t4_b4_n382 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c383 chk_kl5Tree480_t4_b4_c384 chk_kl5Tree480_t4_b4_c385 chk_kl5Tree480_t4_b4_c386 chk_kl5Tree480_t4_b4_c387
private theorem chk_kl5Tree480_t4_b4_c389 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 314 3125 kl5Tree480_t4_b4_c389 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c390 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 939 3125 kl5Tree480_t4_b4_c390 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c391 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1564 3125 kl5Tree480_t4_b4_c391 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c392 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2189 3125 kl5Tree480_t4_b4_c392 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c393 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2814 3125 kl5Tree480_t4_b4_c393 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n388 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 314 625 kl5Tree480_t4_b4_n388 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c389 chk_kl5Tree480_t4_b4_c390 chk_kl5Tree480_t4_b4_c391 chk_kl5Tree480_t4_b4_c392 chk_kl5Tree480_t4_b4_c393
private theorem chk_kl5Tree480_t4_b4_c395 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 439 3125 kl5Tree480_t4_b4_c395 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c396 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1064 3125 kl5Tree480_t4_b4_c396 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c397 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1689 3125 kl5Tree480_t4_b4_c397 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c398 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2314 3125 kl5Tree480_t4_b4_c398 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c399 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2939 3125 kl5Tree480_t4_b4_c399 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n394 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 439 625 kl5Tree480_t4_b4_n394 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c395 chk_kl5Tree480_t4_b4_c396 chk_kl5Tree480_t4_b4_c397 chk_kl5Tree480_t4_b4_c398 chk_kl5Tree480_t4_b4_c399
private theorem chk_kl5Tree480_t4_b4_c401 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 564 3125 kl5Tree480_t4_b4_c401 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c402 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1189 3125 kl5Tree480_t4_b4_c402 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c403 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1814 3125 kl5Tree480_t4_b4_c403 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c404 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2439 3125 kl5Tree480_t4_b4_c404 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c405 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3064 3125 kl5Tree480_t4_b4_c405 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n400 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 564 625 kl5Tree480_t4_b4_n400 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c401 chk_kl5Tree480_t4_b4_c402 chk_kl5Tree480_t4_b4_c403 chk_kl5Tree480_t4_b4_c404 chk_kl5Tree480_t4_b4_c405
private theorem chk_kl5Tree480_t4_b4_n375 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 64 125 kl5Tree480_t4_b4_n375 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_n376 chk_kl5Tree480_t4_b4_n382 chk_kl5Tree480_t4_b4_n388 chk_kl5Tree480_t4_b4_n394 chk_kl5Tree480_t4_b4_n400
private theorem chk_kl5Tree480_t4_b4_c408 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 89 3125 kl5Tree480_t4_b4_c408 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c409 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 714 3125 kl5Tree480_t4_b4_c409 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c410 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1339 3125 kl5Tree480_t4_b4_c410 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c411 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1964 3125 kl5Tree480_t4_b4_c411 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c412 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2589 3125 kl5Tree480_t4_b4_c412 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n407 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 89 625 kl5Tree480_t4_b4_n407 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c408 chk_kl5Tree480_t4_b4_c409 chk_kl5Tree480_t4_b4_c410 chk_kl5Tree480_t4_b4_c411 chk_kl5Tree480_t4_b4_c412
private theorem chk_kl5Tree480_t4_b4_c414 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 214 3125 kl5Tree480_t4_b4_c414 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c415 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 839 3125 kl5Tree480_t4_b4_c415 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c416 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1464 3125 kl5Tree480_t4_b4_c416 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c417 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2089 3125 kl5Tree480_t4_b4_c417 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c418 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2714 3125 kl5Tree480_t4_b4_c418 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n413 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 214 625 kl5Tree480_t4_b4_n413 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c414 chk_kl5Tree480_t4_b4_c415 chk_kl5Tree480_t4_b4_c416 chk_kl5Tree480_t4_b4_c417 chk_kl5Tree480_t4_b4_c418
private theorem chk_kl5Tree480_t4_b4_c420 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 339 3125 kl5Tree480_t4_b4_c420 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c421 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 964 3125 kl5Tree480_t4_b4_c421 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c422 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1589 3125 kl5Tree480_t4_b4_c422 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c423 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2214 3125 kl5Tree480_t4_b4_c423 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c424 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2839 3125 kl5Tree480_t4_b4_c424 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n419 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 339 625 kl5Tree480_t4_b4_n419 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c420 chk_kl5Tree480_t4_b4_c421 chk_kl5Tree480_t4_b4_c422 chk_kl5Tree480_t4_b4_c423 chk_kl5Tree480_t4_b4_c424
private theorem chk_kl5Tree480_t4_b4_c426 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 464 3125 kl5Tree480_t4_b4_c426 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c427 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1089 3125 kl5Tree480_t4_b4_c427 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c428 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1714 3125 kl5Tree480_t4_b4_c428 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c429 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2339 3125 kl5Tree480_t4_b4_c429 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c430 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2964 3125 kl5Tree480_t4_b4_c430 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n425 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 464 625 kl5Tree480_t4_b4_n425 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c426 chk_kl5Tree480_t4_b4_c427 chk_kl5Tree480_t4_b4_c428 chk_kl5Tree480_t4_b4_c429 chk_kl5Tree480_t4_b4_c430
private theorem chk_kl5Tree480_t4_b4_c432 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 589 3125 kl5Tree480_t4_b4_c432 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c433 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1214 3125 kl5Tree480_t4_b4_c433 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c434 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1839 3125 kl5Tree480_t4_b4_c434 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c435 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2464 3125 kl5Tree480_t4_b4_c435 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c436 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3089 3125 kl5Tree480_t4_b4_c436 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n431 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 589 625 kl5Tree480_t4_b4_n431 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c432 chk_kl5Tree480_t4_b4_c433 chk_kl5Tree480_t4_b4_c434 chk_kl5Tree480_t4_b4_c435 chk_kl5Tree480_t4_b4_c436
private theorem chk_kl5Tree480_t4_b4_n406 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 89 125 kl5Tree480_t4_b4_n406 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_n407 chk_kl5Tree480_t4_b4_n413 chk_kl5Tree480_t4_b4_n419 chk_kl5Tree480_t4_b4_n425 chk_kl5Tree480_t4_b4_n431
private theorem chk_kl5Tree480_t4_b4_c439 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 114 3125 kl5Tree480_t4_b4_c439 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c440 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 739 3125 kl5Tree480_t4_b4_c440 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c441 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1364 3125 kl5Tree480_t4_b4_c441 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c442 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1989 3125 kl5Tree480_t4_b4_c442 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c443 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2614 3125 kl5Tree480_t4_b4_c443 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n438 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 114 625 kl5Tree480_t4_b4_n438 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c439 chk_kl5Tree480_t4_b4_c440 chk_kl5Tree480_t4_b4_c441 chk_kl5Tree480_t4_b4_c442 chk_kl5Tree480_t4_b4_c443
private theorem chk_kl5Tree480_t4_b4_c445 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 239 3125 kl5Tree480_t4_b4_c445 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c446 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 864 3125 kl5Tree480_t4_b4_c446 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c447 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1489 3125 kl5Tree480_t4_b4_c447 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c448 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2114 3125 kl5Tree480_t4_b4_c448 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c449 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2739 3125 kl5Tree480_t4_b4_c449 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n444 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 239 625 kl5Tree480_t4_b4_n444 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c445 chk_kl5Tree480_t4_b4_c446 chk_kl5Tree480_t4_b4_c447 chk_kl5Tree480_t4_b4_c448 chk_kl5Tree480_t4_b4_c449
private theorem chk_kl5Tree480_t4_b4_c451 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 364 3125 kl5Tree480_t4_b4_c451 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c452 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 989 3125 kl5Tree480_t4_b4_c452 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c453 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1614 3125 kl5Tree480_t4_b4_c453 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c454 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2239 3125 kl5Tree480_t4_b4_c454 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c455 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2864 3125 kl5Tree480_t4_b4_c455 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n450 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 364 625 kl5Tree480_t4_b4_n450 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c451 chk_kl5Tree480_t4_b4_c452 chk_kl5Tree480_t4_b4_c453 chk_kl5Tree480_t4_b4_c454 chk_kl5Tree480_t4_b4_c455
private theorem chk_kl5Tree480_t4_b4_c457 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 489 3125 kl5Tree480_t4_b4_c457 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c458 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1114 3125 kl5Tree480_t4_b4_c458 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c459 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1739 3125 kl5Tree480_t4_b4_c459 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c460 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2364 3125 kl5Tree480_t4_b4_c460 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c461 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2989 3125 kl5Tree480_t4_b4_c461 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n456 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 489 625 kl5Tree480_t4_b4_n456 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c457 chk_kl5Tree480_t4_b4_c458 chk_kl5Tree480_t4_b4_c459 chk_kl5Tree480_t4_b4_c460 chk_kl5Tree480_t4_b4_c461
private theorem chk_kl5Tree480_t4_b4_c463 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 614 3125 kl5Tree480_t4_b4_c463 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c464 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1239 3125 kl5Tree480_t4_b4_c464 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c465 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1864 3125 kl5Tree480_t4_b4_c465 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c466 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2489 3125 kl5Tree480_t4_b4_c466 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c467 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3114 3125 kl5Tree480_t4_b4_c467 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n462 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 614 625 kl5Tree480_t4_b4_n462 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c463 chk_kl5Tree480_t4_b4_c464 chk_kl5Tree480_t4_b4_c465 chk_kl5Tree480_t4_b4_c466 chk_kl5Tree480_t4_b4_c467
private theorem chk_kl5Tree480_t4_b4_n437 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 114 125 kl5Tree480_t4_b4_n437 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_n438 chk_kl5Tree480_t4_b4_n444 chk_kl5Tree480_t4_b4_n450 chk_kl5Tree480_t4_b4_n456 chk_kl5Tree480_t4_b4_n462
private theorem chk_kl5Tree480_t4_b4_n312 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 2 14 25 kl5Tree480_t4_b4_n312 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_n313 chk_kl5Tree480_t4_b4_n344 chk_kl5Tree480_t4_b4_n375 chk_kl5Tree480_t4_b4_n406 chk_kl5Tree480_t4_b4_n437
private theorem chk_kl5Tree480_t4_b4_c471 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 19 3125 kl5Tree480_t4_b4_c471 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c472 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 644 3125 kl5Tree480_t4_b4_c472 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c473 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1269 3125 kl5Tree480_t4_b4_c473 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c474 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1894 3125 kl5Tree480_t4_b4_c474 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c475 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2519 3125 kl5Tree480_t4_b4_c475 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n470 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 19 625 kl5Tree480_t4_b4_n470 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c471 chk_kl5Tree480_t4_b4_c472 chk_kl5Tree480_t4_b4_c473 chk_kl5Tree480_t4_b4_c474 chk_kl5Tree480_t4_b4_c475
private theorem chk_kl5Tree480_t4_b4_c477 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 144 3125 kl5Tree480_t4_b4_c477 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c478 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 769 3125 kl5Tree480_t4_b4_c478 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c479 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1394 3125 kl5Tree480_t4_b4_c479 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c480 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2019 3125 kl5Tree480_t4_b4_c480 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c481 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2644 3125 kl5Tree480_t4_b4_c481 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n476 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 144 625 kl5Tree480_t4_b4_n476 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c477 chk_kl5Tree480_t4_b4_c478 chk_kl5Tree480_t4_b4_c479 chk_kl5Tree480_t4_b4_c480 chk_kl5Tree480_t4_b4_c481
private theorem chk_kl5Tree480_t4_b4_c483 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 269 3125 kl5Tree480_t4_b4_c483 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c484 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 894 3125 kl5Tree480_t4_b4_c484 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c485 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1519 3125 kl5Tree480_t4_b4_c485 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c486 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2144 3125 kl5Tree480_t4_b4_c486 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c487 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2769 3125 kl5Tree480_t4_b4_c487 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n482 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 269 625 kl5Tree480_t4_b4_n482 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c483 chk_kl5Tree480_t4_b4_c484 chk_kl5Tree480_t4_b4_c485 chk_kl5Tree480_t4_b4_c486 chk_kl5Tree480_t4_b4_c487
private theorem chk_kl5Tree480_t4_b4_c489 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 394 3125 kl5Tree480_t4_b4_c489 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c490 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1019 3125 kl5Tree480_t4_b4_c490 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c491 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1644 3125 kl5Tree480_t4_b4_c491 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c492 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2269 3125 kl5Tree480_t4_b4_c492 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c493 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2894 3125 kl5Tree480_t4_b4_c493 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n488 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 394 625 kl5Tree480_t4_b4_n488 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c489 chk_kl5Tree480_t4_b4_c490 chk_kl5Tree480_t4_b4_c491 chk_kl5Tree480_t4_b4_c492 chk_kl5Tree480_t4_b4_c493
private theorem chk_kl5Tree480_t4_b4_c495 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 519 3125 kl5Tree480_t4_b4_c495 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c496 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1144 3125 kl5Tree480_t4_b4_c496 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c497 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1769 3125 kl5Tree480_t4_b4_c497 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c498 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2394 3125 kl5Tree480_t4_b4_c498 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c499 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3019 3125 kl5Tree480_t4_b4_c499 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n494 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 519 625 kl5Tree480_t4_b4_n494 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c495 chk_kl5Tree480_t4_b4_c496 chk_kl5Tree480_t4_b4_c497 chk_kl5Tree480_t4_b4_c498 chk_kl5Tree480_t4_b4_c499
private theorem chk_kl5Tree480_t4_b4_n469 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 19 125 kl5Tree480_t4_b4_n469 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_n470 chk_kl5Tree480_t4_b4_n476 chk_kl5Tree480_t4_b4_n482 chk_kl5Tree480_t4_b4_n488 chk_kl5Tree480_t4_b4_n494
private theorem chk_kl5Tree480_t4_b4_c502 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 44 3125 kl5Tree480_t4_b4_c502 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c503 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 669 3125 kl5Tree480_t4_b4_c503 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c504 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1294 3125 kl5Tree480_t4_b4_c504 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c505 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1919 3125 kl5Tree480_t4_b4_c505 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c506 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2544 3125 kl5Tree480_t4_b4_c506 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n501 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 44 625 kl5Tree480_t4_b4_n501 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c502 chk_kl5Tree480_t4_b4_c503 chk_kl5Tree480_t4_b4_c504 chk_kl5Tree480_t4_b4_c505 chk_kl5Tree480_t4_b4_c506
private theorem chk_kl5Tree480_t4_b4_c508 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 169 3125 kl5Tree480_t4_b4_c508 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c509 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 794 3125 kl5Tree480_t4_b4_c509 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c510 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1419 3125 kl5Tree480_t4_b4_c510 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c511 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2044 3125 kl5Tree480_t4_b4_c511 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c512 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2669 3125 kl5Tree480_t4_b4_c512 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n507 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 169 625 kl5Tree480_t4_b4_n507 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c508 chk_kl5Tree480_t4_b4_c509 chk_kl5Tree480_t4_b4_c510 chk_kl5Tree480_t4_b4_c511 chk_kl5Tree480_t4_b4_c512
private theorem chk_kl5Tree480_t4_b4_c514 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 294 3125 kl5Tree480_t4_b4_c514 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c515 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 919 3125 kl5Tree480_t4_b4_c515 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c516 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1544 3125 kl5Tree480_t4_b4_c516 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c517 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2169 3125 kl5Tree480_t4_b4_c517 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c518 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2794 3125 kl5Tree480_t4_b4_c518 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n513 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 294 625 kl5Tree480_t4_b4_n513 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c514 chk_kl5Tree480_t4_b4_c515 chk_kl5Tree480_t4_b4_c516 chk_kl5Tree480_t4_b4_c517 chk_kl5Tree480_t4_b4_c518
private theorem chk_kl5Tree480_t4_b4_c520 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 419 3125 kl5Tree480_t4_b4_c520 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c521 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1044 3125 kl5Tree480_t4_b4_c521 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c522 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1669 3125 kl5Tree480_t4_b4_c522 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c523 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2294 3125 kl5Tree480_t4_b4_c523 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c524 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2919 3125 kl5Tree480_t4_b4_c524 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n519 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 419 625 kl5Tree480_t4_b4_n519 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c520 chk_kl5Tree480_t4_b4_c521 chk_kl5Tree480_t4_b4_c522 chk_kl5Tree480_t4_b4_c523 chk_kl5Tree480_t4_b4_c524
private theorem chk_kl5Tree480_t4_b4_c526 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 544 3125 kl5Tree480_t4_b4_c526 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c527 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1169 3125 kl5Tree480_t4_b4_c527 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c528 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1794 3125 kl5Tree480_t4_b4_c528 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c529 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2419 3125 kl5Tree480_t4_b4_c529 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c530 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3044 3125 kl5Tree480_t4_b4_c530 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n525 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 544 625 kl5Tree480_t4_b4_n525 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c526 chk_kl5Tree480_t4_b4_c527 chk_kl5Tree480_t4_b4_c528 chk_kl5Tree480_t4_b4_c529 chk_kl5Tree480_t4_b4_c530
private theorem chk_kl5Tree480_t4_b4_n500 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 44 125 kl5Tree480_t4_b4_n500 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_n501 chk_kl5Tree480_t4_b4_n507 chk_kl5Tree480_t4_b4_n513 chk_kl5Tree480_t4_b4_n519 chk_kl5Tree480_t4_b4_n525
private theorem chk_kl5Tree480_t4_b4_c533 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 69 3125 kl5Tree480_t4_b4_c533 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c534 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 694 3125 kl5Tree480_t4_b4_c534 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c535 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1319 3125 kl5Tree480_t4_b4_c535 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c536 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1944 3125 kl5Tree480_t4_b4_c536 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c537 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2569 3125 kl5Tree480_t4_b4_c537 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n532 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 69 625 kl5Tree480_t4_b4_n532 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c533 chk_kl5Tree480_t4_b4_c534 chk_kl5Tree480_t4_b4_c535 chk_kl5Tree480_t4_b4_c536 chk_kl5Tree480_t4_b4_c537
private theorem chk_kl5Tree480_t4_b4_c539 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 194 3125 kl5Tree480_t4_b4_c539 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c540 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 819 3125 kl5Tree480_t4_b4_c540 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c541 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1444 3125 kl5Tree480_t4_b4_c541 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c542 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2069 3125 kl5Tree480_t4_b4_c542 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c543 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2694 3125 kl5Tree480_t4_b4_c543 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n538 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 194 625 kl5Tree480_t4_b4_n538 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c539 chk_kl5Tree480_t4_b4_c540 chk_kl5Tree480_t4_b4_c541 chk_kl5Tree480_t4_b4_c542 chk_kl5Tree480_t4_b4_c543
private theorem chk_kl5Tree480_t4_b4_c545 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 319 3125 kl5Tree480_t4_b4_c545 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c546 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 944 3125 kl5Tree480_t4_b4_c546 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c547 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1569 3125 kl5Tree480_t4_b4_c547 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c548 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2194 3125 kl5Tree480_t4_b4_c548 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c549 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2819 3125 kl5Tree480_t4_b4_c549 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n544 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 319 625 kl5Tree480_t4_b4_n544 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c545 chk_kl5Tree480_t4_b4_c546 chk_kl5Tree480_t4_b4_c547 chk_kl5Tree480_t4_b4_c548 chk_kl5Tree480_t4_b4_c549
private theorem chk_kl5Tree480_t4_b4_c551 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 444 3125 kl5Tree480_t4_b4_c551 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c552 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1069 3125 kl5Tree480_t4_b4_c552 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c553 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1694 3125 kl5Tree480_t4_b4_c553 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c554 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2319 3125 kl5Tree480_t4_b4_c554 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c555 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2944 3125 kl5Tree480_t4_b4_c555 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n550 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 444 625 kl5Tree480_t4_b4_n550 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c551 chk_kl5Tree480_t4_b4_c552 chk_kl5Tree480_t4_b4_c553 chk_kl5Tree480_t4_b4_c554 chk_kl5Tree480_t4_b4_c555
private theorem chk_kl5Tree480_t4_b4_c557 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 569 3125 kl5Tree480_t4_b4_c557 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c558 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1194 3125 kl5Tree480_t4_b4_c558 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c559 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1819 3125 kl5Tree480_t4_b4_c559 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c560 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2444 3125 kl5Tree480_t4_b4_c560 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c561 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3069 3125 kl5Tree480_t4_b4_c561 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n556 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 569 625 kl5Tree480_t4_b4_n556 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c557 chk_kl5Tree480_t4_b4_c558 chk_kl5Tree480_t4_b4_c559 chk_kl5Tree480_t4_b4_c560 chk_kl5Tree480_t4_b4_c561
private theorem chk_kl5Tree480_t4_b4_n531 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 69 125 kl5Tree480_t4_b4_n531 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_n532 chk_kl5Tree480_t4_b4_n538 chk_kl5Tree480_t4_b4_n544 chk_kl5Tree480_t4_b4_n550 chk_kl5Tree480_t4_b4_n556
private theorem chk_kl5Tree480_t4_b4_c564 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 94 3125 kl5Tree480_t4_b4_c564 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c565 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 719 3125 kl5Tree480_t4_b4_c565 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c566 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1344 3125 kl5Tree480_t4_b4_c566 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c567 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1969 3125 kl5Tree480_t4_b4_c567 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c568 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2594 3125 kl5Tree480_t4_b4_c568 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n563 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 94 625 kl5Tree480_t4_b4_n563 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c564 chk_kl5Tree480_t4_b4_c565 chk_kl5Tree480_t4_b4_c566 chk_kl5Tree480_t4_b4_c567 chk_kl5Tree480_t4_b4_c568
private theorem chk_kl5Tree480_t4_b4_c570 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 219 3125 kl5Tree480_t4_b4_c570 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c571 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 844 3125 kl5Tree480_t4_b4_c571 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c572 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1469 3125 kl5Tree480_t4_b4_c572 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c573 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2094 3125 kl5Tree480_t4_b4_c573 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c574 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2719 3125 kl5Tree480_t4_b4_c574 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n569 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 219 625 kl5Tree480_t4_b4_n569 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c570 chk_kl5Tree480_t4_b4_c571 chk_kl5Tree480_t4_b4_c572 chk_kl5Tree480_t4_b4_c573 chk_kl5Tree480_t4_b4_c574
private theorem chk_kl5Tree480_t4_b4_c576 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 344 3125 kl5Tree480_t4_b4_c576 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c577 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 969 3125 kl5Tree480_t4_b4_c577 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c578 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1594 3125 kl5Tree480_t4_b4_c578 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c579 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2219 3125 kl5Tree480_t4_b4_c579 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c580 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2844 3125 kl5Tree480_t4_b4_c580 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n575 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 344 625 kl5Tree480_t4_b4_n575 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c576 chk_kl5Tree480_t4_b4_c577 chk_kl5Tree480_t4_b4_c578 chk_kl5Tree480_t4_b4_c579 chk_kl5Tree480_t4_b4_c580
private theorem chk_kl5Tree480_t4_b4_c582 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 469 3125 kl5Tree480_t4_b4_c582 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c583 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1094 3125 kl5Tree480_t4_b4_c583 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c584 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1719 3125 kl5Tree480_t4_b4_c584 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c585 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2344 3125 kl5Tree480_t4_b4_c585 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c586 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2969 3125 kl5Tree480_t4_b4_c586 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n581 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 469 625 kl5Tree480_t4_b4_n581 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c582 chk_kl5Tree480_t4_b4_c583 chk_kl5Tree480_t4_b4_c584 chk_kl5Tree480_t4_b4_c585 chk_kl5Tree480_t4_b4_c586
private theorem chk_kl5Tree480_t4_b4_c588 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 594 3125 kl5Tree480_t4_b4_c588 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c589 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1219 3125 kl5Tree480_t4_b4_c589 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c590 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1844 3125 kl5Tree480_t4_b4_c590 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c591 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2469 3125 kl5Tree480_t4_b4_c591 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c592 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3094 3125 kl5Tree480_t4_b4_c592 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n587 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 594 625 kl5Tree480_t4_b4_n587 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c588 chk_kl5Tree480_t4_b4_c589 chk_kl5Tree480_t4_b4_c590 chk_kl5Tree480_t4_b4_c591 chk_kl5Tree480_t4_b4_c592
private theorem chk_kl5Tree480_t4_b4_n562 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 94 125 kl5Tree480_t4_b4_n562 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_n563 chk_kl5Tree480_t4_b4_n569 chk_kl5Tree480_t4_b4_n575 chk_kl5Tree480_t4_b4_n581 chk_kl5Tree480_t4_b4_n587
private theorem chk_kl5Tree480_t4_b4_c595 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 119 3125 kl5Tree480_t4_b4_c595 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c596 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 744 3125 kl5Tree480_t4_b4_c596 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c597 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1369 3125 kl5Tree480_t4_b4_c597 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c598 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1994 3125 kl5Tree480_t4_b4_c598 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c599 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2619 3125 kl5Tree480_t4_b4_c599 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n594 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 119 625 kl5Tree480_t4_b4_n594 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c595 chk_kl5Tree480_t4_b4_c596 chk_kl5Tree480_t4_b4_c597 chk_kl5Tree480_t4_b4_c598 chk_kl5Tree480_t4_b4_c599
private theorem chk_kl5Tree480_t4_b4_c601 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 244 3125 kl5Tree480_t4_b4_c601 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c602 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 869 3125 kl5Tree480_t4_b4_c602 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c603 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1494 3125 kl5Tree480_t4_b4_c603 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c604 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2119 3125 kl5Tree480_t4_b4_c604 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c605 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2744 3125 kl5Tree480_t4_b4_c605 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n600 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 244 625 kl5Tree480_t4_b4_n600 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c601 chk_kl5Tree480_t4_b4_c602 chk_kl5Tree480_t4_b4_c603 chk_kl5Tree480_t4_b4_c604 chk_kl5Tree480_t4_b4_c605
private theorem chk_kl5Tree480_t4_b4_c607 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 369 3125 kl5Tree480_t4_b4_c607 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c608 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 994 3125 kl5Tree480_t4_b4_c608 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c609 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1619 3125 kl5Tree480_t4_b4_c609 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c610 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2244 3125 kl5Tree480_t4_b4_c610 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c611 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2869 3125 kl5Tree480_t4_b4_c611 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n606 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 369 625 kl5Tree480_t4_b4_n606 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c607 chk_kl5Tree480_t4_b4_c608 chk_kl5Tree480_t4_b4_c609 chk_kl5Tree480_t4_b4_c610 chk_kl5Tree480_t4_b4_c611
private theorem chk_kl5Tree480_t4_b4_c613 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 494 3125 kl5Tree480_t4_b4_c613 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c614 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1119 3125 kl5Tree480_t4_b4_c614 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c615 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1744 3125 kl5Tree480_t4_b4_c615 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c616 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2369 3125 kl5Tree480_t4_b4_c616 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c617 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2994 3125 kl5Tree480_t4_b4_c617 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n612 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 494 625 kl5Tree480_t4_b4_n612 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c613 chk_kl5Tree480_t4_b4_c614 chk_kl5Tree480_t4_b4_c615 chk_kl5Tree480_t4_b4_c616 chk_kl5Tree480_t4_b4_c617
private theorem chk_kl5Tree480_t4_b4_c619 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 619 3125 kl5Tree480_t4_b4_c619 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c620 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1244 3125 kl5Tree480_t4_b4_c620 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c621 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1869 3125 kl5Tree480_t4_b4_c621 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c622 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2494 3125 kl5Tree480_t4_b4_c622 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c623 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3119 3125 kl5Tree480_t4_b4_c623 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n618 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 619 625 kl5Tree480_t4_b4_n618 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c619 chk_kl5Tree480_t4_b4_c620 chk_kl5Tree480_t4_b4_c621 chk_kl5Tree480_t4_b4_c622 chk_kl5Tree480_t4_b4_c623
private theorem chk_kl5Tree480_t4_b4_n593 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 119 125 kl5Tree480_t4_b4_n593 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_n594 chk_kl5Tree480_t4_b4_n600 chk_kl5Tree480_t4_b4_n606 chk_kl5Tree480_t4_b4_n612 chk_kl5Tree480_t4_b4_n618
private theorem chk_kl5Tree480_t4_b4_n468 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 2 19 25 kl5Tree480_t4_b4_n468 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_n469 chk_kl5Tree480_t4_b4_n500 chk_kl5Tree480_t4_b4_n531 chk_kl5Tree480_t4_b4_n562 chk_kl5Tree480_t4_b4_n593
private theorem chk_kl5Tree480_t4_b4_c627 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 24 3125 kl5Tree480_t4_b4_c627 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c628 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 649 3125 kl5Tree480_t4_b4_c628 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c629 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1274 3125 kl5Tree480_t4_b4_c629 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c630 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1899 3125 kl5Tree480_t4_b4_c630 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c631 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2524 3125 kl5Tree480_t4_b4_c631 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n626 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 24 625 kl5Tree480_t4_b4_n626 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c627 chk_kl5Tree480_t4_b4_c628 chk_kl5Tree480_t4_b4_c629 chk_kl5Tree480_t4_b4_c630 chk_kl5Tree480_t4_b4_c631
private theorem chk_kl5Tree480_t4_b4_c633 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 149 3125 kl5Tree480_t4_b4_c633 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c634 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 774 3125 kl5Tree480_t4_b4_c634 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c635 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1399 3125 kl5Tree480_t4_b4_c635 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c636 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2024 3125 kl5Tree480_t4_b4_c636 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c637 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2649 3125 kl5Tree480_t4_b4_c637 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n632 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 149 625 kl5Tree480_t4_b4_n632 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c633 chk_kl5Tree480_t4_b4_c634 chk_kl5Tree480_t4_b4_c635 chk_kl5Tree480_t4_b4_c636 chk_kl5Tree480_t4_b4_c637
private theorem chk_kl5Tree480_t4_b4_c639 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 274 3125 kl5Tree480_t4_b4_c639 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c640 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 899 3125 kl5Tree480_t4_b4_c640 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c641 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1524 3125 kl5Tree480_t4_b4_c641 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c642 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2149 3125 kl5Tree480_t4_b4_c642 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c643 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2774 3125 kl5Tree480_t4_b4_c643 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n638 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 274 625 kl5Tree480_t4_b4_n638 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c639 chk_kl5Tree480_t4_b4_c640 chk_kl5Tree480_t4_b4_c641 chk_kl5Tree480_t4_b4_c642 chk_kl5Tree480_t4_b4_c643
private theorem chk_kl5Tree480_t4_b4_c645 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 399 3125 kl5Tree480_t4_b4_c645 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c646 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1024 3125 kl5Tree480_t4_b4_c646 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c647 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1649 3125 kl5Tree480_t4_b4_c647 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c648 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2274 3125 kl5Tree480_t4_b4_c648 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c649 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2899 3125 kl5Tree480_t4_b4_c649 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n644 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 399 625 kl5Tree480_t4_b4_n644 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c645 chk_kl5Tree480_t4_b4_c646 chk_kl5Tree480_t4_b4_c647 chk_kl5Tree480_t4_b4_c648 chk_kl5Tree480_t4_b4_c649
private theorem chk_kl5Tree480_t4_b4_c651 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 524 3125 kl5Tree480_t4_b4_c651 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c652 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1149 3125 kl5Tree480_t4_b4_c652 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c653 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1774 3125 kl5Tree480_t4_b4_c653 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c654 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2399 3125 kl5Tree480_t4_b4_c654 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c655 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3024 3125 kl5Tree480_t4_b4_c655 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n650 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 524 625 kl5Tree480_t4_b4_n650 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c651 chk_kl5Tree480_t4_b4_c652 chk_kl5Tree480_t4_b4_c653 chk_kl5Tree480_t4_b4_c654 chk_kl5Tree480_t4_b4_c655
private theorem chk_kl5Tree480_t4_b4_n625 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 24 125 kl5Tree480_t4_b4_n625 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_n626 chk_kl5Tree480_t4_b4_n632 chk_kl5Tree480_t4_b4_n638 chk_kl5Tree480_t4_b4_n644 chk_kl5Tree480_t4_b4_n650
private theorem chk_kl5Tree480_t4_b4_c658 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 49 3125 kl5Tree480_t4_b4_c658 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c659 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 674 3125 kl5Tree480_t4_b4_c659 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c660 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1299 3125 kl5Tree480_t4_b4_c660 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c661 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1924 3125 kl5Tree480_t4_b4_c661 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c662 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2549 3125 kl5Tree480_t4_b4_c662 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n657 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 49 625 kl5Tree480_t4_b4_n657 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c658 chk_kl5Tree480_t4_b4_c659 chk_kl5Tree480_t4_b4_c660 chk_kl5Tree480_t4_b4_c661 chk_kl5Tree480_t4_b4_c662
private theorem chk_kl5Tree480_t4_b4_c664 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 174 3125 kl5Tree480_t4_b4_c664 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c665 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 799 3125 kl5Tree480_t4_b4_c665 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c666 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1424 3125 kl5Tree480_t4_b4_c666 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c667 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2049 3125 kl5Tree480_t4_b4_c667 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c668 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2674 3125 kl5Tree480_t4_b4_c668 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n663 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 174 625 kl5Tree480_t4_b4_n663 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c664 chk_kl5Tree480_t4_b4_c665 chk_kl5Tree480_t4_b4_c666 chk_kl5Tree480_t4_b4_c667 chk_kl5Tree480_t4_b4_c668
private theorem chk_kl5Tree480_t4_b4_c670 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 299 3125 kl5Tree480_t4_b4_c670 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c671 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 924 3125 kl5Tree480_t4_b4_c671 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c672 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1549 3125 kl5Tree480_t4_b4_c672 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c673 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2174 3125 kl5Tree480_t4_b4_c673 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c674 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2799 3125 kl5Tree480_t4_b4_c674 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n669 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 299 625 kl5Tree480_t4_b4_n669 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c670 chk_kl5Tree480_t4_b4_c671 chk_kl5Tree480_t4_b4_c672 chk_kl5Tree480_t4_b4_c673 chk_kl5Tree480_t4_b4_c674
private theorem chk_kl5Tree480_t4_b4_c676 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 424 3125 kl5Tree480_t4_b4_c676 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c677 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1049 3125 kl5Tree480_t4_b4_c677 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c678 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1674 3125 kl5Tree480_t4_b4_c678 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c679 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2299 3125 kl5Tree480_t4_b4_c679 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c680 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2924 3125 kl5Tree480_t4_b4_c680 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n675 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 424 625 kl5Tree480_t4_b4_n675 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c676 chk_kl5Tree480_t4_b4_c677 chk_kl5Tree480_t4_b4_c678 chk_kl5Tree480_t4_b4_c679 chk_kl5Tree480_t4_b4_c680
private theorem chk_kl5Tree480_t4_b4_c682 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 549 3125 kl5Tree480_t4_b4_c682 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c683 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1174 3125 kl5Tree480_t4_b4_c683 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c684 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1799 3125 kl5Tree480_t4_b4_c684 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c685 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2424 3125 kl5Tree480_t4_b4_c685 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c686 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3049 3125 kl5Tree480_t4_b4_c686 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n681 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 549 625 kl5Tree480_t4_b4_n681 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c682 chk_kl5Tree480_t4_b4_c683 chk_kl5Tree480_t4_b4_c684 chk_kl5Tree480_t4_b4_c685 chk_kl5Tree480_t4_b4_c686
private theorem chk_kl5Tree480_t4_b4_n656 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 49 125 kl5Tree480_t4_b4_n656 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_n657 chk_kl5Tree480_t4_b4_n663 chk_kl5Tree480_t4_b4_n669 chk_kl5Tree480_t4_b4_n675 chk_kl5Tree480_t4_b4_n681
private theorem chk_kl5Tree480_t4_b4_c689 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 74 3125 kl5Tree480_t4_b4_c689 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c690 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 699 3125 kl5Tree480_t4_b4_c690 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c691 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1324 3125 kl5Tree480_t4_b4_c691 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c692 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1949 3125 kl5Tree480_t4_b4_c692 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c693 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2574 3125 kl5Tree480_t4_b4_c693 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n688 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 74 625 kl5Tree480_t4_b4_n688 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c689 chk_kl5Tree480_t4_b4_c690 chk_kl5Tree480_t4_b4_c691 chk_kl5Tree480_t4_b4_c692 chk_kl5Tree480_t4_b4_c693
private theorem chk_kl5Tree480_t4_b4_c695 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 199 3125 kl5Tree480_t4_b4_c695 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c696 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 824 3125 kl5Tree480_t4_b4_c696 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c697 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1449 3125 kl5Tree480_t4_b4_c697 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c698 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2074 3125 kl5Tree480_t4_b4_c698 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c699 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2699 3125 kl5Tree480_t4_b4_c699 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n694 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 199 625 kl5Tree480_t4_b4_n694 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c695 chk_kl5Tree480_t4_b4_c696 chk_kl5Tree480_t4_b4_c697 chk_kl5Tree480_t4_b4_c698 chk_kl5Tree480_t4_b4_c699
private theorem chk_kl5Tree480_t4_b4_c701 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 324 3125 kl5Tree480_t4_b4_c701 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c702 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 949 3125 kl5Tree480_t4_b4_c702 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c703 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1574 3125 kl5Tree480_t4_b4_c703 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c704 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2199 3125 kl5Tree480_t4_b4_c704 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c705 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2824 3125 kl5Tree480_t4_b4_c705 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n700 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 324 625 kl5Tree480_t4_b4_n700 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c701 chk_kl5Tree480_t4_b4_c702 chk_kl5Tree480_t4_b4_c703 chk_kl5Tree480_t4_b4_c704 chk_kl5Tree480_t4_b4_c705
private theorem chk_kl5Tree480_t4_b4_c707 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 449 3125 kl5Tree480_t4_b4_c707 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c708 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1074 3125 kl5Tree480_t4_b4_c708 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c709 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1699 3125 kl5Tree480_t4_b4_c709 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c710 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2324 3125 kl5Tree480_t4_b4_c710 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c711 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2949 3125 kl5Tree480_t4_b4_c711 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n706 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 449 625 kl5Tree480_t4_b4_n706 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c707 chk_kl5Tree480_t4_b4_c708 chk_kl5Tree480_t4_b4_c709 chk_kl5Tree480_t4_b4_c710 chk_kl5Tree480_t4_b4_c711
private theorem chk_kl5Tree480_t4_b4_c713 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 574 3125 kl5Tree480_t4_b4_c713 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c714 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1199 3125 kl5Tree480_t4_b4_c714 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c715 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1824 3125 kl5Tree480_t4_b4_c715 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c716 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2449 3125 kl5Tree480_t4_b4_c716 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c717 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3074 3125 kl5Tree480_t4_b4_c717 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n712 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 574 625 kl5Tree480_t4_b4_n712 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c713 chk_kl5Tree480_t4_b4_c714 chk_kl5Tree480_t4_b4_c715 chk_kl5Tree480_t4_b4_c716 chk_kl5Tree480_t4_b4_c717
private theorem chk_kl5Tree480_t4_b4_n687 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 74 125 kl5Tree480_t4_b4_n687 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_n688 chk_kl5Tree480_t4_b4_n694 chk_kl5Tree480_t4_b4_n700 chk_kl5Tree480_t4_b4_n706 chk_kl5Tree480_t4_b4_n712
private theorem chk_kl5Tree480_t4_b4_c720 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 99 3125 kl5Tree480_t4_b4_c720 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c721 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 724 3125 kl5Tree480_t4_b4_c721 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c722 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1349 3125 kl5Tree480_t4_b4_c722 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c723 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1974 3125 kl5Tree480_t4_b4_c723 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c724 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2599 3125 kl5Tree480_t4_b4_c724 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n719 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 99 625 kl5Tree480_t4_b4_n719 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c720 chk_kl5Tree480_t4_b4_c721 chk_kl5Tree480_t4_b4_c722 chk_kl5Tree480_t4_b4_c723 chk_kl5Tree480_t4_b4_c724
private theorem chk_kl5Tree480_t4_b4_c726 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 224 3125 kl5Tree480_t4_b4_c726 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c727 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 849 3125 kl5Tree480_t4_b4_c727 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c728 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1474 3125 kl5Tree480_t4_b4_c728 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c729 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2099 3125 kl5Tree480_t4_b4_c729 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c730 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2724 3125 kl5Tree480_t4_b4_c730 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n725 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 224 625 kl5Tree480_t4_b4_n725 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c726 chk_kl5Tree480_t4_b4_c727 chk_kl5Tree480_t4_b4_c728 chk_kl5Tree480_t4_b4_c729 chk_kl5Tree480_t4_b4_c730
private theorem chk_kl5Tree480_t4_b4_c732 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 349 3125 kl5Tree480_t4_b4_c732 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c733 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 974 3125 kl5Tree480_t4_b4_c733 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c734 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1599 3125 kl5Tree480_t4_b4_c734 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c735 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2224 3125 kl5Tree480_t4_b4_c735 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c736 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2849 3125 kl5Tree480_t4_b4_c736 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n731 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 349 625 kl5Tree480_t4_b4_n731 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c732 chk_kl5Tree480_t4_b4_c733 chk_kl5Tree480_t4_b4_c734 chk_kl5Tree480_t4_b4_c735 chk_kl5Tree480_t4_b4_c736
private theorem chk_kl5Tree480_t4_b4_c738 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 474 3125 kl5Tree480_t4_b4_c738 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c739 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1099 3125 kl5Tree480_t4_b4_c739 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c740 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1724 3125 kl5Tree480_t4_b4_c740 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c741 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2349 3125 kl5Tree480_t4_b4_c741 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c742 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2974 3125 kl5Tree480_t4_b4_c742 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n737 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 474 625 kl5Tree480_t4_b4_n737 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c738 chk_kl5Tree480_t4_b4_c739 chk_kl5Tree480_t4_b4_c740 chk_kl5Tree480_t4_b4_c741 chk_kl5Tree480_t4_b4_c742
private theorem chk_kl5Tree480_t4_b4_c744 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 599 3125 kl5Tree480_t4_b4_c744 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c745 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1224 3125 kl5Tree480_t4_b4_c745 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c746 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1849 3125 kl5Tree480_t4_b4_c746 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c747 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2474 3125 kl5Tree480_t4_b4_c747 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c748 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3099 3125 kl5Tree480_t4_b4_c748 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n743 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 599 625 kl5Tree480_t4_b4_n743 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c744 chk_kl5Tree480_t4_b4_c745 chk_kl5Tree480_t4_b4_c746 chk_kl5Tree480_t4_b4_c747 chk_kl5Tree480_t4_b4_c748
private theorem chk_kl5Tree480_t4_b4_n718 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 99 125 kl5Tree480_t4_b4_n718 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_n719 chk_kl5Tree480_t4_b4_n725 chk_kl5Tree480_t4_b4_n731 chk_kl5Tree480_t4_b4_n737 chk_kl5Tree480_t4_b4_n743
private theorem chk_kl5Tree480_t4_b4_c751 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 124 3125 kl5Tree480_t4_b4_c751 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c752 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 749 3125 kl5Tree480_t4_b4_c752 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c753 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1374 3125 kl5Tree480_t4_b4_c753 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c754 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1999 3125 kl5Tree480_t4_b4_c754 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c755 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2624 3125 kl5Tree480_t4_b4_c755 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n750 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 124 625 kl5Tree480_t4_b4_n750 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c751 chk_kl5Tree480_t4_b4_c752 chk_kl5Tree480_t4_b4_c753 chk_kl5Tree480_t4_b4_c754 chk_kl5Tree480_t4_b4_c755
private theorem chk_kl5Tree480_t4_b4_c757 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 249 3125 kl5Tree480_t4_b4_c757 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c758 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 874 3125 kl5Tree480_t4_b4_c758 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c759 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1499 3125 kl5Tree480_t4_b4_c759 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c760 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2124 3125 kl5Tree480_t4_b4_c760 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c761 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2749 3125 kl5Tree480_t4_b4_c761 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n756 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 249 625 kl5Tree480_t4_b4_n756 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c757 chk_kl5Tree480_t4_b4_c758 chk_kl5Tree480_t4_b4_c759 chk_kl5Tree480_t4_b4_c760 chk_kl5Tree480_t4_b4_c761
private theorem chk_kl5Tree480_t4_b4_c763 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 374 3125 kl5Tree480_t4_b4_c763 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c764 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 999 3125 kl5Tree480_t4_b4_c764 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c765 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1624 3125 kl5Tree480_t4_b4_c765 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c766 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2249 3125 kl5Tree480_t4_b4_c766 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c767 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2874 3125 kl5Tree480_t4_b4_c767 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n762 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 374 625 kl5Tree480_t4_b4_n762 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c763 chk_kl5Tree480_t4_b4_c764 chk_kl5Tree480_t4_b4_c765 chk_kl5Tree480_t4_b4_c766 chk_kl5Tree480_t4_b4_c767
private theorem chk_kl5Tree480_t4_b4_c769 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 499 3125 kl5Tree480_t4_b4_c769 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c770 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1124 3125 kl5Tree480_t4_b4_c770 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c771 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1749 3125 kl5Tree480_t4_b4_c771 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c772 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2374 3125 kl5Tree480_t4_b4_c772 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c773 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2999 3125 kl5Tree480_t4_b4_c773 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n768 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 499 625 kl5Tree480_t4_b4_n768 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c769 chk_kl5Tree480_t4_b4_c770 chk_kl5Tree480_t4_b4_c771 chk_kl5Tree480_t4_b4_c772 chk_kl5Tree480_t4_b4_c773
private theorem chk_kl5Tree480_t4_b4_c775 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 624 3125 kl5Tree480_t4_b4_c775 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c776 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1249 3125 kl5Tree480_t4_b4_c776 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c777 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1874 3125 kl5Tree480_t4_b4_c777 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c778 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2499 3125 kl5Tree480_t4_b4_c778 = true := rfl
private theorem chk_kl5Tree480_t4_b4_c779 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3124 3125 kl5Tree480_t4_b4_c779 = true := rfl
private theorem chk_kl5Tree480_t4_b4_n774 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 624 625 kl5Tree480_t4_b4_n774 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_c775 chk_kl5Tree480_t4_b4_c776 chk_kl5Tree480_t4_b4_c777 chk_kl5Tree480_t4_b4_c778 chk_kl5Tree480_t4_b4_c779
private theorem chk_kl5Tree480_t4_b4_n749 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 124 125 kl5Tree480_t4_b4_n749 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_n750 chk_kl5Tree480_t4_b4_n756 chk_kl5Tree480_t4_b4_n762 chk_kl5Tree480_t4_b4_n768 chk_kl5Tree480_t4_b4_n774
private theorem chk_kl5Tree480_t4_b4_n624 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 2 24 25 kl5Tree480_t4_b4_n624 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_n625 chk_kl5Tree480_t4_b4_n656 chk_kl5Tree480_t4_b4_n687 chk_kl5Tree480_t4_b4_n718 chk_kl5Tree480_t4_b4_n749

/-- Verified check shard for `kl5Tree480_t4_c4` (75,417 leaves). -/
theorem kl5Tree480_t4_c4_check : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 kl5Params480.wl kl5Params480.w16 kl5Params480.w5_4 1 4 5 kl5Tree480_t4_c4 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b4_n0 chk_kl5Tree480_t4_b4_n156 chk_kl5Tree480_t4_b4_n312 chk_kl5Tree480_t4_b4_n468 chk_kl5Tree480_t4_b4_n624

end
