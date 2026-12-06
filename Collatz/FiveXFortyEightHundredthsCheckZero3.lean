module

public import Collatz.FiveXFortyEightHundredthsTreeZero
public import Collatz.FiveXFortyEightHundredthsTreeOne
public import Collatz.FiveXFortyEightHundredthsTreeThree
public import Collatz.FiveXFortyEightHundredthsTreeFour

/-! # `5x + 1` `0.480` Check Shard `t0_c3` (68,333 leaves) -/

@[expose] public section

private theorem chk_kl5Tree480_t0_b3_c3 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 3 3125 kl5Tree480_t0_b3_c3 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c4 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 628 3125 kl5Tree480_t0_b3_c4 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c5 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1253 3125 kl5Tree480_t0_b3_c5 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c6 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1878 3125 kl5Tree480_t0_b3_c6 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c7 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2503 3125 kl5Tree480_t0_b3_c7 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n2 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 3 625 kl5Tree480_t0_b3_n2 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c3 chk_kl5Tree480_t0_b3_c4 chk_kl5Tree480_t0_b3_c5 chk_kl5Tree480_t0_b3_c6 chk_kl5Tree480_t0_b3_c7
private theorem chk_kl5Tree480_t0_b3_c9 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 128 3125 kl5Tree480_t0_b3_c9 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c10 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 753 3125 kl5Tree480_t0_b3_c10 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c11 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1378 3125 kl5Tree480_t0_b3_c11 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c12 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2003 3125 kl5Tree480_t0_b3_c12 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c13 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2628 3125 kl5Tree480_t0_b3_c13 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n8 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 128 625 kl5Tree480_t0_b3_n8 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c9 chk_kl5Tree480_t0_b3_c10 chk_kl5Tree480_t0_b3_c11 chk_kl5Tree480_t0_b3_c12 chk_kl5Tree480_t0_b3_c13
private theorem chk_kl5Tree480_t0_b3_c15 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 253 3125 kl5Tree480_t0_b3_c15 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c16 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 878 3125 kl5Tree480_t0_b3_c16 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c17 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1503 3125 kl5Tree480_t0_b3_c17 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c18 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2128 3125 kl5Tree480_t0_b3_c18 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c19 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2753 3125 kl5Tree480_t0_b3_c19 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n14 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 253 625 kl5Tree480_t0_b3_n14 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c15 chk_kl5Tree480_t0_b3_c16 chk_kl5Tree480_t0_b3_c17 chk_kl5Tree480_t0_b3_c18 chk_kl5Tree480_t0_b3_c19
private theorem chk_kl5Tree480_t0_b3_c21 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 378 3125 kl5Tree480_t0_b3_c21 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c22 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1003 3125 kl5Tree480_t0_b3_c22 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c23 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1628 3125 kl5Tree480_t0_b3_c23 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c24 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2253 3125 kl5Tree480_t0_b3_c24 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c25 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2878 3125 kl5Tree480_t0_b3_c25 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n20 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 378 625 kl5Tree480_t0_b3_n20 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c21 chk_kl5Tree480_t0_b3_c22 chk_kl5Tree480_t0_b3_c23 chk_kl5Tree480_t0_b3_c24 chk_kl5Tree480_t0_b3_c25
private theorem chk_kl5Tree480_t0_b3_c27 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 503 3125 kl5Tree480_t0_b3_c27 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c28 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1128 3125 kl5Tree480_t0_b3_c28 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c29 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1753 3125 kl5Tree480_t0_b3_c29 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c30 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2378 3125 kl5Tree480_t0_b3_c30 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c31 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 3003 3125 kl5Tree480_t0_b3_c31 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n26 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 503 625 kl5Tree480_t0_b3_n26 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c27 chk_kl5Tree480_t0_b3_c28 chk_kl5Tree480_t0_b3_c29 chk_kl5Tree480_t0_b3_c30 chk_kl5Tree480_t0_b3_c31
private theorem chk_kl5Tree480_t0_b3_n1 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 3 3 125 kl5Tree480_t0_b3_n1 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_n2 chk_kl5Tree480_t0_b3_n8 chk_kl5Tree480_t0_b3_n14 chk_kl5Tree480_t0_b3_n20 chk_kl5Tree480_t0_b3_n26
private theorem chk_kl5Tree480_t0_b3_c34 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 28 3125 kl5Tree480_t0_b3_c34 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c35 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 653 3125 kl5Tree480_t0_b3_c35 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c36 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1278 3125 kl5Tree480_t0_b3_c36 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c37 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1903 3125 kl5Tree480_t0_b3_c37 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c38 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2528 3125 kl5Tree480_t0_b3_c38 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n33 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 28 625 kl5Tree480_t0_b3_n33 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c34 chk_kl5Tree480_t0_b3_c35 chk_kl5Tree480_t0_b3_c36 chk_kl5Tree480_t0_b3_c37 chk_kl5Tree480_t0_b3_c38
private theorem chk_kl5Tree480_t0_b3_c40 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 153 3125 kl5Tree480_t0_b3_c40 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c41 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 778 3125 kl5Tree480_t0_b3_c41 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c42 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1403 3125 kl5Tree480_t0_b3_c42 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c43 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2028 3125 kl5Tree480_t0_b3_c43 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c44 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2653 3125 kl5Tree480_t0_b3_c44 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n39 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 153 625 kl5Tree480_t0_b3_n39 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c40 chk_kl5Tree480_t0_b3_c41 chk_kl5Tree480_t0_b3_c42 chk_kl5Tree480_t0_b3_c43 chk_kl5Tree480_t0_b3_c44
private theorem chk_kl5Tree480_t0_b3_c46 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 278 3125 kl5Tree480_t0_b3_c46 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c47 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 903 3125 kl5Tree480_t0_b3_c47 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c48 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1528 3125 kl5Tree480_t0_b3_c48 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c49 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2153 3125 kl5Tree480_t0_b3_c49 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c50 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2778 3125 kl5Tree480_t0_b3_c50 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n45 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 278 625 kl5Tree480_t0_b3_n45 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c46 chk_kl5Tree480_t0_b3_c47 chk_kl5Tree480_t0_b3_c48 chk_kl5Tree480_t0_b3_c49 chk_kl5Tree480_t0_b3_c50
private theorem chk_kl5Tree480_t0_b3_c52 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 403 3125 kl5Tree480_t0_b3_c52 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c53 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1028 3125 kl5Tree480_t0_b3_c53 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c54 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1653 3125 kl5Tree480_t0_b3_c54 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c55 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2278 3125 kl5Tree480_t0_b3_c55 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c56 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2903 3125 kl5Tree480_t0_b3_c56 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n51 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 403 625 kl5Tree480_t0_b3_n51 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c52 chk_kl5Tree480_t0_b3_c53 chk_kl5Tree480_t0_b3_c54 chk_kl5Tree480_t0_b3_c55 chk_kl5Tree480_t0_b3_c56
private theorem chk_kl5Tree480_t0_b3_c58 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 528 3125 kl5Tree480_t0_b3_c58 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c59 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1153 3125 kl5Tree480_t0_b3_c59 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c60 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1778 3125 kl5Tree480_t0_b3_c60 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c61 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2403 3125 kl5Tree480_t0_b3_c61 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c62 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 3028 3125 kl5Tree480_t0_b3_c62 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n57 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 528 625 kl5Tree480_t0_b3_n57 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c58 chk_kl5Tree480_t0_b3_c59 chk_kl5Tree480_t0_b3_c60 chk_kl5Tree480_t0_b3_c61 chk_kl5Tree480_t0_b3_c62
private theorem chk_kl5Tree480_t0_b3_n32 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 3 28 125 kl5Tree480_t0_b3_n32 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_n33 chk_kl5Tree480_t0_b3_n39 chk_kl5Tree480_t0_b3_n45 chk_kl5Tree480_t0_b3_n51 chk_kl5Tree480_t0_b3_n57
private theorem chk_kl5Tree480_t0_b3_c65 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 53 3125 kl5Tree480_t0_b3_c65 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c66 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 678 3125 kl5Tree480_t0_b3_c66 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c67 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1303 3125 kl5Tree480_t0_b3_c67 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c68 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1928 3125 kl5Tree480_t0_b3_c68 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c69 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2553 3125 kl5Tree480_t0_b3_c69 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n64 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 53 625 kl5Tree480_t0_b3_n64 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c65 chk_kl5Tree480_t0_b3_c66 chk_kl5Tree480_t0_b3_c67 chk_kl5Tree480_t0_b3_c68 chk_kl5Tree480_t0_b3_c69
private theorem chk_kl5Tree480_t0_b3_c71 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 178 3125 kl5Tree480_t0_b3_c71 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c72 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 803 3125 kl5Tree480_t0_b3_c72 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c73 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1428 3125 kl5Tree480_t0_b3_c73 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c74 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2053 3125 kl5Tree480_t0_b3_c74 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c75 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2678 3125 kl5Tree480_t0_b3_c75 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n70 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 178 625 kl5Tree480_t0_b3_n70 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c71 chk_kl5Tree480_t0_b3_c72 chk_kl5Tree480_t0_b3_c73 chk_kl5Tree480_t0_b3_c74 chk_kl5Tree480_t0_b3_c75
private theorem chk_kl5Tree480_t0_b3_c77 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 303 3125 kl5Tree480_t0_b3_c77 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c78 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 928 3125 kl5Tree480_t0_b3_c78 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c79 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1553 3125 kl5Tree480_t0_b3_c79 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c80 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2178 3125 kl5Tree480_t0_b3_c80 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c81 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2803 3125 kl5Tree480_t0_b3_c81 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n76 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 303 625 kl5Tree480_t0_b3_n76 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c77 chk_kl5Tree480_t0_b3_c78 chk_kl5Tree480_t0_b3_c79 chk_kl5Tree480_t0_b3_c80 chk_kl5Tree480_t0_b3_c81
private theorem chk_kl5Tree480_t0_b3_c83 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 428 3125 kl5Tree480_t0_b3_c83 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c84 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1053 3125 kl5Tree480_t0_b3_c84 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c85 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1678 3125 kl5Tree480_t0_b3_c85 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c86 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2303 3125 kl5Tree480_t0_b3_c86 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c87 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2928 3125 kl5Tree480_t0_b3_c87 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n82 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 428 625 kl5Tree480_t0_b3_n82 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c83 chk_kl5Tree480_t0_b3_c84 chk_kl5Tree480_t0_b3_c85 chk_kl5Tree480_t0_b3_c86 chk_kl5Tree480_t0_b3_c87
private theorem chk_kl5Tree480_t0_b3_c89 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 553 3125 kl5Tree480_t0_b3_c89 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c90 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1178 3125 kl5Tree480_t0_b3_c90 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c91 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1803 3125 kl5Tree480_t0_b3_c91 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c92 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2428 3125 kl5Tree480_t0_b3_c92 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c93 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 3053 3125 kl5Tree480_t0_b3_c93 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n88 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 553 625 kl5Tree480_t0_b3_n88 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c89 chk_kl5Tree480_t0_b3_c90 chk_kl5Tree480_t0_b3_c91 chk_kl5Tree480_t0_b3_c92 chk_kl5Tree480_t0_b3_c93
private theorem chk_kl5Tree480_t0_b3_n63 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 3 53 125 kl5Tree480_t0_b3_n63 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_n64 chk_kl5Tree480_t0_b3_n70 chk_kl5Tree480_t0_b3_n76 chk_kl5Tree480_t0_b3_n82 chk_kl5Tree480_t0_b3_n88
private theorem chk_kl5Tree480_t0_b3_c96 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 78 3125 kl5Tree480_t0_b3_c96 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c97 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 703 3125 kl5Tree480_t0_b3_c97 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c98 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1328 3125 kl5Tree480_t0_b3_c98 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c99 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1953 3125 kl5Tree480_t0_b3_c99 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c100 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2578 3125 kl5Tree480_t0_b3_c100 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n95 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 78 625 kl5Tree480_t0_b3_n95 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c96 chk_kl5Tree480_t0_b3_c97 chk_kl5Tree480_t0_b3_c98 chk_kl5Tree480_t0_b3_c99 chk_kl5Tree480_t0_b3_c100
private theorem chk_kl5Tree480_t0_b3_c102 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 203 3125 kl5Tree480_t0_b3_c102 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c103 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 828 3125 kl5Tree480_t0_b3_c103 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c104 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1453 3125 kl5Tree480_t0_b3_c104 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c105 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2078 3125 kl5Tree480_t0_b3_c105 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c106 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2703 3125 kl5Tree480_t0_b3_c106 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n101 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 203 625 kl5Tree480_t0_b3_n101 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c102 chk_kl5Tree480_t0_b3_c103 chk_kl5Tree480_t0_b3_c104 chk_kl5Tree480_t0_b3_c105 chk_kl5Tree480_t0_b3_c106
private theorem chk_kl5Tree480_t0_b3_c108 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 328 3125 kl5Tree480_t0_b3_c108 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c109 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 953 3125 kl5Tree480_t0_b3_c109 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c110 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1578 3125 kl5Tree480_t0_b3_c110 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c111 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2203 3125 kl5Tree480_t0_b3_c111 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c112 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2828 3125 kl5Tree480_t0_b3_c112 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n107 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 328 625 kl5Tree480_t0_b3_n107 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c108 chk_kl5Tree480_t0_b3_c109 chk_kl5Tree480_t0_b3_c110 chk_kl5Tree480_t0_b3_c111 chk_kl5Tree480_t0_b3_c112
private theorem chk_kl5Tree480_t0_b3_c114 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 453 3125 kl5Tree480_t0_b3_c114 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c115 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1078 3125 kl5Tree480_t0_b3_c115 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c116 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1703 3125 kl5Tree480_t0_b3_c116 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c117 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2328 3125 kl5Tree480_t0_b3_c117 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c118 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2953 3125 kl5Tree480_t0_b3_c118 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n113 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 453 625 kl5Tree480_t0_b3_n113 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c114 chk_kl5Tree480_t0_b3_c115 chk_kl5Tree480_t0_b3_c116 chk_kl5Tree480_t0_b3_c117 chk_kl5Tree480_t0_b3_c118
private theorem chk_kl5Tree480_t0_b3_c120 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 578 3125 kl5Tree480_t0_b3_c120 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c121 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1203 3125 kl5Tree480_t0_b3_c121 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c122 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1828 3125 kl5Tree480_t0_b3_c122 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c123 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2453 3125 kl5Tree480_t0_b3_c123 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c124 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 3078 3125 kl5Tree480_t0_b3_c124 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n119 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 578 625 kl5Tree480_t0_b3_n119 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c120 chk_kl5Tree480_t0_b3_c121 chk_kl5Tree480_t0_b3_c122 chk_kl5Tree480_t0_b3_c123 chk_kl5Tree480_t0_b3_c124
private theorem chk_kl5Tree480_t0_b3_n94 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 3 78 125 kl5Tree480_t0_b3_n94 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_n95 chk_kl5Tree480_t0_b3_n101 chk_kl5Tree480_t0_b3_n107 chk_kl5Tree480_t0_b3_n113 chk_kl5Tree480_t0_b3_n119
private theorem chk_kl5Tree480_t0_b3_c127 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 103 3125 kl5Tree480_t0_b3_c127 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c128 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 728 3125 kl5Tree480_t0_b3_c128 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c129 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1353 3125 kl5Tree480_t0_b3_c129 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c130 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1978 3125 kl5Tree480_t0_b3_c130 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c131 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2603 3125 kl5Tree480_t0_b3_c131 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n126 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 103 625 kl5Tree480_t0_b3_n126 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c127 chk_kl5Tree480_t0_b3_c128 chk_kl5Tree480_t0_b3_c129 chk_kl5Tree480_t0_b3_c130 chk_kl5Tree480_t0_b3_c131
private theorem chk_kl5Tree480_t0_b3_c133 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 228 3125 kl5Tree480_t0_b3_c133 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c134 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 853 3125 kl5Tree480_t0_b3_c134 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c135 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1478 3125 kl5Tree480_t0_b3_c135 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c136 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2103 3125 kl5Tree480_t0_b3_c136 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c137 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2728 3125 kl5Tree480_t0_b3_c137 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n132 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 228 625 kl5Tree480_t0_b3_n132 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c133 chk_kl5Tree480_t0_b3_c134 chk_kl5Tree480_t0_b3_c135 chk_kl5Tree480_t0_b3_c136 chk_kl5Tree480_t0_b3_c137
private theorem chk_kl5Tree480_t0_b3_c139 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 353 3125 kl5Tree480_t0_b3_c139 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c140 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 978 3125 kl5Tree480_t0_b3_c140 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c141 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1603 3125 kl5Tree480_t0_b3_c141 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c142 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2228 3125 kl5Tree480_t0_b3_c142 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c143 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2853 3125 kl5Tree480_t0_b3_c143 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n138 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 353 625 kl5Tree480_t0_b3_n138 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c139 chk_kl5Tree480_t0_b3_c140 chk_kl5Tree480_t0_b3_c141 chk_kl5Tree480_t0_b3_c142 chk_kl5Tree480_t0_b3_c143
private theorem chk_kl5Tree480_t0_b3_c145 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 478 3125 kl5Tree480_t0_b3_c145 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c146 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1103 3125 kl5Tree480_t0_b3_c146 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c147 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1728 3125 kl5Tree480_t0_b3_c147 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c148 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2353 3125 kl5Tree480_t0_b3_c148 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c149 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2978 3125 kl5Tree480_t0_b3_c149 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n144 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 478 625 kl5Tree480_t0_b3_n144 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c145 chk_kl5Tree480_t0_b3_c146 chk_kl5Tree480_t0_b3_c147 chk_kl5Tree480_t0_b3_c148 chk_kl5Tree480_t0_b3_c149
private theorem chk_kl5Tree480_t0_b3_c151 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 603 3125 kl5Tree480_t0_b3_c151 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c152 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1228 3125 kl5Tree480_t0_b3_c152 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c153 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1853 3125 kl5Tree480_t0_b3_c153 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c154 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2478 3125 kl5Tree480_t0_b3_c154 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c155 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 3103 3125 kl5Tree480_t0_b3_c155 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n150 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 603 625 kl5Tree480_t0_b3_n150 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c151 chk_kl5Tree480_t0_b3_c152 chk_kl5Tree480_t0_b3_c153 chk_kl5Tree480_t0_b3_c154 chk_kl5Tree480_t0_b3_c155
private theorem chk_kl5Tree480_t0_b3_n125 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 3 103 125 kl5Tree480_t0_b3_n125 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_n126 chk_kl5Tree480_t0_b3_n132 chk_kl5Tree480_t0_b3_n138 chk_kl5Tree480_t0_b3_n144 chk_kl5Tree480_t0_b3_n150
private theorem chk_kl5Tree480_t0_b3_n0 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 2 3 25 kl5Tree480_t0_b3_n0 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_n1 chk_kl5Tree480_t0_b3_n32 chk_kl5Tree480_t0_b3_n63 chk_kl5Tree480_t0_b3_n94 chk_kl5Tree480_t0_b3_n125
private theorem chk_kl5Tree480_t0_b3_c159 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 8 3125 kl5Tree480_t0_b3_c159 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c160 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 633 3125 kl5Tree480_t0_b3_c160 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c161 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1258 3125 kl5Tree480_t0_b3_c161 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c162 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1883 3125 kl5Tree480_t0_b3_c162 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c163 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2508 3125 kl5Tree480_t0_b3_c163 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n158 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 8 625 kl5Tree480_t0_b3_n158 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c159 chk_kl5Tree480_t0_b3_c160 chk_kl5Tree480_t0_b3_c161 chk_kl5Tree480_t0_b3_c162 chk_kl5Tree480_t0_b3_c163
private theorem chk_kl5Tree480_t0_b3_c165 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 133 3125 kl5Tree480_t0_b3_c165 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c166 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 758 3125 kl5Tree480_t0_b3_c166 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c167 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1383 3125 kl5Tree480_t0_b3_c167 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c168 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2008 3125 kl5Tree480_t0_b3_c168 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c169 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2633 3125 kl5Tree480_t0_b3_c169 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n164 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 133 625 kl5Tree480_t0_b3_n164 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c165 chk_kl5Tree480_t0_b3_c166 chk_kl5Tree480_t0_b3_c167 chk_kl5Tree480_t0_b3_c168 chk_kl5Tree480_t0_b3_c169
private theorem chk_kl5Tree480_t0_b3_c171 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 258 3125 kl5Tree480_t0_b3_c171 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c172 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 883 3125 kl5Tree480_t0_b3_c172 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c173 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1508 3125 kl5Tree480_t0_b3_c173 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c174 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2133 3125 kl5Tree480_t0_b3_c174 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c175 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2758 3125 kl5Tree480_t0_b3_c175 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n170 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 258 625 kl5Tree480_t0_b3_n170 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c171 chk_kl5Tree480_t0_b3_c172 chk_kl5Tree480_t0_b3_c173 chk_kl5Tree480_t0_b3_c174 chk_kl5Tree480_t0_b3_c175
private theorem chk_kl5Tree480_t0_b3_c177 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 383 3125 kl5Tree480_t0_b3_c177 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c178 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1008 3125 kl5Tree480_t0_b3_c178 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c179 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1633 3125 kl5Tree480_t0_b3_c179 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c180 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2258 3125 kl5Tree480_t0_b3_c180 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c181 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2883 3125 kl5Tree480_t0_b3_c181 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n176 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 383 625 kl5Tree480_t0_b3_n176 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c177 chk_kl5Tree480_t0_b3_c178 chk_kl5Tree480_t0_b3_c179 chk_kl5Tree480_t0_b3_c180 chk_kl5Tree480_t0_b3_c181
private theorem chk_kl5Tree480_t0_b3_c183 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 508 3125 kl5Tree480_t0_b3_c183 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c184 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1133 3125 kl5Tree480_t0_b3_c184 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c185 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1758 3125 kl5Tree480_t0_b3_c185 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c186 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2383 3125 kl5Tree480_t0_b3_c186 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c187 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 3008 3125 kl5Tree480_t0_b3_c187 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n182 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 508 625 kl5Tree480_t0_b3_n182 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c183 chk_kl5Tree480_t0_b3_c184 chk_kl5Tree480_t0_b3_c185 chk_kl5Tree480_t0_b3_c186 chk_kl5Tree480_t0_b3_c187
private theorem chk_kl5Tree480_t0_b3_n157 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 3 8 125 kl5Tree480_t0_b3_n157 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_n158 chk_kl5Tree480_t0_b3_n164 chk_kl5Tree480_t0_b3_n170 chk_kl5Tree480_t0_b3_n176 chk_kl5Tree480_t0_b3_n182
private theorem chk_kl5Tree480_t0_b3_c190 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 33 3125 kl5Tree480_t0_b3_c190 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c191 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 658 3125 kl5Tree480_t0_b3_c191 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c192 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1283 3125 kl5Tree480_t0_b3_c192 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c193 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1908 3125 kl5Tree480_t0_b3_c193 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c194 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2533 3125 kl5Tree480_t0_b3_c194 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n189 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 33 625 kl5Tree480_t0_b3_n189 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c190 chk_kl5Tree480_t0_b3_c191 chk_kl5Tree480_t0_b3_c192 chk_kl5Tree480_t0_b3_c193 chk_kl5Tree480_t0_b3_c194
private theorem chk_kl5Tree480_t0_b3_c196 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 158 3125 kl5Tree480_t0_b3_c196 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c197 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 783 3125 kl5Tree480_t0_b3_c197 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c198 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1408 3125 kl5Tree480_t0_b3_c198 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c199 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2033 3125 kl5Tree480_t0_b3_c199 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c200 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2658 3125 kl5Tree480_t0_b3_c200 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n195 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 158 625 kl5Tree480_t0_b3_n195 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c196 chk_kl5Tree480_t0_b3_c197 chk_kl5Tree480_t0_b3_c198 chk_kl5Tree480_t0_b3_c199 chk_kl5Tree480_t0_b3_c200
private theorem chk_kl5Tree480_t0_b3_c202 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 283 3125 kl5Tree480_t0_b3_c202 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c203 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 908 3125 kl5Tree480_t0_b3_c203 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c204 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1533 3125 kl5Tree480_t0_b3_c204 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c205 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2158 3125 kl5Tree480_t0_b3_c205 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c206 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2783 3125 kl5Tree480_t0_b3_c206 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n201 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 283 625 kl5Tree480_t0_b3_n201 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c202 chk_kl5Tree480_t0_b3_c203 chk_kl5Tree480_t0_b3_c204 chk_kl5Tree480_t0_b3_c205 chk_kl5Tree480_t0_b3_c206
private theorem chk_kl5Tree480_t0_b3_c208 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 408 3125 kl5Tree480_t0_b3_c208 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c209 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1033 3125 kl5Tree480_t0_b3_c209 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c210 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1658 3125 kl5Tree480_t0_b3_c210 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c211 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2283 3125 kl5Tree480_t0_b3_c211 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c212 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2908 3125 kl5Tree480_t0_b3_c212 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n207 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 408 625 kl5Tree480_t0_b3_n207 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c208 chk_kl5Tree480_t0_b3_c209 chk_kl5Tree480_t0_b3_c210 chk_kl5Tree480_t0_b3_c211 chk_kl5Tree480_t0_b3_c212
private theorem chk_kl5Tree480_t0_b3_c214 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 533 3125 kl5Tree480_t0_b3_c214 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c215 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1158 3125 kl5Tree480_t0_b3_c215 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c216 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1783 3125 kl5Tree480_t0_b3_c216 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c217 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2408 3125 kl5Tree480_t0_b3_c217 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c218 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 3033 3125 kl5Tree480_t0_b3_c218 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n213 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 533 625 kl5Tree480_t0_b3_n213 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c214 chk_kl5Tree480_t0_b3_c215 chk_kl5Tree480_t0_b3_c216 chk_kl5Tree480_t0_b3_c217 chk_kl5Tree480_t0_b3_c218
private theorem chk_kl5Tree480_t0_b3_n188 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 3 33 125 kl5Tree480_t0_b3_n188 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_n189 chk_kl5Tree480_t0_b3_n195 chk_kl5Tree480_t0_b3_n201 chk_kl5Tree480_t0_b3_n207 chk_kl5Tree480_t0_b3_n213
private theorem chk_kl5Tree480_t0_b3_c221 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 58 3125 kl5Tree480_t0_b3_c221 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c222 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 683 3125 kl5Tree480_t0_b3_c222 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c223 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1308 3125 kl5Tree480_t0_b3_c223 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c224 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1933 3125 kl5Tree480_t0_b3_c224 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c225 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2558 3125 kl5Tree480_t0_b3_c225 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n220 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 58 625 kl5Tree480_t0_b3_n220 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c221 chk_kl5Tree480_t0_b3_c222 chk_kl5Tree480_t0_b3_c223 chk_kl5Tree480_t0_b3_c224 chk_kl5Tree480_t0_b3_c225
private theorem chk_kl5Tree480_t0_b3_c227 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 183 3125 kl5Tree480_t0_b3_c227 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c228 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 808 3125 kl5Tree480_t0_b3_c228 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c229 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1433 3125 kl5Tree480_t0_b3_c229 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c230 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2058 3125 kl5Tree480_t0_b3_c230 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c231 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2683 3125 kl5Tree480_t0_b3_c231 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n226 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 183 625 kl5Tree480_t0_b3_n226 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c227 chk_kl5Tree480_t0_b3_c228 chk_kl5Tree480_t0_b3_c229 chk_kl5Tree480_t0_b3_c230 chk_kl5Tree480_t0_b3_c231
private theorem chk_kl5Tree480_t0_b3_c233 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 308 3125 kl5Tree480_t0_b3_c233 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c234 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 933 3125 kl5Tree480_t0_b3_c234 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c235 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1558 3125 kl5Tree480_t0_b3_c235 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c236 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2183 3125 kl5Tree480_t0_b3_c236 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c237 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2808 3125 kl5Tree480_t0_b3_c237 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n232 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 308 625 kl5Tree480_t0_b3_n232 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c233 chk_kl5Tree480_t0_b3_c234 chk_kl5Tree480_t0_b3_c235 chk_kl5Tree480_t0_b3_c236 chk_kl5Tree480_t0_b3_c237
private theorem chk_kl5Tree480_t0_b3_c239 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 433 3125 kl5Tree480_t0_b3_c239 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c240 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1058 3125 kl5Tree480_t0_b3_c240 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c241 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1683 3125 kl5Tree480_t0_b3_c241 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c242 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2308 3125 kl5Tree480_t0_b3_c242 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c243 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2933 3125 kl5Tree480_t0_b3_c243 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n238 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 433 625 kl5Tree480_t0_b3_n238 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c239 chk_kl5Tree480_t0_b3_c240 chk_kl5Tree480_t0_b3_c241 chk_kl5Tree480_t0_b3_c242 chk_kl5Tree480_t0_b3_c243
private theorem chk_kl5Tree480_t0_b3_c245 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 558 3125 kl5Tree480_t0_b3_c245 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c246 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1183 3125 kl5Tree480_t0_b3_c246 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c247 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1808 3125 kl5Tree480_t0_b3_c247 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c248 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2433 3125 kl5Tree480_t0_b3_c248 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c249 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 3058 3125 kl5Tree480_t0_b3_c249 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n244 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 558 625 kl5Tree480_t0_b3_n244 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c245 chk_kl5Tree480_t0_b3_c246 chk_kl5Tree480_t0_b3_c247 chk_kl5Tree480_t0_b3_c248 chk_kl5Tree480_t0_b3_c249
private theorem chk_kl5Tree480_t0_b3_n219 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 3 58 125 kl5Tree480_t0_b3_n219 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_n220 chk_kl5Tree480_t0_b3_n226 chk_kl5Tree480_t0_b3_n232 chk_kl5Tree480_t0_b3_n238 chk_kl5Tree480_t0_b3_n244
private theorem chk_kl5Tree480_t0_b3_c251 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 83 625 kl5Tree480_t0_b3_c251 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c253 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 208 3125 kl5Tree480_t0_b3_c253 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c254 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 833 3125 kl5Tree480_t0_b3_c254 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c255 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1458 3125 kl5Tree480_t0_b3_c255 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c256 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2083 3125 kl5Tree480_t0_b3_c256 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c257 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2708 3125 kl5Tree480_t0_b3_c257 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n252 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 208 625 kl5Tree480_t0_b3_n252 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c253 chk_kl5Tree480_t0_b3_c254 chk_kl5Tree480_t0_b3_c255 chk_kl5Tree480_t0_b3_c256 chk_kl5Tree480_t0_b3_c257
private theorem chk_kl5Tree480_t0_b3_c259 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 333 3125 kl5Tree480_t0_b3_c259 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c260 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 958 3125 kl5Tree480_t0_b3_c260 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c261 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1583 3125 kl5Tree480_t0_b3_c261 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c262 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2208 3125 kl5Tree480_t0_b3_c262 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c263 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2833 3125 kl5Tree480_t0_b3_c263 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n258 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 333 625 kl5Tree480_t0_b3_n258 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c259 chk_kl5Tree480_t0_b3_c260 chk_kl5Tree480_t0_b3_c261 chk_kl5Tree480_t0_b3_c262 chk_kl5Tree480_t0_b3_c263
private theorem chk_kl5Tree480_t0_b3_c265 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 458 3125 kl5Tree480_t0_b3_c265 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c266 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1083 3125 kl5Tree480_t0_b3_c266 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c267 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1708 3125 kl5Tree480_t0_b3_c267 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c268 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2333 3125 kl5Tree480_t0_b3_c268 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c269 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2958 3125 kl5Tree480_t0_b3_c269 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n264 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 458 625 kl5Tree480_t0_b3_n264 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c265 chk_kl5Tree480_t0_b3_c266 chk_kl5Tree480_t0_b3_c267 chk_kl5Tree480_t0_b3_c268 chk_kl5Tree480_t0_b3_c269
private theorem chk_kl5Tree480_t0_b3_c271 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 583 3125 kl5Tree480_t0_b3_c271 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c272 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1208 3125 kl5Tree480_t0_b3_c272 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c273 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1833 3125 kl5Tree480_t0_b3_c273 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c274 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2458 3125 kl5Tree480_t0_b3_c274 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c275 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 3083 3125 kl5Tree480_t0_b3_c275 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n270 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 583 625 kl5Tree480_t0_b3_n270 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c271 chk_kl5Tree480_t0_b3_c272 chk_kl5Tree480_t0_b3_c273 chk_kl5Tree480_t0_b3_c274 chk_kl5Tree480_t0_b3_c275
private theorem chk_kl5Tree480_t0_b3_n250 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 3 83 125 kl5Tree480_t0_b3_n250 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c251 chk_kl5Tree480_t0_b3_n252 chk_kl5Tree480_t0_b3_n258 chk_kl5Tree480_t0_b3_n264 chk_kl5Tree480_t0_b3_n270
private theorem chk_kl5Tree480_t0_b3_c278 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 108 3125 kl5Tree480_t0_b3_c278 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c279 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 733 3125 kl5Tree480_t0_b3_c279 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c280 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1358 3125 kl5Tree480_t0_b3_c280 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c281 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1983 3125 kl5Tree480_t0_b3_c281 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c282 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2608 3125 kl5Tree480_t0_b3_c282 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n277 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 108 625 kl5Tree480_t0_b3_n277 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c278 chk_kl5Tree480_t0_b3_c279 chk_kl5Tree480_t0_b3_c280 chk_kl5Tree480_t0_b3_c281 chk_kl5Tree480_t0_b3_c282
private theorem chk_kl5Tree480_t0_b3_c284 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 233 3125 kl5Tree480_t0_b3_c284 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c285 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 858 3125 kl5Tree480_t0_b3_c285 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c286 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1483 3125 kl5Tree480_t0_b3_c286 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c287 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2108 3125 kl5Tree480_t0_b3_c287 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c288 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2733 3125 kl5Tree480_t0_b3_c288 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n283 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 233 625 kl5Tree480_t0_b3_n283 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c284 chk_kl5Tree480_t0_b3_c285 chk_kl5Tree480_t0_b3_c286 chk_kl5Tree480_t0_b3_c287 chk_kl5Tree480_t0_b3_c288
private theorem chk_kl5Tree480_t0_b3_c290 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 358 3125 kl5Tree480_t0_b3_c290 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c291 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 983 3125 kl5Tree480_t0_b3_c291 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c292 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1608 3125 kl5Tree480_t0_b3_c292 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c293 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2233 3125 kl5Tree480_t0_b3_c293 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c294 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2858 3125 kl5Tree480_t0_b3_c294 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n289 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 358 625 kl5Tree480_t0_b3_n289 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c290 chk_kl5Tree480_t0_b3_c291 chk_kl5Tree480_t0_b3_c292 chk_kl5Tree480_t0_b3_c293 chk_kl5Tree480_t0_b3_c294
private theorem chk_kl5Tree480_t0_b3_c296 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 483 3125 kl5Tree480_t0_b3_c296 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c297 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1108 3125 kl5Tree480_t0_b3_c297 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c298 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1733 3125 kl5Tree480_t0_b3_c298 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c299 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2358 3125 kl5Tree480_t0_b3_c299 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c300 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2983 3125 kl5Tree480_t0_b3_c300 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n295 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 483 625 kl5Tree480_t0_b3_n295 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c296 chk_kl5Tree480_t0_b3_c297 chk_kl5Tree480_t0_b3_c298 chk_kl5Tree480_t0_b3_c299 chk_kl5Tree480_t0_b3_c300
private theorem chk_kl5Tree480_t0_b3_c302 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 608 3125 kl5Tree480_t0_b3_c302 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c303 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1233 3125 kl5Tree480_t0_b3_c303 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c304 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1858 3125 kl5Tree480_t0_b3_c304 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c305 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2483 3125 kl5Tree480_t0_b3_c305 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c306 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 3108 3125 kl5Tree480_t0_b3_c306 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n301 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 608 625 kl5Tree480_t0_b3_n301 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c302 chk_kl5Tree480_t0_b3_c303 chk_kl5Tree480_t0_b3_c304 chk_kl5Tree480_t0_b3_c305 chk_kl5Tree480_t0_b3_c306
private theorem chk_kl5Tree480_t0_b3_n276 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 3 108 125 kl5Tree480_t0_b3_n276 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_n277 chk_kl5Tree480_t0_b3_n283 chk_kl5Tree480_t0_b3_n289 chk_kl5Tree480_t0_b3_n295 chk_kl5Tree480_t0_b3_n301
private theorem chk_kl5Tree480_t0_b3_n156 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 2 8 25 kl5Tree480_t0_b3_n156 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_n157 chk_kl5Tree480_t0_b3_n188 chk_kl5Tree480_t0_b3_n219 chk_kl5Tree480_t0_b3_n250 chk_kl5Tree480_t0_b3_n276
private theorem chk_kl5Tree480_t0_b3_c310 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 13 3125 kl5Tree480_t0_b3_c310 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c311 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 638 3125 kl5Tree480_t0_b3_c311 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c312 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1263 3125 kl5Tree480_t0_b3_c312 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c313 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1888 3125 kl5Tree480_t0_b3_c313 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c314 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2513 3125 kl5Tree480_t0_b3_c314 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n309 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 13 625 kl5Tree480_t0_b3_n309 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c310 chk_kl5Tree480_t0_b3_c311 chk_kl5Tree480_t0_b3_c312 chk_kl5Tree480_t0_b3_c313 chk_kl5Tree480_t0_b3_c314
private theorem chk_kl5Tree480_t0_b3_c316 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 138 3125 kl5Tree480_t0_b3_c316 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c317 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 763 3125 kl5Tree480_t0_b3_c317 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c318 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1388 3125 kl5Tree480_t0_b3_c318 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c319 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2013 3125 kl5Tree480_t0_b3_c319 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c320 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2638 3125 kl5Tree480_t0_b3_c320 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n315 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 138 625 kl5Tree480_t0_b3_n315 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c316 chk_kl5Tree480_t0_b3_c317 chk_kl5Tree480_t0_b3_c318 chk_kl5Tree480_t0_b3_c319 chk_kl5Tree480_t0_b3_c320
private theorem chk_kl5Tree480_t0_b3_c322 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 263 3125 kl5Tree480_t0_b3_c322 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c323 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 888 3125 kl5Tree480_t0_b3_c323 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c324 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1513 3125 kl5Tree480_t0_b3_c324 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c325 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2138 3125 kl5Tree480_t0_b3_c325 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c326 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2763 3125 kl5Tree480_t0_b3_c326 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n321 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 263 625 kl5Tree480_t0_b3_n321 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c322 chk_kl5Tree480_t0_b3_c323 chk_kl5Tree480_t0_b3_c324 chk_kl5Tree480_t0_b3_c325 chk_kl5Tree480_t0_b3_c326
private theorem chk_kl5Tree480_t0_b3_c328 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 388 3125 kl5Tree480_t0_b3_c328 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c329 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1013 3125 kl5Tree480_t0_b3_c329 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c330 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1638 3125 kl5Tree480_t0_b3_c330 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c331 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2263 3125 kl5Tree480_t0_b3_c331 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c332 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2888 3125 kl5Tree480_t0_b3_c332 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n327 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 388 625 kl5Tree480_t0_b3_n327 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c328 chk_kl5Tree480_t0_b3_c329 chk_kl5Tree480_t0_b3_c330 chk_kl5Tree480_t0_b3_c331 chk_kl5Tree480_t0_b3_c332
private theorem chk_kl5Tree480_t0_b3_c334 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 513 3125 kl5Tree480_t0_b3_c334 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c335 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1138 3125 kl5Tree480_t0_b3_c335 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c336 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1763 3125 kl5Tree480_t0_b3_c336 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c337 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2388 3125 kl5Tree480_t0_b3_c337 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c338 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 3013 3125 kl5Tree480_t0_b3_c338 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n333 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 513 625 kl5Tree480_t0_b3_n333 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c334 chk_kl5Tree480_t0_b3_c335 chk_kl5Tree480_t0_b3_c336 chk_kl5Tree480_t0_b3_c337 chk_kl5Tree480_t0_b3_c338
private theorem chk_kl5Tree480_t0_b3_n308 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 3 13 125 kl5Tree480_t0_b3_n308 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_n309 chk_kl5Tree480_t0_b3_n315 chk_kl5Tree480_t0_b3_n321 chk_kl5Tree480_t0_b3_n327 chk_kl5Tree480_t0_b3_n333
private theorem chk_kl5Tree480_t0_b3_c341 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 38 3125 kl5Tree480_t0_b3_c341 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c342 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 663 3125 kl5Tree480_t0_b3_c342 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c343 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1288 3125 kl5Tree480_t0_b3_c343 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c344 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1913 3125 kl5Tree480_t0_b3_c344 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c345 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2538 3125 kl5Tree480_t0_b3_c345 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n340 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 38 625 kl5Tree480_t0_b3_n340 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c341 chk_kl5Tree480_t0_b3_c342 chk_kl5Tree480_t0_b3_c343 chk_kl5Tree480_t0_b3_c344 chk_kl5Tree480_t0_b3_c345
private theorem chk_kl5Tree480_t0_b3_c347 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 163 3125 kl5Tree480_t0_b3_c347 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c348 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 788 3125 kl5Tree480_t0_b3_c348 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c349 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1413 3125 kl5Tree480_t0_b3_c349 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c350 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2038 3125 kl5Tree480_t0_b3_c350 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c351 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2663 3125 kl5Tree480_t0_b3_c351 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n346 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 163 625 kl5Tree480_t0_b3_n346 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c347 chk_kl5Tree480_t0_b3_c348 chk_kl5Tree480_t0_b3_c349 chk_kl5Tree480_t0_b3_c350 chk_kl5Tree480_t0_b3_c351
private theorem chk_kl5Tree480_t0_b3_c353 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 288 3125 kl5Tree480_t0_b3_c353 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c354 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 913 3125 kl5Tree480_t0_b3_c354 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c355 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1538 3125 kl5Tree480_t0_b3_c355 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c356 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2163 3125 kl5Tree480_t0_b3_c356 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c357 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2788 3125 kl5Tree480_t0_b3_c357 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n352 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 288 625 kl5Tree480_t0_b3_n352 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c353 chk_kl5Tree480_t0_b3_c354 chk_kl5Tree480_t0_b3_c355 chk_kl5Tree480_t0_b3_c356 chk_kl5Tree480_t0_b3_c357
private theorem chk_kl5Tree480_t0_b3_c359 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 413 3125 kl5Tree480_t0_b3_c359 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c360 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1038 3125 kl5Tree480_t0_b3_c360 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c361 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1663 3125 kl5Tree480_t0_b3_c361 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c362 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2288 3125 kl5Tree480_t0_b3_c362 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c363 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2913 3125 kl5Tree480_t0_b3_c363 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n358 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 413 625 kl5Tree480_t0_b3_n358 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c359 chk_kl5Tree480_t0_b3_c360 chk_kl5Tree480_t0_b3_c361 chk_kl5Tree480_t0_b3_c362 chk_kl5Tree480_t0_b3_c363
private theorem chk_kl5Tree480_t0_b3_c365 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 538 3125 kl5Tree480_t0_b3_c365 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c366 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1163 3125 kl5Tree480_t0_b3_c366 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c367 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1788 3125 kl5Tree480_t0_b3_c367 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c368 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2413 3125 kl5Tree480_t0_b3_c368 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c369 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 3038 3125 kl5Tree480_t0_b3_c369 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n364 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 538 625 kl5Tree480_t0_b3_n364 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c365 chk_kl5Tree480_t0_b3_c366 chk_kl5Tree480_t0_b3_c367 chk_kl5Tree480_t0_b3_c368 chk_kl5Tree480_t0_b3_c369
private theorem chk_kl5Tree480_t0_b3_n339 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 3 38 125 kl5Tree480_t0_b3_n339 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_n340 chk_kl5Tree480_t0_b3_n346 chk_kl5Tree480_t0_b3_n352 chk_kl5Tree480_t0_b3_n358 chk_kl5Tree480_t0_b3_n364
private theorem chk_kl5Tree480_t0_b3_c372 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 63 3125 kl5Tree480_t0_b3_c372 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c373 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 688 3125 kl5Tree480_t0_b3_c373 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c374 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1313 3125 kl5Tree480_t0_b3_c374 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c375 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1938 3125 kl5Tree480_t0_b3_c375 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c376 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2563 3125 kl5Tree480_t0_b3_c376 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n371 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 63 625 kl5Tree480_t0_b3_n371 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c372 chk_kl5Tree480_t0_b3_c373 chk_kl5Tree480_t0_b3_c374 chk_kl5Tree480_t0_b3_c375 chk_kl5Tree480_t0_b3_c376
private theorem chk_kl5Tree480_t0_b3_c378 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 188 3125 kl5Tree480_t0_b3_c378 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c379 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 813 3125 kl5Tree480_t0_b3_c379 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c380 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1438 3125 kl5Tree480_t0_b3_c380 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c381 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2063 3125 kl5Tree480_t0_b3_c381 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c382 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2688 3125 kl5Tree480_t0_b3_c382 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n377 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 188 625 kl5Tree480_t0_b3_n377 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c378 chk_kl5Tree480_t0_b3_c379 chk_kl5Tree480_t0_b3_c380 chk_kl5Tree480_t0_b3_c381 chk_kl5Tree480_t0_b3_c382
private theorem chk_kl5Tree480_t0_b3_c384 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 313 3125 kl5Tree480_t0_b3_c384 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c385 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 938 3125 kl5Tree480_t0_b3_c385 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c386 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1563 3125 kl5Tree480_t0_b3_c386 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c387 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2188 3125 kl5Tree480_t0_b3_c387 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c388 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2813 3125 kl5Tree480_t0_b3_c388 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n383 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 313 625 kl5Tree480_t0_b3_n383 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c384 chk_kl5Tree480_t0_b3_c385 chk_kl5Tree480_t0_b3_c386 chk_kl5Tree480_t0_b3_c387 chk_kl5Tree480_t0_b3_c388
private theorem chk_kl5Tree480_t0_b3_c390 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 438 3125 kl5Tree480_t0_b3_c390 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c391 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1063 3125 kl5Tree480_t0_b3_c391 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c392 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1688 3125 kl5Tree480_t0_b3_c392 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c393 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2313 3125 kl5Tree480_t0_b3_c393 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c394 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2938 3125 kl5Tree480_t0_b3_c394 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n389 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 438 625 kl5Tree480_t0_b3_n389 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c390 chk_kl5Tree480_t0_b3_c391 chk_kl5Tree480_t0_b3_c392 chk_kl5Tree480_t0_b3_c393 chk_kl5Tree480_t0_b3_c394
private theorem chk_kl5Tree480_t0_b3_c396 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 563 3125 kl5Tree480_t0_b3_c396 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c397 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1188 3125 kl5Tree480_t0_b3_c397 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c398 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1813 3125 kl5Tree480_t0_b3_c398 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c399 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2438 3125 kl5Tree480_t0_b3_c399 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c400 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 3063 3125 kl5Tree480_t0_b3_c400 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n395 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 563 625 kl5Tree480_t0_b3_n395 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c396 chk_kl5Tree480_t0_b3_c397 chk_kl5Tree480_t0_b3_c398 chk_kl5Tree480_t0_b3_c399 chk_kl5Tree480_t0_b3_c400
private theorem chk_kl5Tree480_t0_b3_n370 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 3 63 125 kl5Tree480_t0_b3_n370 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_n371 chk_kl5Tree480_t0_b3_n377 chk_kl5Tree480_t0_b3_n383 chk_kl5Tree480_t0_b3_n389 chk_kl5Tree480_t0_b3_n395
private theorem chk_kl5Tree480_t0_b3_c403 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 88 3125 kl5Tree480_t0_b3_c403 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c404 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 713 3125 kl5Tree480_t0_b3_c404 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c405 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1338 3125 kl5Tree480_t0_b3_c405 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c406 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1963 3125 kl5Tree480_t0_b3_c406 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c407 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2588 3125 kl5Tree480_t0_b3_c407 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n402 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 88 625 kl5Tree480_t0_b3_n402 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c403 chk_kl5Tree480_t0_b3_c404 chk_kl5Tree480_t0_b3_c405 chk_kl5Tree480_t0_b3_c406 chk_kl5Tree480_t0_b3_c407
private theorem chk_kl5Tree480_t0_b3_c409 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 213 3125 kl5Tree480_t0_b3_c409 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c410 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 838 3125 kl5Tree480_t0_b3_c410 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c411 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1463 3125 kl5Tree480_t0_b3_c411 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c412 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2088 3125 kl5Tree480_t0_b3_c412 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c413 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2713 3125 kl5Tree480_t0_b3_c413 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n408 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 213 625 kl5Tree480_t0_b3_n408 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c409 chk_kl5Tree480_t0_b3_c410 chk_kl5Tree480_t0_b3_c411 chk_kl5Tree480_t0_b3_c412 chk_kl5Tree480_t0_b3_c413
private theorem chk_kl5Tree480_t0_b3_c415 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 338 3125 kl5Tree480_t0_b3_c415 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c416 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 963 3125 kl5Tree480_t0_b3_c416 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c417 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1588 3125 kl5Tree480_t0_b3_c417 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c418 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2213 3125 kl5Tree480_t0_b3_c418 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c419 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2838 3125 kl5Tree480_t0_b3_c419 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n414 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 338 625 kl5Tree480_t0_b3_n414 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c415 chk_kl5Tree480_t0_b3_c416 chk_kl5Tree480_t0_b3_c417 chk_kl5Tree480_t0_b3_c418 chk_kl5Tree480_t0_b3_c419
private theorem chk_kl5Tree480_t0_b3_c421 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 463 3125 kl5Tree480_t0_b3_c421 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c422 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1088 3125 kl5Tree480_t0_b3_c422 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c423 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1713 3125 kl5Tree480_t0_b3_c423 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c424 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2338 3125 kl5Tree480_t0_b3_c424 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c425 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2963 3125 kl5Tree480_t0_b3_c425 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n420 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 463 625 kl5Tree480_t0_b3_n420 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c421 chk_kl5Tree480_t0_b3_c422 chk_kl5Tree480_t0_b3_c423 chk_kl5Tree480_t0_b3_c424 chk_kl5Tree480_t0_b3_c425
private theorem chk_kl5Tree480_t0_b3_c427 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 588 3125 kl5Tree480_t0_b3_c427 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c428 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1213 3125 kl5Tree480_t0_b3_c428 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c429 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1838 3125 kl5Tree480_t0_b3_c429 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c430 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2463 3125 kl5Tree480_t0_b3_c430 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c431 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 3088 3125 kl5Tree480_t0_b3_c431 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n426 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 588 625 kl5Tree480_t0_b3_n426 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c427 chk_kl5Tree480_t0_b3_c428 chk_kl5Tree480_t0_b3_c429 chk_kl5Tree480_t0_b3_c430 chk_kl5Tree480_t0_b3_c431
private theorem chk_kl5Tree480_t0_b3_n401 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 3 88 125 kl5Tree480_t0_b3_n401 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_n402 chk_kl5Tree480_t0_b3_n408 chk_kl5Tree480_t0_b3_n414 chk_kl5Tree480_t0_b3_n420 chk_kl5Tree480_t0_b3_n426
private theorem chk_kl5Tree480_t0_b3_c434 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 113 3125 kl5Tree480_t0_b3_c434 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c435 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 738 3125 kl5Tree480_t0_b3_c435 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c436 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1363 3125 kl5Tree480_t0_b3_c436 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c437 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1988 3125 kl5Tree480_t0_b3_c437 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c438 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2613 3125 kl5Tree480_t0_b3_c438 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n433 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 113 625 kl5Tree480_t0_b3_n433 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c434 chk_kl5Tree480_t0_b3_c435 chk_kl5Tree480_t0_b3_c436 chk_kl5Tree480_t0_b3_c437 chk_kl5Tree480_t0_b3_c438
private theorem chk_kl5Tree480_t0_b3_c440 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 238 3125 kl5Tree480_t0_b3_c440 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c441 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 863 3125 kl5Tree480_t0_b3_c441 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c442 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1488 3125 kl5Tree480_t0_b3_c442 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c443 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2113 3125 kl5Tree480_t0_b3_c443 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c444 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2738 3125 kl5Tree480_t0_b3_c444 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n439 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 238 625 kl5Tree480_t0_b3_n439 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c440 chk_kl5Tree480_t0_b3_c441 chk_kl5Tree480_t0_b3_c442 chk_kl5Tree480_t0_b3_c443 chk_kl5Tree480_t0_b3_c444
private theorem chk_kl5Tree480_t0_b3_c446 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 363 3125 kl5Tree480_t0_b3_c446 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c447 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 988 3125 kl5Tree480_t0_b3_c447 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c448 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1613 3125 kl5Tree480_t0_b3_c448 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c449 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2238 3125 kl5Tree480_t0_b3_c449 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c450 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2863 3125 kl5Tree480_t0_b3_c450 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n445 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 363 625 kl5Tree480_t0_b3_n445 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c446 chk_kl5Tree480_t0_b3_c447 chk_kl5Tree480_t0_b3_c448 chk_kl5Tree480_t0_b3_c449 chk_kl5Tree480_t0_b3_c450
private theorem chk_kl5Tree480_t0_b3_c452 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 488 3125 kl5Tree480_t0_b3_c452 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c453 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1113 3125 kl5Tree480_t0_b3_c453 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c454 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1738 3125 kl5Tree480_t0_b3_c454 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c455 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2363 3125 kl5Tree480_t0_b3_c455 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c456 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2988 3125 kl5Tree480_t0_b3_c456 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n451 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 488 625 kl5Tree480_t0_b3_n451 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c452 chk_kl5Tree480_t0_b3_c453 chk_kl5Tree480_t0_b3_c454 chk_kl5Tree480_t0_b3_c455 chk_kl5Tree480_t0_b3_c456
private theorem chk_kl5Tree480_t0_b3_c458 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 613 3125 kl5Tree480_t0_b3_c458 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c459 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1238 3125 kl5Tree480_t0_b3_c459 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c460 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1863 3125 kl5Tree480_t0_b3_c460 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c461 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2488 3125 kl5Tree480_t0_b3_c461 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c462 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 3113 3125 kl5Tree480_t0_b3_c462 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n457 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 613 625 kl5Tree480_t0_b3_n457 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c458 chk_kl5Tree480_t0_b3_c459 chk_kl5Tree480_t0_b3_c460 chk_kl5Tree480_t0_b3_c461 chk_kl5Tree480_t0_b3_c462
private theorem chk_kl5Tree480_t0_b3_n432 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 3 113 125 kl5Tree480_t0_b3_n432 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_n433 chk_kl5Tree480_t0_b3_n439 chk_kl5Tree480_t0_b3_n445 chk_kl5Tree480_t0_b3_n451 chk_kl5Tree480_t0_b3_n457
private theorem chk_kl5Tree480_t0_b3_n307 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 2 13 25 kl5Tree480_t0_b3_n307 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_n308 chk_kl5Tree480_t0_b3_n339 chk_kl5Tree480_t0_b3_n370 chk_kl5Tree480_t0_b3_n401 chk_kl5Tree480_t0_b3_n432
private theorem chk_kl5Tree480_t0_b3_c466 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 18 3125 kl5Tree480_t0_b3_c466 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c467 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 643 3125 kl5Tree480_t0_b3_c467 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c468 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1268 3125 kl5Tree480_t0_b3_c468 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c469 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1893 3125 kl5Tree480_t0_b3_c469 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c470 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2518 3125 kl5Tree480_t0_b3_c470 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n465 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 18 625 kl5Tree480_t0_b3_n465 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c466 chk_kl5Tree480_t0_b3_c467 chk_kl5Tree480_t0_b3_c468 chk_kl5Tree480_t0_b3_c469 chk_kl5Tree480_t0_b3_c470
private theorem chk_kl5Tree480_t0_b3_c472 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 143 3125 kl5Tree480_t0_b3_c472 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c473 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 768 3125 kl5Tree480_t0_b3_c473 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c474 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1393 3125 kl5Tree480_t0_b3_c474 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c475 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2018 3125 kl5Tree480_t0_b3_c475 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c476 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2643 3125 kl5Tree480_t0_b3_c476 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n471 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 143 625 kl5Tree480_t0_b3_n471 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c472 chk_kl5Tree480_t0_b3_c473 chk_kl5Tree480_t0_b3_c474 chk_kl5Tree480_t0_b3_c475 chk_kl5Tree480_t0_b3_c476
private theorem chk_kl5Tree480_t0_b3_c478 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 268 3125 kl5Tree480_t0_b3_c478 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c479 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 893 3125 kl5Tree480_t0_b3_c479 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c480 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1518 3125 kl5Tree480_t0_b3_c480 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c481 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2143 3125 kl5Tree480_t0_b3_c481 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c482 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2768 3125 kl5Tree480_t0_b3_c482 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n477 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 268 625 kl5Tree480_t0_b3_n477 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c478 chk_kl5Tree480_t0_b3_c479 chk_kl5Tree480_t0_b3_c480 chk_kl5Tree480_t0_b3_c481 chk_kl5Tree480_t0_b3_c482
private theorem chk_kl5Tree480_t0_b3_c484 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 393 3125 kl5Tree480_t0_b3_c484 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c485 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1018 3125 kl5Tree480_t0_b3_c485 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c486 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1643 3125 kl5Tree480_t0_b3_c486 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c487 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2268 3125 kl5Tree480_t0_b3_c487 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c488 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2893 3125 kl5Tree480_t0_b3_c488 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n483 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 393 625 kl5Tree480_t0_b3_n483 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c484 chk_kl5Tree480_t0_b3_c485 chk_kl5Tree480_t0_b3_c486 chk_kl5Tree480_t0_b3_c487 chk_kl5Tree480_t0_b3_c488
private theorem chk_kl5Tree480_t0_b3_c490 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 518 3125 kl5Tree480_t0_b3_c490 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c491 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1143 3125 kl5Tree480_t0_b3_c491 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c492 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1768 3125 kl5Tree480_t0_b3_c492 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c493 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2393 3125 kl5Tree480_t0_b3_c493 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c494 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 3018 3125 kl5Tree480_t0_b3_c494 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n489 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 518 625 kl5Tree480_t0_b3_n489 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c490 chk_kl5Tree480_t0_b3_c491 chk_kl5Tree480_t0_b3_c492 chk_kl5Tree480_t0_b3_c493 chk_kl5Tree480_t0_b3_c494
private theorem chk_kl5Tree480_t0_b3_n464 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 3 18 125 kl5Tree480_t0_b3_n464 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_n465 chk_kl5Tree480_t0_b3_n471 chk_kl5Tree480_t0_b3_n477 chk_kl5Tree480_t0_b3_n483 chk_kl5Tree480_t0_b3_n489
private theorem chk_kl5Tree480_t0_b3_c497 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 43 3125 kl5Tree480_t0_b3_c497 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c498 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 668 3125 kl5Tree480_t0_b3_c498 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c499 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1293 3125 kl5Tree480_t0_b3_c499 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c500 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1918 3125 kl5Tree480_t0_b3_c500 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c501 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2543 3125 kl5Tree480_t0_b3_c501 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n496 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 43 625 kl5Tree480_t0_b3_n496 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c497 chk_kl5Tree480_t0_b3_c498 chk_kl5Tree480_t0_b3_c499 chk_kl5Tree480_t0_b3_c500 chk_kl5Tree480_t0_b3_c501
private theorem chk_kl5Tree480_t0_b3_c503 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 168 3125 kl5Tree480_t0_b3_c503 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c504 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 793 3125 kl5Tree480_t0_b3_c504 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c505 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1418 3125 kl5Tree480_t0_b3_c505 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c506 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2043 3125 kl5Tree480_t0_b3_c506 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c507 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2668 3125 kl5Tree480_t0_b3_c507 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n502 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 168 625 kl5Tree480_t0_b3_n502 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c503 chk_kl5Tree480_t0_b3_c504 chk_kl5Tree480_t0_b3_c505 chk_kl5Tree480_t0_b3_c506 chk_kl5Tree480_t0_b3_c507
private theorem chk_kl5Tree480_t0_b3_c509 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 293 3125 kl5Tree480_t0_b3_c509 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c510 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 918 3125 kl5Tree480_t0_b3_c510 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c511 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1543 3125 kl5Tree480_t0_b3_c511 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c512 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2168 3125 kl5Tree480_t0_b3_c512 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c513 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2793 3125 kl5Tree480_t0_b3_c513 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n508 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 293 625 kl5Tree480_t0_b3_n508 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c509 chk_kl5Tree480_t0_b3_c510 chk_kl5Tree480_t0_b3_c511 chk_kl5Tree480_t0_b3_c512 chk_kl5Tree480_t0_b3_c513
private theorem chk_kl5Tree480_t0_b3_c515 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 418 3125 kl5Tree480_t0_b3_c515 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c516 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1043 3125 kl5Tree480_t0_b3_c516 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c517 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1668 3125 kl5Tree480_t0_b3_c517 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c518 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2293 3125 kl5Tree480_t0_b3_c518 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c519 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2918 3125 kl5Tree480_t0_b3_c519 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n514 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 418 625 kl5Tree480_t0_b3_n514 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c515 chk_kl5Tree480_t0_b3_c516 chk_kl5Tree480_t0_b3_c517 chk_kl5Tree480_t0_b3_c518 chk_kl5Tree480_t0_b3_c519
private theorem chk_kl5Tree480_t0_b3_c521 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 543 3125 kl5Tree480_t0_b3_c521 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c522 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1168 3125 kl5Tree480_t0_b3_c522 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c523 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1793 3125 kl5Tree480_t0_b3_c523 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c524 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2418 3125 kl5Tree480_t0_b3_c524 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c525 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 3043 3125 kl5Tree480_t0_b3_c525 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n520 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 543 625 kl5Tree480_t0_b3_n520 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c521 chk_kl5Tree480_t0_b3_c522 chk_kl5Tree480_t0_b3_c523 chk_kl5Tree480_t0_b3_c524 chk_kl5Tree480_t0_b3_c525
private theorem chk_kl5Tree480_t0_b3_n495 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 3 43 125 kl5Tree480_t0_b3_n495 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_n496 chk_kl5Tree480_t0_b3_n502 chk_kl5Tree480_t0_b3_n508 chk_kl5Tree480_t0_b3_n514 chk_kl5Tree480_t0_b3_n520
private theorem chk_kl5Tree480_t0_b3_c528 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 68 3125 kl5Tree480_t0_b3_c528 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c529 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 693 3125 kl5Tree480_t0_b3_c529 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c530 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1318 3125 kl5Tree480_t0_b3_c530 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c531 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1943 3125 kl5Tree480_t0_b3_c531 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c532 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2568 3125 kl5Tree480_t0_b3_c532 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n527 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 68 625 kl5Tree480_t0_b3_n527 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c528 chk_kl5Tree480_t0_b3_c529 chk_kl5Tree480_t0_b3_c530 chk_kl5Tree480_t0_b3_c531 chk_kl5Tree480_t0_b3_c532
private theorem chk_kl5Tree480_t0_b3_c534 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 193 3125 kl5Tree480_t0_b3_c534 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c535 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 818 3125 kl5Tree480_t0_b3_c535 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c536 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1443 3125 kl5Tree480_t0_b3_c536 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c537 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2068 3125 kl5Tree480_t0_b3_c537 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c538 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2693 3125 kl5Tree480_t0_b3_c538 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n533 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 193 625 kl5Tree480_t0_b3_n533 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c534 chk_kl5Tree480_t0_b3_c535 chk_kl5Tree480_t0_b3_c536 chk_kl5Tree480_t0_b3_c537 chk_kl5Tree480_t0_b3_c538
private theorem chk_kl5Tree480_t0_b3_c540 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 318 3125 kl5Tree480_t0_b3_c540 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c541 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 943 3125 kl5Tree480_t0_b3_c541 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c542 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1568 3125 kl5Tree480_t0_b3_c542 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c543 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2193 3125 kl5Tree480_t0_b3_c543 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c544 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2818 3125 kl5Tree480_t0_b3_c544 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n539 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 318 625 kl5Tree480_t0_b3_n539 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c540 chk_kl5Tree480_t0_b3_c541 chk_kl5Tree480_t0_b3_c542 chk_kl5Tree480_t0_b3_c543 chk_kl5Tree480_t0_b3_c544
private theorem chk_kl5Tree480_t0_b3_c546 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 443 3125 kl5Tree480_t0_b3_c546 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c547 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1068 3125 kl5Tree480_t0_b3_c547 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c548 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1693 3125 kl5Tree480_t0_b3_c548 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c549 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2318 3125 kl5Tree480_t0_b3_c549 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c550 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2943 3125 kl5Tree480_t0_b3_c550 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n545 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 443 625 kl5Tree480_t0_b3_n545 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c546 chk_kl5Tree480_t0_b3_c547 chk_kl5Tree480_t0_b3_c548 chk_kl5Tree480_t0_b3_c549 chk_kl5Tree480_t0_b3_c550
private theorem chk_kl5Tree480_t0_b3_c552 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 568 3125 kl5Tree480_t0_b3_c552 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c553 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1193 3125 kl5Tree480_t0_b3_c553 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c554 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1818 3125 kl5Tree480_t0_b3_c554 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c555 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2443 3125 kl5Tree480_t0_b3_c555 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c556 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 3068 3125 kl5Tree480_t0_b3_c556 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n551 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 568 625 kl5Tree480_t0_b3_n551 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c552 chk_kl5Tree480_t0_b3_c553 chk_kl5Tree480_t0_b3_c554 chk_kl5Tree480_t0_b3_c555 chk_kl5Tree480_t0_b3_c556
private theorem chk_kl5Tree480_t0_b3_n526 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 3 68 125 kl5Tree480_t0_b3_n526 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_n527 chk_kl5Tree480_t0_b3_n533 chk_kl5Tree480_t0_b3_n539 chk_kl5Tree480_t0_b3_n545 chk_kl5Tree480_t0_b3_n551
private theorem chk_kl5Tree480_t0_b3_c559 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 93 3125 kl5Tree480_t0_b3_c559 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c560 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 718 3125 kl5Tree480_t0_b3_c560 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c561 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1343 3125 kl5Tree480_t0_b3_c561 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c562 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1968 3125 kl5Tree480_t0_b3_c562 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c563 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2593 3125 kl5Tree480_t0_b3_c563 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n558 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 93 625 kl5Tree480_t0_b3_n558 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c559 chk_kl5Tree480_t0_b3_c560 chk_kl5Tree480_t0_b3_c561 chk_kl5Tree480_t0_b3_c562 chk_kl5Tree480_t0_b3_c563
private theorem chk_kl5Tree480_t0_b3_c565 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 218 3125 kl5Tree480_t0_b3_c565 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c566 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 843 3125 kl5Tree480_t0_b3_c566 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c567 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1468 3125 kl5Tree480_t0_b3_c567 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c568 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2093 3125 kl5Tree480_t0_b3_c568 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c569 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2718 3125 kl5Tree480_t0_b3_c569 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n564 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 218 625 kl5Tree480_t0_b3_n564 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c565 chk_kl5Tree480_t0_b3_c566 chk_kl5Tree480_t0_b3_c567 chk_kl5Tree480_t0_b3_c568 chk_kl5Tree480_t0_b3_c569
private theorem chk_kl5Tree480_t0_b3_c571 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 343 3125 kl5Tree480_t0_b3_c571 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c572 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 968 3125 kl5Tree480_t0_b3_c572 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c573 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1593 3125 kl5Tree480_t0_b3_c573 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c574 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2218 3125 kl5Tree480_t0_b3_c574 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c575 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2843 3125 kl5Tree480_t0_b3_c575 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n570 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 343 625 kl5Tree480_t0_b3_n570 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c571 chk_kl5Tree480_t0_b3_c572 chk_kl5Tree480_t0_b3_c573 chk_kl5Tree480_t0_b3_c574 chk_kl5Tree480_t0_b3_c575
private theorem chk_kl5Tree480_t0_b3_c577 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 468 3125 kl5Tree480_t0_b3_c577 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c578 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1093 3125 kl5Tree480_t0_b3_c578 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c579 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1718 3125 kl5Tree480_t0_b3_c579 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c580 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2343 3125 kl5Tree480_t0_b3_c580 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c581 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2968 3125 kl5Tree480_t0_b3_c581 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n576 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 468 625 kl5Tree480_t0_b3_n576 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c577 chk_kl5Tree480_t0_b3_c578 chk_kl5Tree480_t0_b3_c579 chk_kl5Tree480_t0_b3_c580 chk_kl5Tree480_t0_b3_c581
private theorem chk_kl5Tree480_t0_b3_c583 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 593 3125 kl5Tree480_t0_b3_c583 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c584 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1218 3125 kl5Tree480_t0_b3_c584 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c585 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1843 3125 kl5Tree480_t0_b3_c585 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c586 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2468 3125 kl5Tree480_t0_b3_c586 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c587 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 3093 3125 kl5Tree480_t0_b3_c587 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n582 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 593 625 kl5Tree480_t0_b3_n582 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c583 chk_kl5Tree480_t0_b3_c584 chk_kl5Tree480_t0_b3_c585 chk_kl5Tree480_t0_b3_c586 chk_kl5Tree480_t0_b3_c587
private theorem chk_kl5Tree480_t0_b3_n557 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 3 93 125 kl5Tree480_t0_b3_n557 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_n558 chk_kl5Tree480_t0_b3_n564 chk_kl5Tree480_t0_b3_n570 chk_kl5Tree480_t0_b3_n576 chk_kl5Tree480_t0_b3_n582
private theorem chk_kl5Tree480_t0_b3_c590 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 118 3125 kl5Tree480_t0_b3_c590 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c591 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 743 3125 kl5Tree480_t0_b3_c591 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c592 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1368 3125 kl5Tree480_t0_b3_c592 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c593 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1993 3125 kl5Tree480_t0_b3_c593 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c594 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2618 3125 kl5Tree480_t0_b3_c594 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n589 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 118 625 kl5Tree480_t0_b3_n589 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c590 chk_kl5Tree480_t0_b3_c591 chk_kl5Tree480_t0_b3_c592 chk_kl5Tree480_t0_b3_c593 chk_kl5Tree480_t0_b3_c594
private theorem chk_kl5Tree480_t0_b3_c596 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 243 3125 kl5Tree480_t0_b3_c596 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c597 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 868 3125 kl5Tree480_t0_b3_c597 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c598 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1493 3125 kl5Tree480_t0_b3_c598 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c599 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2118 3125 kl5Tree480_t0_b3_c599 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c600 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2743 3125 kl5Tree480_t0_b3_c600 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n595 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 243 625 kl5Tree480_t0_b3_n595 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c596 chk_kl5Tree480_t0_b3_c597 chk_kl5Tree480_t0_b3_c598 chk_kl5Tree480_t0_b3_c599 chk_kl5Tree480_t0_b3_c600
private theorem chk_kl5Tree480_t0_b3_c602 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 368 3125 kl5Tree480_t0_b3_c602 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c603 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 993 3125 kl5Tree480_t0_b3_c603 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c604 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1618 3125 kl5Tree480_t0_b3_c604 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c605 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2243 3125 kl5Tree480_t0_b3_c605 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c606 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2868 3125 kl5Tree480_t0_b3_c606 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n601 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 368 625 kl5Tree480_t0_b3_n601 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c602 chk_kl5Tree480_t0_b3_c603 chk_kl5Tree480_t0_b3_c604 chk_kl5Tree480_t0_b3_c605 chk_kl5Tree480_t0_b3_c606
private theorem chk_kl5Tree480_t0_b3_c608 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 493 3125 kl5Tree480_t0_b3_c608 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c609 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1118 3125 kl5Tree480_t0_b3_c609 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c610 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1743 3125 kl5Tree480_t0_b3_c610 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c611 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2368 3125 kl5Tree480_t0_b3_c611 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c612 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2993 3125 kl5Tree480_t0_b3_c612 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n607 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 493 625 kl5Tree480_t0_b3_n607 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c608 chk_kl5Tree480_t0_b3_c609 chk_kl5Tree480_t0_b3_c610 chk_kl5Tree480_t0_b3_c611 chk_kl5Tree480_t0_b3_c612
private theorem chk_kl5Tree480_t0_b3_c614 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 618 3125 kl5Tree480_t0_b3_c614 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c615 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1243 3125 kl5Tree480_t0_b3_c615 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c616 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1868 3125 kl5Tree480_t0_b3_c616 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c617 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2493 3125 kl5Tree480_t0_b3_c617 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c618 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 3118 3125 kl5Tree480_t0_b3_c618 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n613 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 618 625 kl5Tree480_t0_b3_n613 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c614 chk_kl5Tree480_t0_b3_c615 chk_kl5Tree480_t0_b3_c616 chk_kl5Tree480_t0_b3_c617 chk_kl5Tree480_t0_b3_c618
private theorem chk_kl5Tree480_t0_b3_n588 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 3 118 125 kl5Tree480_t0_b3_n588 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_n589 chk_kl5Tree480_t0_b3_n595 chk_kl5Tree480_t0_b3_n601 chk_kl5Tree480_t0_b3_n607 chk_kl5Tree480_t0_b3_n613
private theorem chk_kl5Tree480_t0_b3_n463 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 2 18 25 kl5Tree480_t0_b3_n463 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_n464 chk_kl5Tree480_t0_b3_n495 chk_kl5Tree480_t0_b3_n526 chk_kl5Tree480_t0_b3_n557 chk_kl5Tree480_t0_b3_n588
private theorem chk_kl5Tree480_t0_b3_c622 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 23 3125 kl5Tree480_t0_b3_c622 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c623 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 648 3125 kl5Tree480_t0_b3_c623 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c624 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1273 3125 kl5Tree480_t0_b3_c624 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c625 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1898 3125 kl5Tree480_t0_b3_c625 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c626 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2523 3125 kl5Tree480_t0_b3_c626 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n621 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 23 625 kl5Tree480_t0_b3_n621 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c622 chk_kl5Tree480_t0_b3_c623 chk_kl5Tree480_t0_b3_c624 chk_kl5Tree480_t0_b3_c625 chk_kl5Tree480_t0_b3_c626
private theorem chk_kl5Tree480_t0_b3_c628 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 148 3125 kl5Tree480_t0_b3_c628 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c629 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 773 3125 kl5Tree480_t0_b3_c629 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c630 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1398 3125 kl5Tree480_t0_b3_c630 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c631 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2023 3125 kl5Tree480_t0_b3_c631 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c632 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2648 3125 kl5Tree480_t0_b3_c632 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n627 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 148 625 kl5Tree480_t0_b3_n627 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c628 chk_kl5Tree480_t0_b3_c629 chk_kl5Tree480_t0_b3_c630 chk_kl5Tree480_t0_b3_c631 chk_kl5Tree480_t0_b3_c632
private theorem chk_kl5Tree480_t0_b3_c634 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 273 3125 kl5Tree480_t0_b3_c634 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c635 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 898 3125 kl5Tree480_t0_b3_c635 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c636 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1523 3125 kl5Tree480_t0_b3_c636 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c637 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2148 3125 kl5Tree480_t0_b3_c637 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c638 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2773 3125 kl5Tree480_t0_b3_c638 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n633 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 273 625 kl5Tree480_t0_b3_n633 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c634 chk_kl5Tree480_t0_b3_c635 chk_kl5Tree480_t0_b3_c636 chk_kl5Tree480_t0_b3_c637 chk_kl5Tree480_t0_b3_c638
private theorem chk_kl5Tree480_t0_b3_c640 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 398 3125 kl5Tree480_t0_b3_c640 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c641 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1023 3125 kl5Tree480_t0_b3_c641 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c642 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1648 3125 kl5Tree480_t0_b3_c642 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c643 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2273 3125 kl5Tree480_t0_b3_c643 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c644 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2898 3125 kl5Tree480_t0_b3_c644 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n639 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 398 625 kl5Tree480_t0_b3_n639 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c640 chk_kl5Tree480_t0_b3_c641 chk_kl5Tree480_t0_b3_c642 chk_kl5Tree480_t0_b3_c643 chk_kl5Tree480_t0_b3_c644
private theorem chk_kl5Tree480_t0_b3_c646 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 523 3125 kl5Tree480_t0_b3_c646 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c647 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1148 3125 kl5Tree480_t0_b3_c647 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c648 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1773 3125 kl5Tree480_t0_b3_c648 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c649 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2398 3125 kl5Tree480_t0_b3_c649 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c650 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 3023 3125 kl5Tree480_t0_b3_c650 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n645 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 523 625 kl5Tree480_t0_b3_n645 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c646 chk_kl5Tree480_t0_b3_c647 chk_kl5Tree480_t0_b3_c648 chk_kl5Tree480_t0_b3_c649 chk_kl5Tree480_t0_b3_c650
private theorem chk_kl5Tree480_t0_b3_n620 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 3 23 125 kl5Tree480_t0_b3_n620 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_n621 chk_kl5Tree480_t0_b3_n627 chk_kl5Tree480_t0_b3_n633 chk_kl5Tree480_t0_b3_n639 chk_kl5Tree480_t0_b3_n645
private theorem chk_kl5Tree480_t0_b3_c653 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 48 3125 kl5Tree480_t0_b3_c653 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c654 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 673 3125 kl5Tree480_t0_b3_c654 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c655 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1298 3125 kl5Tree480_t0_b3_c655 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c656 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1923 3125 kl5Tree480_t0_b3_c656 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c657 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2548 3125 kl5Tree480_t0_b3_c657 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n652 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 48 625 kl5Tree480_t0_b3_n652 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c653 chk_kl5Tree480_t0_b3_c654 chk_kl5Tree480_t0_b3_c655 chk_kl5Tree480_t0_b3_c656 chk_kl5Tree480_t0_b3_c657
private theorem chk_kl5Tree480_t0_b3_c659 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 173 3125 kl5Tree480_t0_b3_c659 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c660 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 798 3125 kl5Tree480_t0_b3_c660 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c661 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1423 3125 kl5Tree480_t0_b3_c661 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c662 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2048 3125 kl5Tree480_t0_b3_c662 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c663 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2673 3125 kl5Tree480_t0_b3_c663 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n658 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 173 625 kl5Tree480_t0_b3_n658 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c659 chk_kl5Tree480_t0_b3_c660 chk_kl5Tree480_t0_b3_c661 chk_kl5Tree480_t0_b3_c662 chk_kl5Tree480_t0_b3_c663
private theorem chk_kl5Tree480_t0_b3_c665 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 298 3125 kl5Tree480_t0_b3_c665 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c666 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 923 3125 kl5Tree480_t0_b3_c666 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c667 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1548 3125 kl5Tree480_t0_b3_c667 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c668 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2173 3125 kl5Tree480_t0_b3_c668 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c669 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2798 3125 kl5Tree480_t0_b3_c669 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n664 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 298 625 kl5Tree480_t0_b3_n664 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c665 chk_kl5Tree480_t0_b3_c666 chk_kl5Tree480_t0_b3_c667 chk_kl5Tree480_t0_b3_c668 chk_kl5Tree480_t0_b3_c669
private theorem chk_kl5Tree480_t0_b3_c671 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 423 3125 kl5Tree480_t0_b3_c671 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c672 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1048 3125 kl5Tree480_t0_b3_c672 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c673 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1673 3125 kl5Tree480_t0_b3_c673 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c674 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2298 3125 kl5Tree480_t0_b3_c674 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c675 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2923 3125 kl5Tree480_t0_b3_c675 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n670 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 423 625 kl5Tree480_t0_b3_n670 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c671 chk_kl5Tree480_t0_b3_c672 chk_kl5Tree480_t0_b3_c673 chk_kl5Tree480_t0_b3_c674 chk_kl5Tree480_t0_b3_c675
private theorem chk_kl5Tree480_t0_b3_c677 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 548 3125 kl5Tree480_t0_b3_c677 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c678 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1173 3125 kl5Tree480_t0_b3_c678 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c679 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1798 3125 kl5Tree480_t0_b3_c679 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c680 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2423 3125 kl5Tree480_t0_b3_c680 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c681 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 3048 3125 kl5Tree480_t0_b3_c681 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n676 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 548 625 kl5Tree480_t0_b3_n676 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c677 chk_kl5Tree480_t0_b3_c678 chk_kl5Tree480_t0_b3_c679 chk_kl5Tree480_t0_b3_c680 chk_kl5Tree480_t0_b3_c681
private theorem chk_kl5Tree480_t0_b3_n651 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 3 48 125 kl5Tree480_t0_b3_n651 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_n652 chk_kl5Tree480_t0_b3_n658 chk_kl5Tree480_t0_b3_n664 chk_kl5Tree480_t0_b3_n670 chk_kl5Tree480_t0_b3_n676
private theorem chk_kl5Tree480_t0_b3_c684 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 73 3125 kl5Tree480_t0_b3_c684 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c685 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 698 3125 kl5Tree480_t0_b3_c685 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c686 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1323 3125 kl5Tree480_t0_b3_c686 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c687 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1948 3125 kl5Tree480_t0_b3_c687 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c688 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2573 3125 kl5Tree480_t0_b3_c688 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n683 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 73 625 kl5Tree480_t0_b3_n683 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c684 chk_kl5Tree480_t0_b3_c685 chk_kl5Tree480_t0_b3_c686 chk_kl5Tree480_t0_b3_c687 chk_kl5Tree480_t0_b3_c688
private theorem chk_kl5Tree480_t0_b3_c690 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 198 3125 kl5Tree480_t0_b3_c690 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c691 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 823 3125 kl5Tree480_t0_b3_c691 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c692 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1448 3125 kl5Tree480_t0_b3_c692 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c693 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2073 3125 kl5Tree480_t0_b3_c693 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c694 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2698 3125 kl5Tree480_t0_b3_c694 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n689 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 198 625 kl5Tree480_t0_b3_n689 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c690 chk_kl5Tree480_t0_b3_c691 chk_kl5Tree480_t0_b3_c692 chk_kl5Tree480_t0_b3_c693 chk_kl5Tree480_t0_b3_c694
private theorem chk_kl5Tree480_t0_b3_c696 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 323 3125 kl5Tree480_t0_b3_c696 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c697 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 948 3125 kl5Tree480_t0_b3_c697 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c698 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1573 3125 kl5Tree480_t0_b3_c698 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c699 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2198 3125 kl5Tree480_t0_b3_c699 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c700 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2823 3125 kl5Tree480_t0_b3_c700 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n695 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 323 625 kl5Tree480_t0_b3_n695 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c696 chk_kl5Tree480_t0_b3_c697 chk_kl5Tree480_t0_b3_c698 chk_kl5Tree480_t0_b3_c699 chk_kl5Tree480_t0_b3_c700
private theorem chk_kl5Tree480_t0_b3_c702 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 448 3125 kl5Tree480_t0_b3_c702 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c703 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1073 3125 kl5Tree480_t0_b3_c703 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c704 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1698 3125 kl5Tree480_t0_b3_c704 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c705 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2323 3125 kl5Tree480_t0_b3_c705 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c706 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2948 3125 kl5Tree480_t0_b3_c706 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n701 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 448 625 kl5Tree480_t0_b3_n701 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c702 chk_kl5Tree480_t0_b3_c703 chk_kl5Tree480_t0_b3_c704 chk_kl5Tree480_t0_b3_c705 chk_kl5Tree480_t0_b3_c706
private theorem chk_kl5Tree480_t0_b3_c708 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 573 3125 kl5Tree480_t0_b3_c708 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c709 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1198 3125 kl5Tree480_t0_b3_c709 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c710 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1823 3125 kl5Tree480_t0_b3_c710 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c711 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2448 3125 kl5Tree480_t0_b3_c711 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c712 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 3073 3125 kl5Tree480_t0_b3_c712 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n707 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 573 625 kl5Tree480_t0_b3_n707 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c708 chk_kl5Tree480_t0_b3_c709 chk_kl5Tree480_t0_b3_c710 chk_kl5Tree480_t0_b3_c711 chk_kl5Tree480_t0_b3_c712
private theorem chk_kl5Tree480_t0_b3_n682 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 3 73 125 kl5Tree480_t0_b3_n682 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_n683 chk_kl5Tree480_t0_b3_n689 chk_kl5Tree480_t0_b3_n695 chk_kl5Tree480_t0_b3_n701 chk_kl5Tree480_t0_b3_n707
private theorem chk_kl5Tree480_t0_b3_c715 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 98 3125 kl5Tree480_t0_b3_c715 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c716 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 723 3125 kl5Tree480_t0_b3_c716 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c717 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1348 3125 kl5Tree480_t0_b3_c717 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c718 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1973 3125 kl5Tree480_t0_b3_c718 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c719 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2598 3125 kl5Tree480_t0_b3_c719 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n714 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 98 625 kl5Tree480_t0_b3_n714 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c715 chk_kl5Tree480_t0_b3_c716 chk_kl5Tree480_t0_b3_c717 chk_kl5Tree480_t0_b3_c718 chk_kl5Tree480_t0_b3_c719
private theorem chk_kl5Tree480_t0_b3_c721 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 223 3125 kl5Tree480_t0_b3_c721 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c722 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 848 3125 kl5Tree480_t0_b3_c722 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c723 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1473 3125 kl5Tree480_t0_b3_c723 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c724 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2098 3125 kl5Tree480_t0_b3_c724 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c725 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2723 3125 kl5Tree480_t0_b3_c725 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n720 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 223 625 kl5Tree480_t0_b3_n720 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c721 chk_kl5Tree480_t0_b3_c722 chk_kl5Tree480_t0_b3_c723 chk_kl5Tree480_t0_b3_c724 chk_kl5Tree480_t0_b3_c725
private theorem chk_kl5Tree480_t0_b3_c727 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 348 3125 kl5Tree480_t0_b3_c727 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c728 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 973 3125 kl5Tree480_t0_b3_c728 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c729 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1598 3125 kl5Tree480_t0_b3_c729 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c730 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2223 3125 kl5Tree480_t0_b3_c730 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c731 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2848 3125 kl5Tree480_t0_b3_c731 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n726 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 348 625 kl5Tree480_t0_b3_n726 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c727 chk_kl5Tree480_t0_b3_c728 chk_kl5Tree480_t0_b3_c729 chk_kl5Tree480_t0_b3_c730 chk_kl5Tree480_t0_b3_c731
private theorem chk_kl5Tree480_t0_b3_c733 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 473 3125 kl5Tree480_t0_b3_c733 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c734 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1098 3125 kl5Tree480_t0_b3_c734 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c735 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1723 3125 kl5Tree480_t0_b3_c735 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c736 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2348 3125 kl5Tree480_t0_b3_c736 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c737 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2973 3125 kl5Tree480_t0_b3_c737 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n732 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 473 625 kl5Tree480_t0_b3_n732 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c733 chk_kl5Tree480_t0_b3_c734 chk_kl5Tree480_t0_b3_c735 chk_kl5Tree480_t0_b3_c736 chk_kl5Tree480_t0_b3_c737
private theorem chk_kl5Tree480_t0_b3_c739 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 598 3125 kl5Tree480_t0_b3_c739 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c740 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1223 3125 kl5Tree480_t0_b3_c740 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c741 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1848 3125 kl5Tree480_t0_b3_c741 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c742 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2473 3125 kl5Tree480_t0_b3_c742 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c743 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 3098 3125 kl5Tree480_t0_b3_c743 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n738 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 598 625 kl5Tree480_t0_b3_n738 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c739 chk_kl5Tree480_t0_b3_c740 chk_kl5Tree480_t0_b3_c741 chk_kl5Tree480_t0_b3_c742 chk_kl5Tree480_t0_b3_c743
private theorem chk_kl5Tree480_t0_b3_n713 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 3 98 125 kl5Tree480_t0_b3_n713 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_n714 chk_kl5Tree480_t0_b3_n720 chk_kl5Tree480_t0_b3_n726 chk_kl5Tree480_t0_b3_n732 chk_kl5Tree480_t0_b3_n738
private theorem chk_kl5Tree480_t0_b3_c746 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 123 3125 kl5Tree480_t0_b3_c746 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c747 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 748 3125 kl5Tree480_t0_b3_c747 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c748 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1373 3125 kl5Tree480_t0_b3_c748 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c749 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1998 3125 kl5Tree480_t0_b3_c749 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c750 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2623 3125 kl5Tree480_t0_b3_c750 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n745 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 123 625 kl5Tree480_t0_b3_n745 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c746 chk_kl5Tree480_t0_b3_c747 chk_kl5Tree480_t0_b3_c748 chk_kl5Tree480_t0_b3_c749 chk_kl5Tree480_t0_b3_c750
private theorem chk_kl5Tree480_t0_b3_c752 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 248 3125 kl5Tree480_t0_b3_c752 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c753 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 873 3125 kl5Tree480_t0_b3_c753 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c754 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1498 3125 kl5Tree480_t0_b3_c754 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c755 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2123 3125 kl5Tree480_t0_b3_c755 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c756 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2748 3125 kl5Tree480_t0_b3_c756 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n751 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 248 625 kl5Tree480_t0_b3_n751 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c752 chk_kl5Tree480_t0_b3_c753 chk_kl5Tree480_t0_b3_c754 chk_kl5Tree480_t0_b3_c755 chk_kl5Tree480_t0_b3_c756
private theorem chk_kl5Tree480_t0_b3_c758 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 373 3125 kl5Tree480_t0_b3_c758 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c759 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 998 3125 kl5Tree480_t0_b3_c759 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c760 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1623 3125 kl5Tree480_t0_b3_c760 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c761 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2248 3125 kl5Tree480_t0_b3_c761 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c762 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2873 3125 kl5Tree480_t0_b3_c762 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n757 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 373 625 kl5Tree480_t0_b3_n757 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c758 chk_kl5Tree480_t0_b3_c759 chk_kl5Tree480_t0_b3_c760 chk_kl5Tree480_t0_b3_c761 chk_kl5Tree480_t0_b3_c762
private theorem chk_kl5Tree480_t0_b3_c763 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 498 625 kl5Tree480_t0_b3_c763 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c765 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 623 3125 kl5Tree480_t0_b3_c765 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c766 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1248 3125 kl5Tree480_t0_b3_c766 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c767 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 1873 3125 kl5Tree480_t0_b3_c767 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c768 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 2498 3125 kl5Tree480_t0_b3_c768 = true := rfl
private theorem chk_kl5Tree480_t0_b3_c769 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 5 3123 3125 kl5Tree480_t0_b3_c769 = true := rfl
private theorem chk_kl5Tree480_t0_b3_n764 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 4 623 625 kl5Tree480_t0_b3_n764 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_c765 chk_kl5Tree480_t0_b3_c766 chk_kl5Tree480_t0_b3_c767 chk_kl5Tree480_t0_b3_c768 chk_kl5Tree480_t0_b3_c769
private theorem chk_kl5Tree480_t0_b3_n744 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 3 123 125 kl5Tree480_t0_b3_n744 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_n745 chk_kl5Tree480_t0_b3_n751 chk_kl5Tree480_t0_b3_n757 chk_kl5Tree480_t0_b3_c763 chk_kl5Tree480_t0_b3_n764
private theorem chk_kl5Tree480_t0_b3_n619 : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 57190 2 23 25 kl5Tree480_t0_b3_n619 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_n620 chk_kl5Tree480_t0_b3_n651 chk_kl5Tree480_t0_b3_n682 chk_kl5Tree480_t0_b3_n713 chk_kl5Tree480_t0_b3_n744

/-- Verified check shard for `kl5Tree480_t0_c3` (68,333 leaves). -/
theorem kl5Tree480_t0_c3_check : klMin5CheckSub0 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 kl5Params480.wl kl5Params480.w16 kl5Params480.w5_16 1 3 5 kl5Tree480_t0_c3 = true :=
  klMin5CheckSub0_node chk_kl5Tree480_t0_b3_n0 chk_kl5Tree480_t0_b3_n156 chk_kl5Tree480_t0_b3_n307 chk_kl5Tree480_t0_b3_n463 chk_kl5Tree480_t0_b3_n619

end
