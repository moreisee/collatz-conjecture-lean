module

public import Collatz.FiveXFortyEightHundredthsTreeZero
public import Collatz.FiveXFortyEightHundredthsTreeOne
public import Collatz.FiveXFortyEightHundredthsTreeThree
public import Collatz.FiveXFortyEightHundredthsTreeFour

/-! # `5x + 1` `0.480` Check Shard `t4_c2` (79,045 leaves) -/

@[expose] public section

private theorem chk_kl5Tree480_t4_b2_c3 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2 3125 kl5Tree480_t4_b2_c3 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c4 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 627 3125 kl5Tree480_t4_b2_c4 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c5 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1252 3125 kl5Tree480_t4_b2_c5 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c6 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1877 3125 kl5Tree480_t4_b2_c6 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c7 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2502 3125 kl5Tree480_t4_b2_c7 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n2 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 2 625 kl5Tree480_t4_b2_n2 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c3 chk_kl5Tree480_t4_b2_c4 chk_kl5Tree480_t4_b2_c5 chk_kl5Tree480_t4_b2_c6 chk_kl5Tree480_t4_b2_c7
private theorem chk_kl5Tree480_t4_b2_c9 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 127 3125 kl5Tree480_t4_b2_c9 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c10 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 752 3125 kl5Tree480_t4_b2_c10 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c11 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1377 3125 kl5Tree480_t4_b2_c11 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c12 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2002 3125 kl5Tree480_t4_b2_c12 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c13 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2627 3125 kl5Tree480_t4_b2_c13 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n8 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 127 625 kl5Tree480_t4_b2_n8 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c9 chk_kl5Tree480_t4_b2_c10 chk_kl5Tree480_t4_b2_c11 chk_kl5Tree480_t4_b2_c12 chk_kl5Tree480_t4_b2_c13
private theorem chk_kl5Tree480_t4_b2_c15 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 252 3125 kl5Tree480_t4_b2_c15 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c16 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 877 3125 kl5Tree480_t4_b2_c16 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c17 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1502 3125 kl5Tree480_t4_b2_c17 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c18 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2127 3125 kl5Tree480_t4_b2_c18 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c19 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2752 3125 kl5Tree480_t4_b2_c19 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n14 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 252 625 kl5Tree480_t4_b2_n14 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c15 chk_kl5Tree480_t4_b2_c16 chk_kl5Tree480_t4_b2_c17 chk_kl5Tree480_t4_b2_c18 chk_kl5Tree480_t4_b2_c19
private theorem chk_kl5Tree480_t4_b2_c21 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 377 3125 kl5Tree480_t4_b2_c21 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c22 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1002 3125 kl5Tree480_t4_b2_c22 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c23 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1627 3125 kl5Tree480_t4_b2_c23 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c24 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2252 3125 kl5Tree480_t4_b2_c24 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c25 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2877 3125 kl5Tree480_t4_b2_c25 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n20 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 377 625 kl5Tree480_t4_b2_n20 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c21 chk_kl5Tree480_t4_b2_c22 chk_kl5Tree480_t4_b2_c23 chk_kl5Tree480_t4_b2_c24 chk_kl5Tree480_t4_b2_c25
private theorem chk_kl5Tree480_t4_b2_c27 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 502 3125 kl5Tree480_t4_b2_c27 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c28 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1127 3125 kl5Tree480_t4_b2_c28 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c29 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1752 3125 kl5Tree480_t4_b2_c29 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c30 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2377 3125 kl5Tree480_t4_b2_c30 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c31 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3002 3125 kl5Tree480_t4_b2_c31 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n26 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 502 625 kl5Tree480_t4_b2_n26 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c27 chk_kl5Tree480_t4_b2_c28 chk_kl5Tree480_t4_b2_c29 chk_kl5Tree480_t4_b2_c30 chk_kl5Tree480_t4_b2_c31
private theorem chk_kl5Tree480_t4_b2_n1 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 2 125 kl5Tree480_t4_b2_n1 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_n2 chk_kl5Tree480_t4_b2_n8 chk_kl5Tree480_t4_b2_n14 chk_kl5Tree480_t4_b2_n20 chk_kl5Tree480_t4_b2_n26
private theorem chk_kl5Tree480_t4_b2_c34 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 27 3125 kl5Tree480_t4_b2_c34 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c35 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 652 3125 kl5Tree480_t4_b2_c35 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c36 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1277 3125 kl5Tree480_t4_b2_c36 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c37 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1902 3125 kl5Tree480_t4_b2_c37 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c38 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2527 3125 kl5Tree480_t4_b2_c38 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n33 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 27 625 kl5Tree480_t4_b2_n33 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c34 chk_kl5Tree480_t4_b2_c35 chk_kl5Tree480_t4_b2_c36 chk_kl5Tree480_t4_b2_c37 chk_kl5Tree480_t4_b2_c38
private theorem chk_kl5Tree480_t4_b2_c40 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 152 3125 kl5Tree480_t4_b2_c40 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c41 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 777 3125 kl5Tree480_t4_b2_c41 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c42 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1402 3125 kl5Tree480_t4_b2_c42 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c43 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2027 3125 kl5Tree480_t4_b2_c43 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c44 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2652 3125 kl5Tree480_t4_b2_c44 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n39 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 152 625 kl5Tree480_t4_b2_n39 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c40 chk_kl5Tree480_t4_b2_c41 chk_kl5Tree480_t4_b2_c42 chk_kl5Tree480_t4_b2_c43 chk_kl5Tree480_t4_b2_c44
private theorem chk_kl5Tree480_t4_b2_c46 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 277 3125 kl5Tree480_t4_b2_c46 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c47 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 902 3125 kl5Tree480_t4_b2_c47 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c48 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1527 3125 kl5Tree480_t4_b2_c48 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c49 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2152 3125 kl5Tree480_t4_b2_c49 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c50 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2777 3125 kl5Tree480_t4_b2_c50 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n45 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 277 625 kl5Tree480_t4_b2_n45 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c46 chk_kl5Tree480_t4_b2_c47 chk_kl5Tree480_t4_b2_c48 chk_kl5Tree480_t4_b2_c49 chk_kl5Tree480_t4_b2_c50
private theorem chk_kl5Tree480_t4_b2_c52 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 402 3125 kl5Tree480_t4_b2_c52 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c53 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1027 3125 kl5Tree480_t4_b2_c53 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c54 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1652 3125 kl5Tree480_t4_b2_c54 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c55 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2277 3125 kl5Tree480_t4_b2_c55 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c56 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2902 3125 kl5Tree480_t4_b2_c56 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n51 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 402 625 kl5Tree480_t4_b2_n51 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c52 chk_kl5Tree480_t4_b2_c53 chk_kl5Tree480_t4_b2_c54 chk_kl5Tree480_t4_b2_c55 chk_kl5Tree480_t4_b2_c56
private theorem chk_kl5Tree480_t4_b2_c58 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 527 3125 kl5Tree480_t4_b2_c58 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c59 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1152 3125 kl5Tree480_t4_b2_c59 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c60 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1777 3125 kl5Tree480_t4_b2_c60 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c61 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2402 3125 kl5Tree480_t4_b2_c61 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c62 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3027 3125 kl5Tree480_t4_b2_c62 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n57 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 527 625 kl5Tree480_t4_b2_n57 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c58 chk_kl5Tree480_t4_b2_c59 chk_kl5Tree480_t4_b2_c60 chk_kl5Tree480_t4_b2_c61 chk_kl5Tree480_t4_b2_c62
private theorem chk_kl5Tree480_t4_b2_n32 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 27 125 kl5Tree480_t4_b2_n32 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_n33 chk_kl5Tree480_t4_b2_n39 chk_kl5Tree480_t4_b2_n45 chk_kl5Tree480_t4_b2_n51 chk_kl5Tree480_t4_b2_n57
private theorem chk_kl5Tree480_t4_b2_c65 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 52 3125 kl5Tree480_t4_b2_c65 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c66 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 677 3125 kl5Tree480_t4_b2_c66 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c67 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1302 3125 kl5Tree480_t4_b2_c67 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c68 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1927 3125 kl5Tree480_t4_b2_c68 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c69 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2552 3125 kl5Tree480_t4_b2_c69 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n64 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 52 625 kl5Tree480_t4_b2_n64 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c65 chk_kl5Tree480_t4_b2_c66 chk_kl5Tree480_t4_b2_c67 chk_kl5Tree480_t4_b2_c68 chk_kl5Tree480_t4_b2_c69
private theorem chk_kl5Tree480_t4_b2_c71 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 177 3125 kl5Tree480_t4_b2_c71 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c72 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 802 3125 kl5Tree480_t4_b2_c72 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c73 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1427 3125 kl5Tree480_t4_b2_c73 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c74 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2052 3125 kl5Tree480_t4_b2_c74 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c75 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2677 3125 kl5Tree480_t4_b2_c75 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n70 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 177 625 kl5Tree480_t4_b2_n70 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c71 chk_kl5Tree480_t4_b2_c72 chk_kl5Tree480_t4_b2_c73 chk_kl5Tree480_t4_b2_c74 chk_kl5Tree480_t4_b2_c75
private theorem chk_kl5Tree480_t4_b2_c77 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 302 3125 kl5Tree480_t4_b2_c77 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c78 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 927 3125 kl5Tree480_t4_b2_c78 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c79 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1552 3125 kl5Tree480_t4_b2_c79 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c80 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2177 3125 kl5Tree480_t4_b2_c80 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c81 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2802 3125 kl5Tree480_t4_b2_c81 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n76 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 302 625 kl5Tree480_t4_b2_n76 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c77 chk_kl5Tree480_t4_b2_c78 chk_kl5Tree480_t4_b2_c79 chk_kl5Tree480_t4_b2_c80 chk_kl5Tree480_t4_b2_c81
private theorem chk_kl5Tree480_t4_b2_c83 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 427 3125 kl5Tree480_t4_b2_c83 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c84 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1052 3125 kl5Tree480_t4_b2_c84 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c85 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1677 3125 kl5Tree480_t4_b2_c85 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c86 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2302 3125 kl5Tree480_t4_b2_c86 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c87 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2927 3125 kl5Tree480_t4_b2_c87 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n82 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 427 625 kl5Tree480_t4_b2_n82 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c83 chk_kl5Tree480_t4_b2_c84 chk_kl5Tree480_t4_b2_c85 chk_kl5Tree480_t4_b2_c86 chk_kl5Tree480_t4_b2_c87
private theorem chk_kl5Tree480_t4_b2_c89 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 552 3125 kl5Tree480_t4_b2_c89 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c90 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1177 3125 kl5Tree480_t4_b2_c90 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c91 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1802 3125 kl5Tree480_t4_b2_c91 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c92 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2427 3125 kl5Tree480_t4_b2_c92 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c93 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3052 3125 kl5Tree480_t4_b2_c93 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n88 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 552 625 kl5Tree480_t4_b2_n88 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c89 chk_kl5Tree480_t4_b2_c90 chk_kl5Tree480_t4_b2_c91 chk_kl5Tree480_t4_b2_c92 chk_kl5Tree480_t4_b2_c93
private theorem chk_kl5Tree480_t4_b2_n63 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 52 125 kl5Tree480_t4_b2_n63 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_n64 chk_kl5Tree480_t4_b2_n70 chk_kl5Tree480_t4_b2_n76 chk_kl5Tree480_t4_b2_n82 chk_kl5Tree480_t4_b2_n88
private theorem chk_kl5Tree480_t4_b2_c96 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 77 3125 kl5Tree480_t4_b2_c96 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c97 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 702 3125 kl5Tree480_t4_b2_c97 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c98 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1327 3125 kl5Tree480_t4_b2_c98 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c99 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1952 3125 kl5Tree480_t4_b2_c99 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c100 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2577 3125 kl5Tree480_t4_b2_c100 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n95 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 77 625 kl5Tree480_t4_b2_n95 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c96 chk_kl5Tree480_t4_b2_c97 chk_kl5Tree480_t4_b2_c98 chk_kl5Tree480_t4_b2_c99 chk_kl5Tree480_t4_b2_c100
private theorem chk_kl5Tree480_t4_b2_c102 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 202 3125 kl5Tree480_t4_b2_c102 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c103 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 827 3125 kl5Tree480_t4_b2_c103 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c104 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1452 3125 kl5Tree480_t4_b2_c104 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c105 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2077 3125 kl5Tree480_t4_b2_c105 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c106 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2702 3125 kl5Tree480_t4_b2_c106 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n101 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 202 625 kl5Tree480_t4_b2_n101 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c102 chk_kl5Tree480_t4_b2_c103 chk_kl5Tree480_t4_b2_c104 chk_kl5Tree480_t4_b2_c105 chk_kl5Tree480_t4_b2_c106
private theorem chk_kl5Tree480_t4_b2_c108 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 327 3125 kl5Tree480_t4_b2_c108 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c109 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 952 3125 kl5Tree480_t4_b2_c109 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c110 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1577 3125 kl5Tree480_t4_b2_c110 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c111 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2202 3125 kl5Tree480_t4_b2_c111 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c112 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2827 3125 kl5Tree480_t4_b2_c112 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n107 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 327 625 kl5Tree480_t4_b2_n107 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c108 chk_kl5Tree480_t4_b2_c109 chk_kl5Tree480_t4_b2_c110 chk_kl5Tree480_t4_b2_c111 chk_kl5Tree480_t4_b2_c112
private theorem chk_kl5Tree480_t4_b2_c114 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 452 3125 kl5Tree480_t4_b2_c114 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c115 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1077 3125 kl5Tree480_t4_b2_c115 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c116 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1702 3125 kl5Tree480_t4_b2_c116 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c117 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2327 3125 kl5Tree480_t4_b2_c117 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c118 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2952 3125 kl5Tree480_t4_b2_c118 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n113 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 452 625 kl5Tree480_t4_b2_n113 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c114 chk_kl5Tree480_t4_b2_c115 chk_kl5Tree480_t4_b2_c116 chk_kl5Tree480_t4_b2_c117 chk_kl5Tree480_t4_b2_c118
private theorem chk_kl5Tree480_t4_b2_c120 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 577 3125 kl5Tree480_t4_b2_c120 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c121 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1202 3125 kl5Tree480_t4_b2_c121 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c122 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1827 3125 kl5Tree480_t4_b2_c122 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c123 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2452 3125 kl5Tree480_t4_b2_c123 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c124 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3077 3125 kl5Tree480_t4_b2_c124 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n119 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 577 625 kl5Tree480_t4_b2_n119 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c120 chk_kl5Tree480_t4_b2_c121 chk_kl5Tree480_t4_b2_c122 chk_kl5Tree480_t4_b2_c123 chk_kl5Tree480_t4_b2_c124
private theorem chk_kl5Tree480_t4_b2_n94 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 77 125 kl5Tree480_t4_b2_n94 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_n95 chk_kl5Tree480_t4_b2_n101 chk_kl5Tree480_t4_b2_n107 chk_kl5Tree480_t4_b2_n113 chk_kl5Tree480_t4_b2_n119
private theorem chk_kl5Tree480_t4_b2_c127 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 102 3125 kl5Tree480_t4_b2_c127 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c128 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 727 3125 kl5Tree480_t4_b2_c128 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c129 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1352 3125 kl5Tree480_t4_b2_c129 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c130 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1977 3125 kl5Tree480_t4_b2_c130 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c131 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2602 3125 kl5Tree480_t4_b2_c131 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n126 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 102 625 kl5Tree480_t4_b2_n126 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c127 chk_kl5Tree480_t4_b2_c128 chk_kl5Tree480_t4_b2_c129 chk_kl5Tree480_t4_b2_c130 chk_kl5Tree480_t4_b2_c131
private theorem chk_kl5Tree480_t4_b2_c133 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 227 3125 kl5Tree480_t4_b2_c133 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c134 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 852 3125 kl5Tree480_t4_b2_c134 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c135 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1477 3125 kl5Tree480_t4_b2_c135 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c136 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2102 3125 kl5Tree480_t4_b2_c136 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c137 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2727 3125 kl5Tree480_t4_b2_c137 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n132 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 227 625 kl5Tree480_t4_b2_n132 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c133 chk_kl5Tree480_t4_b2_c134 chk_kl5Tree480_t4_b2_c135 chk_kl5Tree480_t4_b2_c136 chk_kl5Tree480_t4_b2_c137
private theorem chk_kl5Tree480_t4_b2_c139 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 352 3125 kl5Tree480_t4_b2_c139 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c140 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 977 3125 kl5Tree480_t4_b2_c140 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c141 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1602 3125 kl5Tree480_t4_b2_c141 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c142 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2227 3125 kl5Tree480_t4_b2_c142 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c143 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2852 3125 kl5Tree480_t4_b2_c143 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n138 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 352 625 kl5Tree480_t4_b2_n138 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c139 chk_kl5Tree480_t4_b2_c140 chk_kl5Tree480_t4_b2_c141 chk_kl5Tree480_t4_b2_c142 chk_kl5Tree480_t4_b2_c143
private theorem chk_kl5Tree480_t4_b2_c145 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 477 3125 kl5Tree480_t4_b2_c145 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c146 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1102 3125 kl5Tree480_t4_b2_c146 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c147 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1727 3125 kl5Tree480_t4_b2_c147 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c148 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2352 3125 kl5Tree480_t4_b2_c148 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c149 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2977 3125 kl5Tree480_t4_b2_c149 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n144 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 477 625 kl5Tree480_t4_b2_n144 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c145 chk_kl5Tree480_t4_b2_c146 chk_kl5Tree480_t4_b2_c147 chk_kl5Tree480_t4_b2_c148 chk_kl5Tree480_t4_b2_c149
private theorem chk_kl5Tree480_t4_b2_c151 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 602 3125 kl5Tree480_t4_b2_c151 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c152 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1227 3125 kl5Tree480_t4_b2_c152 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c153 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1852 3125 kl5Tree480_t4_b2_c153 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c154 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2477 3125 kl5Tree480_t4_b2_c154 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c155 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3102 3125 kl5Tree480_t4_b2_c155 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n150 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 602 625 kl5Tree480_t4_b2_n150 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c151 chk_kl5Tree480_t4_b2_c152 chk_kl5Tree480_t4_b2_c153 chk_kl5Tree480_t4_b2_c154 chk_kl5Tree480_t4_b2_c155
private theorem chk_kl5Tree480_t4_b2_n125 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 102 125 kl5Tree480_t4_b2_n125 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_n126 chk_kl5Tree480_t4_b2_n132 chk_kl5Tree480_t4_b2_n138 chk_kl5Tree480_t4_b2_n144 chk_kl5Tree480_t4_b2_n150
private theorem chk_kl5Tree480_t4_b2_n0 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 2 2 25 kl5Tree480_t4_b2_n0 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_n1 chk_kl5Tree480_t4_b2_n32 chk_kl5Tree480_t4_b2_n63 chk_kl5Tree480_t4_b2_n94 chk_kl5Tree480_t4_b2_n125
private theorem chk_kl5Tree480_t4_b2_c159 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 7 3125 kl5Tree480_t4_b2_c159 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c160 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 632 3125 kl5Tree480_t4_b2_c160 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c161 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1257 3125 kl5Tree480_t4_b2_c161 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c162 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1882 3125 kl5Tree480_t4_b2_c162 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c163 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2507 3125 kl5Tree480_t4_b2_c163 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n158 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 7 625 kl5Tree480_t4_b2_n158 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c159 chk_kl5Tree480_t4_b2_c160 chk_kl5Tree480_t4_b2_c161 chk_kl5Tree480_t4_b2_c162 chk_kl5Tree480_t4_b2_c163
private theorem chk_kl5Tree480_t4_b2_c165 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 132 3125 kl5Tree480_t4_b2_c165 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c166 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 757 3125 kl5Tree480_t4_b2_c166 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c167 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1382 3125 kl5Tree480_t4_b2_c167 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c168 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2007 3125 kl5Tree480_t4_b2_c168 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c169 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2632 3125 kl5Tree480_t4_b2_c169 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n164 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 132 625 kl5Tree480_t4_b2_n164 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c165 chk_kl5Tree480_t4_b2_c166 chk_kl5Tree480_t4_b2_c167 chk_kl5Tree480_t4_b2_c168 chk_kl5Tree480_t4_b2_c169
private theorem chk_kl5Tree480_t4_b2_c171 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 257 3125 kl5Tree480_t4_b2_c171 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c172 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 882 3125 kl5Tree480_t4_b2_c172 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c173 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1507 3125 kl5Tree480_t4_b2_c173 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c174 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2132 3125 kl5Tree480_t4_b2_c174 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c175 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2757 3125 kl5Tree480_t4_b2_c175 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n170 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 257 625 kl5Tree480_t4_b2_n170 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c171 chk_kl5Tree480_t4_b2_c172 chk_kl5Tree480_t4_b2_c173 chk_kl5Tree480_t4_b2_c174 chk_kl5Tree480_t4_b2_c175
private theorem chk_kl5Tree480_t4_b2_c177 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 382 3125 kl5Tree480_t4_b2_c177 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c178 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1007 3125 kl5Tree480_t4_b2_c178 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c179 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1632 3125 kl5Tree480_t4_b2_c179 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c180 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2257 3125 kl5Tree480_t4_b2_c180 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c181 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2882 3125 kl5Tree480_t4_b2_c181 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n176 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 382 625 kl5Tree480_t4_b2_n176 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c177 chk_kl5Tree480_t4_b2_c178 chk_kl5Tree480_t4_b2_c179 chk_kl5Tree480_t4_b2_c180 chk_kl5Tree480_t4_b2_c181
private theorem chk_kl5Tree480_t4_b2_c183 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 507 3125 kl5Tree480_t4_b2_c183 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c184 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1132 3125 kl5Tree480_t4_b2_c184 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c185 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1757 3125 kl5Tree480_t4_b2_c185 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c186 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2382 3125 kl5Tree480_t4_b2_c186 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c187 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3007 3125 kl5Tree480_t4_b2_c187 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n182 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 507 625 kl5Tree480_t4_b2_n182 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c183 chk_kl5Tree480_t4_b2_c184 chk_kl5Tree480_t4_b2_c185 chk_kl5Tree480_t4_b2_c186 chk_kl5Tree480_t4_b2_c187
private theorem chk_kl5Tree480_t4_b2_n157 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 7 125 kl5Tree480_t4_b2_n157 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_n158 chk_kl5Tree480_t4_b2_n164 chk_kl5Tree480_t4_b2_n170 chk_kl5Tree480_t4_b2_n176 chk_kl5Tree480_t4_b2_n182
private theorem chk_kl5Tree480_t4_b2_c190 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 32 3125 kl5Tree480_t4_b2_c190 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c191 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 657 3125 kl5Tree480_t4_b2_c191 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c192 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1282 3125 kl5Tree480_t4_b2_c192 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c193 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1907 3125 kl5Tree480_t4_b2_c193 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c194 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2532 3125 kl5Tree480_t4_b2_c194 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n189 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 32 625 kl5Tree480_t4_b2_n189 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c190 chk_kl5Tree480_t4_b2_c191 chk_kl5Tree480_t4_b2_c192 chk_kl5Tree480_t4_b2_c193 chk_kl5Tree480_t4_b2_c194
private theorem chk_kl5Tree480_t4_b2_c196 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 157 3125 kl5Tree480_t4_b2_c196 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c197 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 782 3125 kl5Tree480_t4_b2_c197 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c198 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1407 3125 kl5Tree480_t4_b2_c198 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c199 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2032 3125 kl5Tree480_t4_b2_c199 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c200 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2657 3125 kl5Tree480_t4_b2_c200 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n195 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 157 625 kl5Tree480_t4_b2_n195 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c196 chk_kl5Tree480_t4_b2_c197 chk_kl5Tree480_t4_b2_c198 chk_kl5Tree480_t4_b2_c199 chk_kl5Tree480_t4_b2_c200
private theorem chk_kl5Tree480_t4_b2_c202 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 282 3125 kl5Tree480_t4_b2_c202 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c203 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 907 3125 kl5Tree480_t4_b2_c203 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c204 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1532 3125 kl5Tree480_t4_b2_c204 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c205 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2157 3125 kl5Tree480_t4_b2_c205 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c206 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2782 3125 kl5Tree480_t4_b2_c206 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n201 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 282 625 kl5Tree480_t4_b2_n201 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c202 chk_kl5Tree480_t4_b2_c203 chk_kl5Tree480_t4_b2_c204 chk_kl5Tree480_t4_b2_c205 chk_kl5Tree480_t4_b2_c206
private theorem chk_kl5Tree480_t4_b2_c208 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 407 3125 kl5Tree480_t4_b2_c208 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c209 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1032 3125 kl5Tree480_t4_b2_c209 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c210 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1657 3125 kl5Tree480_t4_b2_c210 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c211 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2282 3125 kl5Tree480_t4_b2_c211 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c212 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2907 3125 kl5Tree480_t4_b2_c212 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n207 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 407 625 kl5Tree480_t4_b2_n207 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c208 chk_kl5Tree480_t4_b2_c209 chk_kl5Tree480_t4_b2_c210 chk_kl5Tree480_t4_b2_c211 chk_kl5Tree480_t4_b2_c212
private theorem chk_kl5Tree480_t4_b2_c214 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 532 3125 kl5Tree480_t4_b2_c214 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c215 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1157 3125 kl5Tree480_t4_b2_c215 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c216 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1782 3125 kl5Tree480_t4_b2_c216 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c217 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2407 3125 kl5Tree480_t4_b2_c217 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c218 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3032 3125 kl5Tree480_t4_b2_c218 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n213 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 532 625 kl5Tree480_t4_b2_n213 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c214 chk_kl5Tree480_t4_b2_c215 chk_kl5Tree480_t4_b2_c216 chk_kl5Tree480_t4_b2_c217 chk_kl5Tree480_t4_b2_c218
private theorem chk_kl5Tree480_t4_b2_n188 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 32 125 kl5Tree480_t4_b2_n188 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_n189 chk_kl5Tree480_t4_b2_n195 chk_kl5Tree480_t4_b2_n201 chk_kl5Tree480_t4_b2_n207 chk_kl5Tree480_t4_b2_n213
private theorem chk_kl5Tree480_t4_b2_c221 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 57 3125 kl5Tree480_t4_b2_c221 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c222 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 682 3125 kl5Tree480_t4_b2_c222 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c223 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1307 3125 kl5Tree480_t4_b2_c223 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c224 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1932 3125 kl5Tree480_t4_b2_c224 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c225 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2557 3125 kl5Tree480_t4_b2_c225 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n220 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 57 625 kl5Tree480_t4_b2_n220 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c221 chk_kl5Tree480_t4_b2_c222 chk_kl5Tree480_t4_b2_c223 chk_kl5Tree480_t4_b2_c224 chk_kl5Tree480_t4_b2_c225
private theorem chk_kl5Tree480_t4_b2_c227 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 182 3125 kl5Tree480_t4_b2_c227 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c228 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 807 3125 kl5Tree480_t4_b2_c228 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c229 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1432 3125 kl5Tree480_t4_b2_c229 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c230 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2057 3125 kl5Tree480_t4_b2_c230 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c231 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2682 3125 kl5Tree480_t4_b2_c231 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n226 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 182 625 kl5Tree480_t4_b2_n226 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c227 chk_kl5Tree480_t4_b2_c228 chk_kl5Tree480_t4_b2_c229 chk_kl5Tree480_t4_b2_c230 chk_kl5Tree480_t4_b2_c231
private theorem chk_kl5Tree480_t4_b2_c233 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 307 3125 kl5Tree480_t4_b2_c233 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c234 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 932 3125 kl5Tree480_t4_b2_c234 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c235 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1557 3125 kl5Tree480_t4_b2_c235 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c236 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2182 3125 kl5Tree480_t4_b2_c236 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c237 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2807 3125 kl5Tree480_t4_b2_c237 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n232 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 307 625 kl5Tree480_t4_b2_n232 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c233 chk_kl5Tree480_t4_b2_c234 chk_kl5Tree480_t4_b2_c235 chk_kl5Tree480_t4_b2_c236 chk_kl5Tree480_t4_b2_c237
private theorem chk_kl5Tree480_t4_b2_c239 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 432 3125 kl5Tree480_t4_b2_c239 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c240 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1057 3125 kl5Tree480_t4_b2_c240 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c241 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1682 3125 kl5Tree480_t4_b2_c241 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c242 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2307 3125 kl5Tree480_t4_b2_c242 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c243 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2932 3125 kl5Tree480_t4_b2_c243 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n238 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 432 625 kl5Tree480_t4_b2_n238 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c239 chk_kl5Tree480_t4_b2_c240 chk_kl5Tree480_t4_b2_c241 chk_kl5Tree480_t4_b2_c242 chk_kl5Tree480_t4_b2_c243
private theorem chk_kl5Tree480_t4_b2_c245 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 557 3125 kl5Tree480_t4_b2_c245 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c246 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1182 3125 kl5Tree480_t4_b2_c246 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c247 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1807 3125 kl5Tree480_t4_b2_c247 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c248 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2432 3125 kl5Tree480_t4_b2_c248 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c249 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3057 3125 kl5Tree480_t4_b2_c249 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n244 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 557 625 kl5Tree480_t4_b2_n244 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c245 chk_kl5Tree480_t4_b2_c246 chk_kl5Tree480_t4_b2_c247 chk_kl5Tree480_t4_b2_c248 chk_kl5Tree480_t4_b2_c249
private theorem chk_kl5Tree480_t4_b2_n219 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 57 125 kl5Tree480_t4_b2_n219 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_n220 chk_kl5Tree480_t4_b2_n226 chk_kl5Tree480_t4_b2_n232 chk_kl5Tree480_t4_b2_n238 chk_kl5Tree480_t4_b2_n244
private theorem chk_kl5Tree480_t4_b2_c252 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 82 3125 kl5Tree480_t4_b2_c252 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c253 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 707 3125 kl5Tree480_t4_b2_c253 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c254 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1332 3125 kl5Tree480_t4_b2_c254 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c255 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1957 3125 kl5Tree480_t4_b2_c255 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c256 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2582 3125 kl5Tree480_t4_b2_c256 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n251 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 82 625 kl5Tree480_t4_b2_n251 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c252 chk_kl5Tree480_t4_b2_c253 chk_kl5Tree480_t4_b2_c254 chk_kl5Tree480_t4_b2_c255 chk_kl5Tree480_t4_b2_c256
private theorem chk_kl5Tree480_t4_b2_c258 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 207 3125 kl5Tree480_t4_b2_c258 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c259 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 832 3125 kl5Tree480_t4_b2_c259 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c260 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1457 3125 kl5Tree480_t4_b2_c260 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c261 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2082 3125 kl5Tree480_t4_b2_c261 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c262 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2707 3125 kl5Tree480_t4_b2_c262 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n257 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 207 625 kl5Tree480_t4_b2_n257 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c258 chk_kl5Tree480_t4_b2_c259 chk_kl5Tree480_t4_b2_c260 chk_kl5Tree480_t4_b2_c261 chk_kl5Tree480_t4_b2_c262
private theorem chk_kl5Tree480_t4_b2_c264 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 332 3125 kl5Tree480_t4_b2_c264 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c265 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 957 3125 kl5Tree480_t4_b2_c265 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c266 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1582 3125 kl5Tree480_t4_b2_c266 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c267 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2207 3125 kl5Tree480_t4_b2_c267 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c268 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2832 3125 kl5Tree480_t4_b2_c268 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n263 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 332 625 kl5Tree480_t4_b2_n263 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c264 chk_kl5Tree480_t4_b2_c265 chk_kl5Tree480_t4_b2_c266 chk_kl5Tree480_t4_b2_c267 chk_kl5Tree480_t4_b2_c268
private theorem chk_kl5Tree480_t4_b2_c270 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 457 3125 kl5Tree480_t4_b2_c270 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c271 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1082 3125 kl5Tree480_t4_b2_c271 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c272 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1707 3125 kl5Tree480_t4_b2_c272 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c273 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2332 3125 kl5Tree480_t4_b2_c273 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c274 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2957 3125 kl5Tree480_t4_b2_c274 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n269 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 457 625 kl5Tree480_t4_b2_n269 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c270 chk_kl5Tree480_t4_b2_c271 chk_kl5Tree480_t4_b2_c272 chk_kl5Tree480_t4_b2_c273 chk_kl5Tree480_t4_b2_c274
private theorem chk_kl5Tree480_t4_b2_c276 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 582 3125 kl5Tree480_t4_b2_c276 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c277 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1207 3125 kl5Tree480_t4_b2_c277 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c278 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1832 3125 kl5Tree480_t4_b2_c278 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c279 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2457 3125 kl5Tree480_t4_b2_c279 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c280 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3082 3125 kl5Tree480_t4_b2_c280 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n275 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 582 625 kl5Tree480_t4_b2_n275 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c276 chk_kl5Tree480_t4_b2_c277 chk_kl5Tree480_t4_b2_c278 chk_kl5Tree480_t4_b2_c279 chk_kl5Tree480_t4_b2_c280
private theorem chk_kl5Tree480_t4_b2_n250 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 82 125 kl5Tree480_t4_b2_n250 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_n251 chk_kl5Tree480_t4_b2_n257 chk_kl5Tree480_t4_b2_n263 chk_kl5Tree480_t4_b2_n269 chk_kl5Tree480_t4_b2_n275
private theorem chk_kl5Tree480_t4_b2_c283 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 107 3125 kl5Tree480_t4_b2_c283 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c284 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 732 3125 kl5Tree480_t4_b2_c284 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c285 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1357 3125 kl5Tree480_t4_b2_c285 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c286 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1982 3125 kl5Tree480_t4_b2_c286 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c287 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2607 3125 kl5Tree480_t4_b2_c287 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n282 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 107 625 kl5Tree480_t4_b2_n282 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c283 chk_kl5Tree480_t4_b2_c284 chk_kl5Tree480_t4_b2_c285 chk_kl5Tree480_t4_b2_c286 chk_kl5Tree480_t4_b2_c287
private theorem chk_kl5Tree480_t4_b2_c289 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 232 3125 kl5Tree480_t4_b2_c289 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c290 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 857 3125 kl5Tree480_t4_b2_c290 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c291 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1482 3125 kl5Tree480_t4_b2_c291 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c292 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2107 3125 kl5Tree480_t4_b2_c292 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c293 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2732 3125 kl5Tree480_t4_b2_c293 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n288 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 232 625 kl5Tree480_t4_b2_n288 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c289 chk_kl5Tree480_t4_b2_c290 chk_kl5Tree480_t4_b2_c291 chk_kl5Tree480_t4_b2_c292 chk_kl5Tree480_t4_b2_c293
private theorem chk_kl5Tree480_t4_b2_c295 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 357 3125 kl5Tree480_t4_b2_c295 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c296 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 982 3125 kl5Tree480_t4_b2_c296 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c297 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1607 3125 kl5Tree480_t4_b2_c297 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c298 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2232 3125 kl5Tree480_t4_b2_c298 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c299 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2857 3125 kl5Tree480_t4_b2_c299 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n294 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 357 625 kl5Tree480_t4_b2_n294 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c295 chk_kl5Tree480_t4_b2_c296 chk_kl5Tree480_t4_b2_c297 chk_kl5Tree480_t4_b2_c298 chk_kl5Tree480_t4_b2_c299
private theorem chk_kl5Tree480_t4_b2_c301 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 482 3125 kl5Tree480_t4_b2_c301 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c302 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1107 3125 kl5Tree480_t4_b2_c302 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c303 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1732 3125 kl5Tree480_t4_b2_c303 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c304 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2357 3125 kl5Tree480_t4_b2_c304 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c305 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2982 3125 kl5Tree480_t4_b2_c305 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n300 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 482 625 kl5Tree480_t4_b2_n300 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c301 chk_kl5Tree480_t4_b2_c302 chk_kl5Tree480_t4_b2_c303 chk_kl5Tree480_t4_b2_c304 chk_kl5Tree480_t4_b2_c305
private theorem chk_kl5Tree480_t4_b2_c307 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 607 3125 kl5Tree480_t4_b2_c307 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c308 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1232 3125 kl5Tree480_t4_b2_c308 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c309 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1857 3125 kl5Tree480_t4_b2_c309 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c310 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2482 3125 kl5Tree480_t4_b2_c310 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c311 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3107 3125 kl5Tree480_t4_b2_c311 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n306 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 607 625 kl5Tree480_t4_b2_n306 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c307 chk_kl5Tree480_t4_b2_c308 chk_kl5Tree480_t4_b2_c309 chk_kl5Tree480_t4_b2_c310 chk_kl5Tree480_t4_b2_c311
private theorem chk_kl5Tree480_t4_b2_n281 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 107 125 kl5Tree480_t4_b2_n281 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_n282 chk_kl5Tree480_t4_b2_n288 chk_kl5Tree480_t4_b2_n294 chk_kl5Tree480_t4_b2_n300 chk_kl5Tree480_t4_b2_n306
private theorem chk_kl5Tree480_t4_b2_n156 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 2 7 25 kl5Tree480_t4_b2_n156 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_n157 chk_kl5Tree480_t4_b2_n188 chk_kl5Tree480_t4_b2_n219 chk_kl5Tree480_t4_b2_n250 chk_kl5Tree480_t4_b2_n281
private theorem chk_kl5Tree480_t4_b2_c315 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 12 3125 kl5Tree480_t4_b2_c315 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c316 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 637 3125 kl5Tree480_t4_b2_c316 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c317 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1262 3125 kl5Tree480_t4_b2_c317 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c318 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1887 3125 kl5Tree480_t4_b2_c318 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c319 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2512 3125 kl5Tree480_t4_b2_c319 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n314 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 12 625 kl5Tree480_t4_b2_n314 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c315 chk_kl5Tree480_t4_b2_c316 chk_kl5Tree480_t4_b2_c317 chk_kl5Tree480_t4_b2_c318 chk_kl5Tree480_t4_b2_c319
private theorem chk_kl5Tree480_t4_b2_c321 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 137 3125 kl5Tree480_t4_b2_c321 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c322 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 762 3125 kl5Tree480_t4_b2_c322 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c323 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1387 3125 kl5Tree480_t4_b2_c323 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c324 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2012 3125 kl5Tree480_t4_b2_c324 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c325 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2637 3125 kl5Tree480_t4_b2_c325 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n320 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 137 625 kl5Tree480_t4_b2_n320 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c321 chk_kl5Tree480_t4_b2_c322 chk_kl5Tree480_t4_b2_c323 chk_kl5Tree480_t4_b2_c324 chk_kl5Tree480_t4_b2_c325
private theorem chk_kl5Tree480_t4_b2_c327 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 262 3125 kl5Tree480_t4_b2_c327 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c328 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 887 3125 kl5Tree480_t4_b2_c328 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c329 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1512 3125 kl5Tree480_t4_b2_c329 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c330 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2137 3125 kl5Tree480_t4_b2_c330 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c331 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2762 3125 kl5Tree480_t4_b2_c331 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n326 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 262 625 kl5Tree480_t4_b2_n326 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c327 chk_kl5Tree480_t4_b2_c328 chk_kl5Tree480_t4_b2_c329 chk_kl5Tree480_t4_b2_c330 chk_kl5Tree480_t4_b2_c331
private theorem chk_kl5Tree480_t4_b2_c333 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 387 3125 kl5Tree480_t4_b2_c333 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c334 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1012 3125 kl5Tree480_t4_b2_c334 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c335 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1637 3125 kl5Tree480_t4_b2_c335 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c336 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2262 3125 kl5Tree480_t4_b2_c336 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c337 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2887 3125 kl5Tree480_t4_b2_c337 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n332 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 387 625 kl5Tree480_t4_b2_n332 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c333 chk_kl5Tree480_t4_b2_c334 chk_kl5Tree480_t4_b2_c335 chk_kl5Tree480_t4_b2_c336 chk_kl5Tree480_t4_b2_c337
private theorem chk_kl5Tree480_t4_b2_c339 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 512 3125 kl5Tree480_t4_b2_c339 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c340 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1137 3125 kl5Tree480_t4_b2_c340 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c341 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1762 3125 kl5Tree480_t4_b2_c341 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c342 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2387 3125 kl5Tree480_t4_b2_c342 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c343 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3012 3125 kl5Tree480_t4_b2_c343 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n338 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 512 625 kl5Tree480_t4_b2_n338 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c339 chk_kl5Tree480_t4_b2_c340 chk_kl5Tree480_t4_b2_c341 chk_kl5Tree480_t4_b2_c342 chk_kl5Tree480_t4_b2_c343
private theorem chk_kl5Tree480_t4_b2_n313 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 12 125 kl5Tree480_t4_b2_n313 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_n314 chk_kl5Tree480_t4_b2_n320 chk_kl5Tree480_t4_b2_n326 chk_kl5Tree480_t4_b2_n332 chk_kl5Tree480_t4_b2_n338
private theorem chk_kl5Tree480_t4_b2_c346 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 37 3125 kl5Tree480_t4_b2_c346 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c347 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 662 3125 kl5Tree480_t4_b2_c347 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c348 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1287 3125 kl5Tree480_t4_b2_c348 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c349 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1912 3125 kl5Tree480_t4_b2_c349 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c350 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2537 3125 kl5Tree480_t4_b2_c350 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n345 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 37 625 kl5Tree480_t4_b2_n345 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c346 chk_kl5Tree480_t4_b2_c347 chk_kl5Tree480_t4_b2_c348 chk_kl5Tree480_t4_b2_c349 chk_kl5Tree480_t4_b2_c350
private theorem chk_kl5Tree480_t4_b2_c352 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 162 3125 kl5Tree480_t4_b2_c352 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c353 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 787 3125 kl5Tree480_t4_b2_c353 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c354 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1412 3125 kl5Tree480_t4_b2_c354 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c355 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2037 3125 kl5Tree480_t4_b2_c355 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c356 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2662 3125 kl5Tree480_t4_b2_c356 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n351 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 162 625 kl5Tree480_t4_b2_n351 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c352 chk_kl5Tree480_t4_b2_c353 chk_kl5Tree480_t4_b2_c354 chk_kl5Tree480_t4_b2_c355 chk_kl5Tree480_t4_b2_c356
private theorem chk_kl5Tree480_t4_b2_c358 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 287 3125 kl5Tree480_t4_b2_c358 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c359 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 912 3125 kl5Tree480_t4_b2_c359 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c360 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1537 3125 kl5Tree480_t4_b2_c360 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c361 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2162 3125 kl5Tree480_t4_b2_c361 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c362 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2787 3125 kl5Tree480_t4_b2_c362 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n357 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 287 625 kl5Tree480_t4_b2_n357 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c358 chk_kl5Tree480_t4_b2_c359 chk_kl5Tree480_t4_b2_c360 chk_kl5Tree480_t4_b2_c361 chk_kl5Tree480_t4_b2_c362
private theorem chk_kl5Tree480_t4_b2_c364 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 412 3125 kl5Tree480_t4_b2_c364 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c365 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1037 3125 kl5Tree480_t4_b2_c365 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c366 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1662 3125 kl5Tree480_t4_b2_c366 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c367 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2287 3125 kl5Tree480_t4_b2_c367 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c368 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2912 3125 kl5Tree480_t4_b2_c368 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n363 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 412 625 kl5Tree480_t4_b2_n363 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c364 chk_kl5Tree480_t4_b2_c365 chk_kl5Tree480_t4_b2_c366 chk_kl5Tree480_t4_b2_c367 chk_kl5Tree480_t4_b2_c368
private theorem chk_kl5Tree480_t4_b2_c370 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 537 3125 kl5Tree480_t4_b2_c370 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c371 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1162 3125 kl5Tree480_t4_b2_c371 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c372 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1787 3125 kl5Tree480_t4_b2_c372 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c373 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2412 3125 kl5Tree480_t4_b2_c373 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c374 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3037 3125 kl5Tree480_t4_b2_c374 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n369 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 537 625 kl5Tree480_t4_b2_n369 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c370 chk_kl5Tree480_t4_b2_c371 chk_kl5Tree480_t4_b2_c372 chk_kl5Tree480_t4_b2_c373 chk_kl5Tree480_t4_b2_c374
private theorem chk_kl5Tree480_t4_b2_n344 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 37 125 kl5Tree480_t4_b2_n344 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_n345 chk_kl5Tree480_t4_b2_n351 chk_kl5Tree480_t4_b2_n357 chk_kl5Tree480_t4_b2_n363 chk_kl5Tree480_t4_b2_n369
private theorem chk_kl5Tree480_t4_b2_c377 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 62 3125 kl5Tree480_t4_b2_c377 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c378 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 687 3125 kl5Tree480_t4_b2_c378 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c379 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1312 3125 kl5Tree480_t4_b2_c379 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c380 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1937 3125 kl5Tree480_t4_b2_c380 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c381 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2562 3125 kl5Tree480_t4_b2_c381 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n376 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 62 625 kl5Tree480_t4_b2_n376 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c377 chk_kl5Tree480_t4_b2_c378 chk_kl5Tree480_t4_b2_c379 chk_kl5Tree480_t4_b2_c380 chk_kl5Tree480_t4_b2_c381
private theorem chk_kl5Tree480_t4_b2_c383 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 187 3125 kl5Tree480_t4_b2_c383 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c384 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 812 3125 kl5Tree480_t4_b2_c384 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c385 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1437 3125 kl5Tree480_t4_b2_c385 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c386 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2062 3125 kl5Tree480_t4_b2_c386 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c387 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2687 3125 kl5Tree480_t4_b2_c387 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n382 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 187 625 kl5Tree480_t4_b2_n382 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c383 chk_kl5Tree480_t4_b2_c384 chk_kl5Tree480_t4_b2_c385 chk_kl5Tree480_t4_b2_c386 chk_kl5Tree480_t4_b2_c387
private theorem chk_kl5Tree480_t4_b2_c389 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 312 3125 kl5Tree480_t4_b2_c389 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c390 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 937 3125 kl5Tree480_t4_b2_c390 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c391 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1562 3125 kl5Tree480_t4_b2_c391 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c392 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2187 3125 kl5Tree480_t4_b2_c392 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c393 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2812 3125 kl5Tree480_t4_b2_c393 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n388 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 312 625 kl5Tree480_t4_b2_n388 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c389 chk_kl5Tree480_t4_b2_c390 chk_kl5Tree480_t4_b2_c391 chk_kl5Tree480_t4_b2_c392 chk_kl5Tree480_t4_b2_c393
private theorem chk_kl5Tree480_t4_b2_c395 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 437 3125 kl5Tree480_t4_b2_c395 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c396 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1062 3125 kl5Tree480_t4_b2_c396 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c397 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1687 3125 kl5Tree480_t4_b2_c397 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c398 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2312 3125 kl5Tree480_t4_b2_c398 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c399 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2937 3125 kl5Tree480_t4_b2_c399 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n394 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 437 625 kl5Tree480_t4_b2_n394 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c395 chk_kl5Tree480_t4_b2_c396 chk_kl5Tree480_t4_b2_c397 chk_kl5Tree480_t4_b2_c398 chk_kl5Tree480_t4_b2_c399
private theorem chk_kl5Tree480_t4_b2_c401 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 562 3125 kl5Tree480_t4_b2_c401 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c402 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1187 3125 kl5Tree480_t4_b2_c402 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c403 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1812 3125 kl5Tree480_t4_b2_c403 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c404 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2437 3125 kl5Tree480_t4_b2_c404 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c405 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3062 3125 kl5Tree480_t4_b2_c405 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n400 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 562 625 kl5Tree480_t4_b2_n400 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c401 chk_kl5Tree480_t4_b2_c402 chk_kl5Tree480_t4_b2_c403 chk_kl5Tree480_t4_b2_c404 chk_kl5Tree480_t4_b2_c405
private theorem chk_kl5Tree480_t4_b2_n375 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 62 125 kl5Tree480_t4_b2_n375 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_n376 chk_kl5Tree480_t4_b2_n382 chk_kl5Tree480_t4_b2_n388 chk_kl5Tree480_t4_b2_n394 chk_kl5Tree480_t4_b2_n400
private theorem chk_kl5Tree480_t4_b2_c408 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 87 3125 kl5Tree480_t4_b2_c408 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c409 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 712 3125 kl5Tree480_t4_b2_c409 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c410 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1337 3125 kl5Tree480_t4_b2_c410 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c411 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1962 3125 kl5Tree480_t4_b2_c411 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c412 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2587 3125 kl5Tree480_t4_b2_c412 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n407 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 87 625 kl5Tree480_t4_b2_n407 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c408 chk_kl5Tree480_t4_b2_c409 chk_kl5Tree480_t4_b2_c410 chk_kl5Tree480_t4_b2_c411 chk_kl5Tree480_t4_b2_c412
private theorem chk_kl5Tree480_t4_b2_c414 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 212 3125 kl5Tree480_t4_b2_c414 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c415 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 837 3125 kl5Tree480_t4_b2_c415 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c416 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1462 3125 kl5Tree480_t4_b2_c416 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c417 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2087 3125 kl5Tree480_t4_b2_c417 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c418 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2712 3125 kl5Tree480_t4_b2_c418 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n413 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 212 625 kl5Tree480_t4_b2_n413 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c414 chk_kl5Tree480_t4_b2_c415 chk_kl5Tree480_t4_b2_c416 chk_kl5Tree480_t4_b2_c417 chk_kl5Tree480_t4_b2_c418
private theorem chk_kl5Tree480_t4_b2_c420 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 337 3125 kl5Tree480_t4_b2_c420 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c421 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 962 3125 kl5Tree480_t4_b2_c421 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c422 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1587 3125 kl5Tree480_t4_b2_c422 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c423 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2212 3125 kl5Tree480_t4_b2_c423 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c424 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2837 3125 kl5Tree480_t4_b2_c424 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n419 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 337 625 kl5Tree480_t4_b2_n419 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c420 chk_kl5Tree480_t4_b2_c421 chk_kl5Tree480_t4_b2_c422 chk_kl5Tree480_t4_b2_c423 chk_kl5Tree480_t4_b2_c424
private theorem chk_kl5Tree480_t4_b2_c426 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 462 3125 kl5Tree480_t4_b2_c426 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c427 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1087 3125 kl5Tree480_t4_b2_c427 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c428 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1712 3125 kl5Tree480_t4_b2_c428 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c429 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2337 3125 kl5Tree480_t4_b2_c429 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c430 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2962 3125 kl5Tree480_t4_b2_c430 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n425 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 462 625 kl5Tree480_t4_b2_n425 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c426 chk_kl5Tree480_t4_b2_c427 chk_kl5Tree480_t4_b2_c428 chk_kl5Tree480_t4_b2_c429 chk_kl5Tree480_t4_b2_c430
private theorem chk_kl5Tree480_t4_b2_c432 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 587 3125 kl5Tree480_t4_b2_c432 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c433 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1212 3125 kl5Tree480_t4_b2_c433 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c434 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1837 3125 kl5Tree480_t4_b2_c434 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c435 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2462 3125 kl5Tree480_t4_b2_c435 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c436 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3087 3125 kl5Tree480_t4_b2_c436 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n431 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 587 625 kl5Tree480_t4_b2_n431 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c432 chk_kl5Tree480_t4_b2_c433 chk_kl5Tree480_t4_b2_c434 chk_kl5Tree480_t4_b2_c435 chk_kl5Tree480_t4_b2_c436
private theorem chk_kl5Tree480_t4_b2_n406 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 87 125 kl5Tree480_t4_b2_n406 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_n407 chk_kl5Tree480_t4_b2_n413 chk_kl5Tree480_t4_b2_n419 chk_kl5Tree480_t4_b2_n425 chk_kl5Tree480_t4_b2_n431
private theorem chk_kl5Tree480_t4_b2_c439 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 112 3125 kl5Tree480_t4_b2_c439 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c440 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 737 3125 kl5Tree480_t4_b2_c440 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c441 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1362 3125 kl5Tree480_t4_b2_c441 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c442 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1987 3125 kl5Tree480_t4_b2_c442 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c443 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2612 3125 kl5Tree480_t4_b2_c443 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n438 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 112 625 kl5Tree480_t4_b2_n438 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c439 chk_kl5Tree480_t4_b2_c440 chk_kl5Tree480_t4_b2_c441 chk_kl5Tree480_t4_b2_c442 chk_kl5Tree480_t4_b2_c443
private theorem chk_kl5Tree480_t4_b2_c445 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 237 3125 kl5Tree480_t4_b2_c445 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c446 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 862 3125 kl5Tree480_t4_b2_c446 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c447 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1487 3125 kl5Tree480_t4_b2_c447 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c448 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2112 3125 kl5Tree480_t4_b2_c448 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c449 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2737 3125 kl5Tree480_t4_b2_c449 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n444 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 237 625 kl5Tree480_t4_b2_n444 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c445 chk_kl5Tree480_t4_b2_c446 chk_kl5Tree480_t4_b2_c447 chk_kl5Tree480_t4_b2_c448 chk_kl5Tree480_t4_b2_c449
private theorem chk_kl5Tree480_t4_b2_c451 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 362 3125 kl5Tree480_t4_b2_c451 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c452 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 987 3125 kl5Tree480_t4_b2_c452 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c453 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1612 3125 kl5Tree480_t4_b2_c453 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c454 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2237 3125 kl5Tree480_t4_b2_c454 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c455 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2862 3125 kl5Tree480_t4_b2_c455 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n450 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 362 625 kl5Tree480_t4_b2_n450 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c451 chk_kl5Tree480_t4_b2_c452 chk_kl5Tree480_t4_b2_c453 chk_kl5Tree480_t4_b2_c454 chk_kl5Tree480_t4_b2_c455
private theorem chk_kl5Tree480_t4_b2_c457 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 487 3125 kl5Tree480_t4_b2_c457 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c458 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1112 3125 kl5Tree480_t4_b2_c458 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c459 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1737 3125 kl5Tree480_t4_b2_c459 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c460 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2362 3125 kl5Tree480_t4_b2_c460 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c461 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2987 3125 kl5Tree480_t4_b2_c461 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n456 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 487 625 kl5Tree480_t4_b2_n456 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c457 chk_kl5Tree480_t4_b2_c458 chk_kl5Tree480_t4_b2_c459 chk_kl5Tree480_t4_b2_c460 chk_kl5Tree480_t4_b2_c461
private theorem chk_kl5Tree480_t4_b2_c463 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 612 3125 kl5Tree480_t4_b2_c463 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c464 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1237 3125 kl5Tree480_t4_b2_c464 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c465 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1862 3125 kl5Tree480_t4_b2_c465 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c466 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2487 3125 kl5Tree480_t4_b2_c466 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c467 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3112 3125 kl5Tree480_t4_b2_c467 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n462 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 612 625 kl5Tree480_t4_b2_n462 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c463 chk_kl5Tree480_t4_b2_c464 chk_kl5Tree480_t4_b2_c465 chk_kl5Tree480_t4_b2_c466 chk_kl5Tree480_t4_b2_c467
private theorem chk_kl5Tree480_t4_b2_n437 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 112 125 kl5Tree480_t4_b2_n437 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_n438 chk_kl5Tree480_t4_b2_n444 chk_kl5Tree480_t4_b2_n450 chk_kl5Tree480_t4_b2_n456 chk_kl5Tree480_t4_b2_n462
private theorem chk_kl5Tree480_t4_b2_n312 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 2 12 25 kl5Tree480_t4_b2_n312 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_n313 chk_kl5Tree480_t4_b2_n344 chk_kl5Tree480_t4_b2_n375 chk_kl5Tree480_t4_b2_n406 chk_kl5Tree480_t4_b2_n437
private theorem chk_kl5Tree480_t4_b2_c471 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 17 3125 kl5Tree480_t4_b2_c471 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c472 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 642 3125 kl5Tree480_t4_b2_c472 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c473 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1267 3125 kl5Tree480_t4_b2_c473 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c474 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1892 3125 kl5Tree480_t4_b2_c474 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c475 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2517 3125 kl5Tree480_t4_b2_c475 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n470 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 17 625 kl5Tree480_t4_b2_n470 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c471 chk_kl5Tree480_t4_b2_c472 chk_kl5Tree480_t4_b2_c473 chk_kl5Tree480_t4_b2_c474 chk_kl5Tree480_t4_b2_c475
private theorem chk_kl5Tree480_t4_b2_c477 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 142 3125 kl5Tree480_t4_b2_c477 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c478 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 767 3125 kl5Tree480_t4_b2_c478 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c479 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1392 3125 kl5Tree480_t4_b2_c479 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c480 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2017 3125 kl5Tree480_t4_b2_c480 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c481 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2642 3125 kl5Tree480_t4_b2_c481 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n476 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 142 625 kl5Tree480_t4_b2_n476 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c477 chk_kl5Tree480_t4_b2_c478 chk_kl5Tree480_t4_b2_c479 chk_kl5Tree480_t4_b2_c480 chk_kl5Tree480_t4_b2_c481
private theorem chk_kl5Tree480_t4_b2_c483 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 267 3125 kl5Tree480_t4_b2_c483 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c484 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 892 3125 kl5Tree480_t4_b2_c484 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c485 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1517 3125 kl5Tree480_t4_b2_c485 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c486 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2142 3125 kl5Tree480_t4_b2_c486 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c487 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2767 3125 kl5Tree480_t4_b2_c487 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n482 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 267 625 kl5Tree480_t4_b2_n482 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c483 chk_kl5Tree480_t4_b2_c484 chk_kl5Tree480_t4_b2_c485 chk_kl5Tree480_t4_b2_c486 chk_kl5Tree480_t4_b2_c487
private theorem chk_kl5Tree480_t4_b2_c489 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 392 3125 kl5Tree480_t4_b2_c489 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c490 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1017 3125 kl5Tree480_t4_b2_c490 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c491 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1642 3125 kl5Tree480_t4_b2_c491 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c492 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2267 3125 kl5Tree480_t4_b2_c492 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c493 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2892 3125 kl5Tree480_t4_b2_c493 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n488 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 392 625 kl5Tree480_t4_b2_n488 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c489 chk_kl5Tree480_t4_b2_c490 chk_kl5Tree480_t4_b2_c491 chk_kl5Tree480_t4_b2_c492 chk_kl5Tree480_t4_b2_c493
private theorem chk_kl5Tree480_t4_b2_c495 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 517 3125 kl5Tree480_t4_b2_c495 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c496 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1142 3125 kl5Tree480_t4_b2_c496 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c497 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1767 3125 kl5Tree480_t4_b2_c497 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c498 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2392 3125 kl5Tree480_t4_b2_c498 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c499 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3017 3125 kl5Tree480_t4_b2_c499 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n494 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 517 625 kl5Tree480_t4_b2_n494 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c495 chk_kl5Tree480_t4_b2_c496 chk_kl5Tree480_t4_b2_c497 chk_kl5Tree480_t4_b2_c498 chk_kl5Tree480_t4_b2_c499
private theorem chk_kl5Tree480_t4_b2_n469 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 17 125 kl5Tree480_t4_b2_n469 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_n470 chk_kl5Tree480_t4_b2_n476 chk_kl5Tree480_t4_b2_n482 chk_kl5Tree480_t4_b2_n488 chk_kl5Tree480_t4_b2_n494
private theorem chk_kl5Tree480_t4_b2_c502 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 42 3125 kl5Tree480_t4_b2_c502 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c503 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 667 3125 kl5Tree480_t4_b2_c503 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c504 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1292 3125 kl5Tree480_t4_b2_c504 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c505 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1917 3125 kl5Tree480_t4_b2_c505 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c506 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2542 3125 kl5Tree480_t4_b2_c506 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n501 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 42 625 kl5Tree480_t4_b2_n501 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c502 chk_kl5Tree480_t4_b2_c503 chk_kl5Tree480_t4_b2_c504 chk_kl5Tree480_t4_b2_c505 chk_kl5Tree480_t4_b2_c506
private theorem chk_kl5Tree480_t4_b2_c508 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 167 3125 kl5Tree480_t4_b2_c508 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c509 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 792 3125 kl5Tree480_t4_b2_c509 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c510 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1417 3125 kl5Tree480_t4_b2_c510 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c511 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2042 3125 kl5Tree480_t4_b2_c511 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c512 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2667 3125 kl5Tree480_t4_b2_c512 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n507 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 167 625 kl5Tree480_t4_b2_n507 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c508 chk_kl5Tree480_t4_b2_c509 chk_kl5Tree480_t4_b2_c510 chk_kl5Tree480_t4_b2_c511 chk_kl5Tree480_t4_b2_c512
private theorem chk_kl5Tree480_t4_b2_c514 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 292 3125 kl5Tree480_t4_b2_c514 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c515 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 917 3125 kl5Tree480_t4_b2_c515 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c516 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1542 3125 kl5Tree480_t4_b2_c516 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c517 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2167 3125 kl5Tree480_t4_b2_c517 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c518 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2792 3125 kl5Tree480_t4_b2_c518 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n513 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 292 625 kl5Tree480_t4_b2_n513 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c514 chk_kl5Tree480_t4_b2_c515 chk_kl5Tree480_t4_b2_c516 chk_kl5Tree480_t4_b2_c517 chk_kl5Tree480_t4_b2_c518
private theorem chk_kl5Tree480_t4_b2_c520 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 417 3125 kl5Tree480_t4_b2_c520 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c521 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1042 3125 kl5Tree480_t4_b2_c521 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c522 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1667 3125 kl5Tree480_t4_b2_c522 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c523 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2292 3125 kl5Tree480_t4_b2_c523 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c524 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2917 3125 kl5Tree480_t4_b2_c524 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n519 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 417 625 kl5Tree480_t4_b2_n519 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c520 chk_kl5Tree480_t4_b2_c521 chk_kl5Tree480_t4_b2_c522 chk_kl5Tree480_t4_b2_c523 chk_kl5Tree480_t4_b2_c524
private theorem chk_kl5Tree480_t4_b2_c526 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 542 3125 kl5Tree480_t4_b2_c526 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c527 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1167 3125 kl5Tree480_t4_b2_c527 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c528 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1792 3125 kl5Tree480_t4_b2_c528 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c529 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2417 3125 kl5Tree480_t4_b2_c529 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c530 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3042 3125 kl5Tree480_t4_b2_c530 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n525 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 542 625 kl5Tree480_t4_b2_n525 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c526 chk_kl5Tree480_t4_b2_c527 chk_kl5Tree480_t4_b2_c528 chk_kl5Tree480_t4_b2_c529 chk_kl5Tree480_t4_b2_c530
private theorem chk_kl5Tree480_t4_b2_n500 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 42 125 kl5Tree480_t4_b2_n500 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_n501 chk_kl5Tree480_t4_b2_n507 chk_kl5Tree480_t4_b2_n513 chk_kl5Tree480_t4_b2_n519 chk_kl5Tree480_t4_b2_n525
private theorem chk_kl5Tree480_t4_b2_c533 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 67 3125 kl5Tree480_t4_b2_c533 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c534 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 692 3125 kl5Tree480_t4_b2_c534 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c535 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1317 3125 kl5Tree480_t4_b2_c535 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c536 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1942 3125 kl5Tree480_t4_b2_c536 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c537 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2567 3125 kl5Tree480_t4_b2_c537 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n532 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 67 625 kl5Tree480_t4_b2_n532 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c533 chk_kl5Tree480_t4_b2_c534 chk_kl5Tree480_t4_b2_c535 chk_kl5Tree480_t4_b2_c536 chk_kl5Tree480_t4_b2_c537
private theorem chk_kl5Tree480_t4_b2_c539 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 192 3125 kl5Tree480_t4_b2_c539 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c540 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 817 3125 kl5Tree480_t4_b2_c540 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c541 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1442 3125 kl5Tree480_t4_b2_c541 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c542 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2067 3125 kl5Tree480_t4_b2_c542 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c543 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2692 3125 kl5Tree480_t4_b2_c543 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n538 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 192 625 kl5Tree480_t4_b2_n538 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c539 chk_kl5Tree480_t4_b2_c540 chk_kl5Tree480_t4_b2_c541 chk_kl5Tree480_t4_b2_c542 chk_kl5Tree480_t4_b2_c543
private theorem chk_kl5Tree480_t4_b2_c545 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 317 3125 kl5Tree480_t4_b2_c545 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c546 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 942 3125 kl5Tree480_t4_b2_c546 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c547 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1567 3125 kl5Tree480_t4_b2_c547 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c548 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2192 3125 kl5Tree480_t4_b2_c548 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c549 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2817 3125 kl5Tree480_t4_b2_c549 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n544 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 317 625 kl5Tree480_t4_b2_n544 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c545 chk_kl5Tree480_t4_b2_c546 chk_kl5Tree480_t4_b2_c547 chk_kl5Tree480_t4_b2_c548 chk_kl5Tree480_t4_b2_c549
private theorem chk_kl5Tree480_t4_b2_c551 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 442 3125 kl5Tree480_t4_b2_c551 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c552 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1067 3125 kl5Tree480_t4_b2_c552 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c553 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1692 3125 kl5Tree480_t4_b2_c553 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c554 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2317 3125 kl5Tree480_t4_b2_c554 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c555 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2942 3125 kl5Tree480_t4_b2_c555 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n550 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 442 625 kl5Tree480_t4_b2_n550 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c551 chk_kl5Tree480_t4_b2_c552 chk_kl5Tree480_t4_b2_c553 chk_kl5Tree480_t4_b2_c554 chk_kl5Tree480_t4_b2_c555
private theorem chk_kl5Tree480_t4_b2_c557 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 567 3125 kl5Tree480_t4_b2_c557 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c558 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1192 3125 kl5Tree480_t4_b2_c558 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c559 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1817 3125 kl5Tree480_t4_b2_c559 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c560 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2442 3125 kl5Tree480_t4_b2_c560 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c561 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3067 3125 kl5Tree480_t4_b2_c561 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n556 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 567 625 kl5Tree480_t4_b2_n556 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c557 chk_kl5Tree480_t4_b2_c558 chk_kl5Tree480_t4_b2_c559 chk_kl5Tree480_t4_b2_c560 chk_kl5Tree480_t4_b2_c561
private theorem chk_kl5Tree480_t4_b2_n531 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 67 125 kl5Tree480_t4_b2_n531 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_n532 chk_kl5Tree480_t4_b2_n538 chk_kl5Tree480_t4_b2_n544 chk_kl5Tree480_t4_b2_n550 chk_kl5Tree480_t4_b2_n556
private theorem chk_kl5Tree480_t4_b2_c564 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 92 3125 kl5Tree480_t4_b2_c564 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c565 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 717 3125 kl5Tree480_t4_b2_c565 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c566 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1342 3125 kl5Tree480_t4_b2_c566 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c567 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1967 3125 kl5Tree480_t4_b2_c567 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c568 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2592 3125 kl5Tree480_t4_b2_c568 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n563 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 92 625 kl5Tree480_t4_b2_n563 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c564 chk_kl5Tree480_t4_b2_c565 chk_kl5Tree480_t4_b2_c566 chk_kl5Tree480_t4_b2_c567 chk_kl5Tree480_t4_b2_c568
private theorem chk_kl5Tree480_t4_b2_c570 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 217 3125 kl5Tree480_t4_b2_c570 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c571 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 842 3125 kl5Tree480_t4_b2_c571 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c572 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1467 3125 kl5Tree480_t4_b2_c572 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c573 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2092 3125 kl5Tree480_t4_b2_c573 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c574 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2717 3125 kl5Tree480_t4_b2_c574 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n569 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 217 625 kl5Tree480_t4_b2_n569 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c570 chk_kl5Tree480_t4_b2_c571 chk_kl5Tree480_t4_b2_c572 chk_kl5Tree480_t4_b2_c573 chk_kl5Tree480_t4_b2_c574
private theorem chk_kl5Tree480_t4_b2_c576 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 342 3125 kl5Tree480_t4_b2_c576 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c577 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 967 3125 kl5Tree480_t4_b2_c577 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c578 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1592 3125 kl5Tree480_t4_b2_c578 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c579 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2217 3125 kl5Tree480_t4_b2_c579 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c580 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2842 3125 kl5Tree480_t4_b2_c580 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n575 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 342 625 kl5Tree480_t4_b2_n575 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c576 chk_kl5Tree480_t4_b2_c577 chk_kl5Tree480_t4_b2_c578 chk_kl5Tree480_t4_b2_c579 chk_kl5Tree480_t4_b2_c580
private theorem chk_kl5Tree480_t4_b2_c582 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 467 3125 kl5Tree480_t4_b2_c582 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c583 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1092 3125 kl5Tree480_t4_b2_c583 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c584 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1717 3125 kl5Tree480_t4_b2_c584 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c585 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2342 3125 kl5Tree480_t4_b2_c585 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c586 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2967 3125 kl5Tree480_t4_b2_c586 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n581 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 467 625 kl5Tree480_t4_b2_n581 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c582 chk_kl5Tree480_t4_b2_c583 chk_kl5Tree480_t4_b2_c584 chk_kl5Tree480_t4_b2_c585 chk_kl5Tree480_t4_b2_c586
private theorem chk_kl5Tree480_t4_b2_c588 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 592 3125 kl5Tree480_t4_b2_c588 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c589 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1217 3125 kl5Tree480_t4_b2_c589 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c590 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1842 3125 kl5Tree480_t4_b2_c590 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c591 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2467 3125 kl5Tree480_t4_b2_c591 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c592 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3092 3125 kl5Tree480_t4_b2_c592 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n587 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 592 625 kl5Tree480_t4_b2_n587 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c588 chk_kl5Tree480_t4_b2_c589 chk_kl5Tree480_t4_b2_c590 chk_kl5Tree480_t4_b2_c591 chk_kl5Tree480_t4_b2_c592
private theorem chk_kl5Tree480_t4_b2_n562 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 92 125 kl5Tree480_t4_b2_n562 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_n563 chk_kl5Tree480_t4_b2_n569 chk_kl5Tree480_t4_b2_n575 chk_kl5Tree480_t4_b2_n581 chk_kl5Tree480_t4_b2_n587
private theorem chk_kl5Tree480_t4_b2_c595 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 117 3125 kl5Tree480_t4_b2_c595 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c596 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 742 3125 kl5Tree480_t4_b2_c596 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c597 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1367 3125 kl5Tree480_t4_b2_c597 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c598 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1992 3125 kl5Tree480_t4_b2_c598 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c599 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2617 3125 kl5Tree480_t4_b2_c599 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n594 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 117 625 kl5Tree480_t4_b2_n594 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c595 chk_kl5Tree480_t4_b2_c596 chk_kl5Tree480_t4_b2_c597 chk_kl5Tree480_t4_b2_c598 chk_kl5Tree480_t4_b2_c599
private theorem chk_kl5Tree480_t4_b2_c601 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 242 3125 kl5Tree480_t4_b2_c601 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c602 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 867 3125 kl5Tree480_t4_b2_c602 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c603 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1492 3125 kl5Tree480_t4_b2_c603 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c604 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2117 3125 kl5Tree480_t4_b2_c604 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c605 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2742 3125 kl5Tree480_t4_b2_c605 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n600 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 242 625 kl5Tree480_t4_b2_n600 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c601 chk_kl5Tree480_t4_b2_c602 chk_kl5Tree480_t4_b2_c603 chk_kl5Tree480_t4_b2_c604 chk_kl5Tree480_t4_b2_c605
private theorem chk_kl5Tree480_t4_b2_c607 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 367 3125 kl5Tree480_t4_b2_c607 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c608 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 992 3125 kl5Tree480_t4_b2_c608 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c609 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1617 3125 kl5Tree480_t4_b2_c609 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c610 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2242 3125 kl5Tree480_t4_b2_c610 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c611 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2867 3125 kl5Tree480_t4_b2_c611 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n606 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 367 625 kl5Tree480_t4_b2_n606 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c607 chk_kl5Tree480_t4_b2_c608 chk_kl5Tree480_t4_b2_c609 chk_kl5Tree480_t4_b2_c610 chk_kl5Tree480_t4_b2_c611
private theorem chk_kl5Tree480_t4_b2_c613 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 492 3125 kl5Tree480_t4_b2_c613 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c614 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1117 3125 kl5Tree480_t4_b2_c614 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c615 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1742 3125 kl5Tree480_t4_b2_c615 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c616 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2367 3125 kl5Tree480_t4_b2_c616 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c617 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2992 3125 kl5Tree480_t4_b2_c617 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n612 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 492 625 kl5Tree480_t4_b2_n612 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c613 chk_kl5Tree480_t4_b2_c614 chk_kl5Tree480_t4_b2_c615 chk_kl5Tree480_t4_b2_c616 chk_kl5Tree480_t4_b2_c617
private theorem chk_kl5Tree480_t4_b2_c619 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 617 3125 kl5Tree480_t4_b2_c619 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c620 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1242 3125 kl5Tree480_t4_b2_c620 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c621 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1867 3125 kl5Tree480_t4_b2_c621 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c622 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2492 3125 kl5Tree480_t4_b2_c622 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c623 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3117 3125 kl5Tree480_t4_b2_c623 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n618 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 617 625 kl5Tree480_t4_b2_n618 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c619 chk_kl5Tree480_t4_b2_c620 chk_kl5Tree480_t4_b2_c621 chk_kl5Tree480_t4_b2_c622 chk_kl5Tree480_t4_b2_c623
private theorem chk_kl5Tree480_t4_b2_n593 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 117 125 kl5Tree480_t4_b2_n593 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_n594 chk_kl5Tree480_t4_b2_n600 chk_kl5Tree480_t4_b2_n606 chk_kl5Tree480_t4_b2_n612 chk_kl5Tree480_t4_b2_n618
private theorem chk_kl5Tree480_t4_b2_n468 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 2 17 25 kl5Tree480_t4_b2_n468 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_n469 chk_kl5Tree480_t4_b2_n500 chk_kl5Tree480_t4_b2_n531 chk_kl5Tree480_t4_b2_n562 chk_kl5Tree480_t4_b2_n593
private theorem chk_kl5Tree480_t4_b2_c627 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 22 3125 kl5Tree480_t4_b2_c627 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c628 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 647 3125 kl5Tree480_t4_b2_c628 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c629 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1272 3125 kl5Tree480_t4_b2_c629 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c630 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1897 3125 kl5Tree480_t4_b2_c630 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c631 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2522 3125 kl5Tree480_t4_b2_c631 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n626 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 22 625 kl5Tree480_t4_b2_n626 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c627 chk_kl5Tree480_t4_b2_c628 chk_kl5Tree480_t4_b2_c629 chk_kl5Tree480_t4_b2_c630 chk_kl5Tree480_t4_b2_c631
private theorem chk_kl5Tree480_t4_b2_c633 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 147 3125 kl5Tree480_t4_b2_c633 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c634 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 772 3125 kl5Tree480_t4_b2_c634 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c635 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1397 3125 kl5Tree480_t4_b2_c635 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c636 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2022 3125 kl5Tree480_t4_b2_c636 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c637 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2647 3125 kl5Tree480_t4_b2_c637 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n632 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 147 625 kl5Tree480_t4_b2_n632 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c633 chk_kl5Tree480_t4_b2_c634 chk_kl5Tree480_t4_b2_c635 chk_kl5Tree480_t4_b2_c636 chk_kl5Tree480_t4_b2_c637
private theorem chk_kl5Tree480_t4_b2_c639 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 272 3125 kl5Tree480_t4_b2_c639 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c640 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 897 3125 kl5Tree480_t4_b2_c640 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c641 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1522 3125 kl5Tree480_t4_b2_c641 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c642 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2147 3125 kl5Tree480_t4_b2_c642 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c643 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2772 3125 kl5Tree480_t4_b2_c643 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n638 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 272 625 kl5Tree480_t4_b2_n638 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c639 chk_kl5Tree480_t4_b2_c640 chk_kl5Tree480_t4_b2_c641 chk_kl5Tree480_t4_b2_c642 chk_kl5Tree480_t4_b2_c643
private theorem chk_kl5Tree480_t4_b2_c645 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 397 3125 kl5Tree480_t4_b2_c645 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c646 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1022 3125 kl5Tree480_t4_b2_c646 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c647 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1647 3125 kl5Tree480_t4_b2_c647 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c648 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2272 3125 kl5Tree480_t4_b2_c648 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c649 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2897 3125 kl5Tree480_t4_b2_c649 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n644 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 397 625 kl5Tree480_t4_b2_n644 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c645 chk_kl5Tree480_t4_b2_c646 chk_kl5Tree480_t4_b2_c647 chk_kl5Tree480_t4_b2_c648 chk_kl5Tree480_t4_b2_c649
private theorem chk_kl5Tree480_t4_b2_c651 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 522 3125 kl5Tree480_t4_b2_c651 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c652 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1147 3125 kl5Tree480_t4_b2_c652 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c653 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1772 3125 kl5Tree480_t4_b2_c653 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c654 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2397 3125 kl5Tree480_t4_b2_c654 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c655 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3022 3125 kl5Tree480_t4_b2_c655 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n650 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 522 625 kl5Tree480_t4_b2_n650 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c651 chk_kl5Tree480_t4_b2_c652 chk_kl5Tree480_t4_b2_c653 chk_kl5Tree480_t4_b2_c654 chk_kl5Tree480_t4_b2_c655
private theorem chk_kl5Tree480_t4_b2_n625 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 22 125 kl5Tree480_t4_b2_n625 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_n626 chk_kl5Tree480_t4_b2_n632 chk_kl5Tree480_t4_b2_n638 chk_kl5Tree480_t4_b2_n644 chk_kl5Tree480_t4_b2_n650
private theorem chk_kl5Tree480_t4_b2_c658 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 47 3125 kl5Tree480_t4_b2_c658 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c659 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 672 3125 kl5Tree480_t4_b2_c659 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c660 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1297 3125 kl5Tree480_t4_b2_c660 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c661 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1922 3125 kl5Tree480_t4_b2_c661 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c662 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2547 3125 kl5Tree480_t4_b2_c662 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n657 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 47 625 kl5Tree480_t4_b2_n657 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c658 chk_kl5Tree480_t4_b2_c659 chk_kl5Tree480_t4_b2_c660 chk_kl5Tree480_t4_b2_c661 chk_kl5Tree480_t4_b2_c662
private theorem chk_kl5Tree480_t4_b2_c664 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 172 3125 kl5Tree480_t4_b2_c664 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c665 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 797 3125 kl5Tree480_t4_b2_c665 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c666 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1422 3125 kl5Tree480_t4_b2_c666 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c667 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2047 3125 kl5Tree480_t4_b2_c667 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c668 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2672 3125 kl5Tree480_t4_b2_c668 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n663 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 172 625 kl5Tree480_t4_b2_n663 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c664 chk_kl5Tree480_t4_b2_c665 chk_kl5Tree480_t4_b2_c666 chk_kl5Tree480_t4_b2_c667 chk_kl5Tree480_t4_b2_c668
private theorem chk_kl5Tree480_t4_b2_c670 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 297 3125 kl5Tree480_t4_b2_c670 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c671 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 922 3125 kl5Tree480_t4_b2_c671 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c672 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1547 3125 kl5Tree480_t4_b2_c672 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c673 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2172 3125 kl5Tree480_t4_b2_c673 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c674 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2797 3125 kl5Tree480_t4_b2_c674 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n669 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 297 625 kl5Tree480_t4_b2_n669 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c670 chk_kl5Tree480_t4_b2_c671 chk_kl5Tree480_t4_b2_c672 chk_kl5Tree480_t4_b2_c673 chk_kl5Tree480_t4_b2_c674
private theorem chk_kl5Tree480_t4_b2_c676 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 422 3125 kl5Tree480_t4_b2_c676 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c677 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1047 3125 kl5Tree480_t4_b2_c677 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c678 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1672 3125 kl5Tree480_t4_b2_c678 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c679 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2297 3125 kl5Tree480_t4_b2_c679 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c680 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2922 3125 kl5Tree480_t4_b2_c680 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n675 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 422 625 kl5Tree480_t4_b2_n675 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c676 chk_kl5Tree480_t4_b2_c677 chk_kl5Tree480_t4_b2_c678 chk_kl5Tree480_t4_b2_c679 chk_kl5Tree480_t4_b2_c680
private theorem chk_kl5Tree480_t4_b2_c682 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 547 3125 kl5Tree480_t4_b2_c682 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c683 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1172 3125 kl5Tree480_t4_b2_c683 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c684 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1797 3125 kl5Tree480_t4_b2_c684 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c685 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2422 3125 kl5Tree480_t4_b2_c685 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c686 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3047 3125 kl5Tree480_t4_b2_c686 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n681 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 547 625 kl5Tree480_t4_b2_n681 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c682 chk_kl5Tree480_t4_b2_c683 chk_kl5Tree480_t4_b2_c684 chk_kl5Tree480_t4_b2_c685 chk_kl5Tree480_t4_b2_c686
private theorem chk_kl5Tree480_t4_b2_n656 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 47 125 kl5Tree480_t4_b2_n656 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_n657 chk_kl5Tree480_t4_b2_n663 chk_kl5Tree480_t4_b2_n669 chk_kl5Tree480_t4_b2_n675 chk_kl5Tree480_t4_b2_n681
private theorem chk_kl5Tree480_t4_b2_c689 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 72 3125 kl5Tree480_t4_b2_c689 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c690 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 697 3125 kl5Tree480_t4_b2_c690 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c691 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1322 3125 kl5Tree480_t4_b2_c691 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c692 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1947 3125 kl5Tree480_t4_b2_c692 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c693 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2572 3125 kl5Tree480_t4_b2_c693 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n688 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 72 625 kl5Tree480_t4_b2_n688 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c689 chk_kl5Tree480_t4_b2_c690 chk_kl5Tree480_t4_b2_c691 chk_kl5Tree480_t4_b2_c692 chk_kl5Tree480_t4_b2_c693
private theorem chk_kl5Tree480_t4_b2_c695 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 197 3125 kl5Tree480_t4_b2_c695 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c696 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 822 3125 kl5Tree480_t4_b2_c696 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c697 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1447 3125 kl5Tree480_t4_b2_c697 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c698 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2072 3125 kl5Tree480_t4_b2_c698 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c699 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2697 3125 kl5Tree480_t4_b2_c699 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n694 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 197 625 kl5Tree480_t4_b2_n694 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c695 chk_kl5Tree480_t4_b2_c696 chk_kl5Tree480_t4_b2_c697 chk_kl5Tree480_t4_b2_c698 chk_kl5Tree480_t4_b2_c699
private theorem chk_kl5Tree480_t4_b2_c701 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 322 3125 kl5Tree480_t4_b2_c701 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c702 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 947 3125 kl5Tree480_t4_b2_c702 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c703 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1572 3125 kl5Tree480_t4_b2_c703 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c704 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2197 3125 kl5Tree480_t4_b2_c704 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c705 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2822 3125 kl5Tree480_t4_b2_c705 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n700 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 322 625 kl5Tree480_t4_b2_n700 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c701 chk_kl5Tree480_t4_b2_c702 chk_kl5Tree480_t4_b2_c703 chk_kl5Tree480_t4_b2_c704 chk_kl5Tree480_t4_b2_c705
private theorem chk_kl5Tree480_t4_b2_c707 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 447 3125 kl5Tree480_t4_b2_c707 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c708 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1072 3125 kl5Tree480_t4_b2_c708 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c709 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1697 3125 kl5Tree480_t4_b2_c709 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c710 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2322 3125 kl5Tree480_t4_b2_c710 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c711 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2947 3125 kl5Tree480_t4_b2_c711 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n706 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 447 625 kl5Tree480_t4_b2_n706 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c707 chk_kl5Tree480_t4_b2_c708 chk_kl5Tree480_t4_b2_c709 chk_kl5Tree480_t4_b2_c710 chk_kl5Tree480_t4_b2_c711
private theorem chk_kl5Tree480_t4_b2_c713 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 572 3125 kl5Tree480_t4_b2_c713 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c714 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1197 3125 kl5Tree480_t4_b2_c714 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c715 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1822 3125 kl5Tree480_t4_b2_c715 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c716 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2447 3125 kl5Tree480_t4_b2_c716 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c717 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3072 3125 kl5Tree480_t4_b2_c717 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n712 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 572 625 kl5Tree480_t4_b2_n712 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c713 chk_kl5Tree480_t4_b2_c714 chk_kl5Tree480_t4_b2_c715 chk_kl5Tree480_t4_b2_c716 chk_kl5Tree480_t4_b2_c717
private theorem chk_kl5Tree480_t4_b2_n687 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 72 125 kl5Tree480_t4_b2_n687 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_n688 chk_kl5Tree480_t4_b2_n694 chk_kl5Tree480_t4_b2_n700 chk_kl5Tree480_t4_b2_n706 chk_kl5Tree480_t4_b2_n712
private theorem chk_kl5Tree480_t4_b2_c720 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 97 3125 kl5Tree480_t4_b2_c720 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c721 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 722 3125 kl5Tree480_t4_b2_c721 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c722 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1347 3125 kl5Tree480_t4_b2_c722 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c723 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1972 3125 kl5Tree480_t4_b2_c723 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c724 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2597 3125 kl5Tree480_t4_b2_c724 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n719 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 97 625 kl5Tree480_t4_b2_n719 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c720 chk_kl5Tree480_t4_b2_c721 chk_kl5Tree480_t4_b2_c722 chk_kl5Tree480_t4_b2_c723 chk_kl5Tree480_t4_b2_c724
private theorem chk_kl5Tree480_t4_b2_c726 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 222 3125 kl5Tree480_t4_b2_c726 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c727 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 847 3125 kl5Tree480_t4_b2_c727 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c728 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1472 3125 kl5Tree480_t4_b2_c728 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c729 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2097 3125 kl5Tree480_t4_b2_c729 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c730 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2722 3125 kl5Tree480_t4_b2_c730 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n725 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 222 625 kl5Tree480_t4_b2_n725 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c726 chk_kl5Tree480_t4_b2_c727 chk_kl5Tree480_t4_b2_c728 chk_kl5Tree480_t4_b2_c729 chk_kl5Tree480_t4_b2_c730
private theorem chk_kl5Tree480_t4_b2_c732 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 347 3125 kl5Tree480_t4_b2_c732 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c733 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 972 3125 kl5Tree480_t4_b2_c733 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c734 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1597 3125 kl5Tree480_t4_b2_c734 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c735 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2222 3125 kl5Tree480_t4_b2_c735 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c736 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2847 3125 kl5Tree480_t4_b2_c736 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n731 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 347 625 kl5Tree480_t4_b2_n731 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c732 chk_kl5Tree480_t4_b2_c733 chk_kl5Tree480_t4_b2_c734 chk_kl5Tree480_t4_b2_c735 chk_kl5Tree480_t4_b2_c736
private theorem chk_kl5Tree480_t4_b2_c738 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 472 3125 kl5Tree480_t4_b2_c738 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c739 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1097 3125 kl5Tree480_t4_b2_c739 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c740 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1722 3125 kl5Tree480_t4_b2_c740 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c741 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2347 3125 kl5Tree480_t4_b2_c741 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c742 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2972 3125 kl5Tree480_t4_b2_c742 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n737 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 472 625 kl5Tree480_t4_b2_n737 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c738 chk_kl5Tree480_t4_b2_c739 chk_kl5Tree480_t4_b2_c740 chk_kl5Tree480_t4_b2_c741 chk_kl5Tree480_t4_b2_c742
private theorem chk_kl5Tree480_t4_b2_c744 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 597 3125 kl5Tree480_t4_b2_c744 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c745 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1222 3125 kl5Tree480_t4_b2_c745 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c746 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1847 3125 kl5Tree480_t4_b2_c746 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c747 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2472 3125 kl5Tree480_t4_b2_c747 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c748 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3097 3125 kl5Tree480_t4_b2_c748 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n743 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 597 625 kl5Tree480_t4_b2_n743 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c744 chk_kl5Tree480_t4_b2_c745 chk_kl5Tree480_t4_b2_c746 chk_kl5Tree480_t4_b2_c747 chk_kl5Tree480_t4_b2_c748
private theorem chk_kl5Tree480_t4_b2_n718 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 97 125 kl5Tree480_t4_b2_n718 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_n719 chk_kl5Tree480_t4_b2_n725 chk_kl5Tree480_t4_b2_n731 chk_kl5Tree480_t4_b2_n737 chk_kl5Tree480_t4_b2_n743
private theorem chk_kl5Tree480_t4_b2_c751 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 122 3125 kl5Tree480_t4_b2_c751 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c752 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 747 3125 kl5Tree480_t4_b2_c752 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c753 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1372 3125 kl5Tree480_t4_b2_c753 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c754 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1997 3125 kl5Tree480_t4_b2_c754 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c755 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2622 3125 kl5Tree480_t4_b2_c755 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n750 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 122 625 kl5Tree480_t4_b2_n750 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c751 chk_kl5Tree480_t4_b2_c752 chk_kl5Tree480_t4_b2_c753 chk_kl5Tree480_t4_b2_c754 chk_kl5Tree480_t4_b2_c755
private theorem chk_kl5Tree480_t4_b2_c757 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 247 3125 kl5Tree480_t4_b2_c757 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c758 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 872 3125 kl5Tree480_t4_b2_c758 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c759 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1497 3125 kl5Tree480_t4_b2_c759 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c760 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2122 3125 kl5Tree480_t4_b2_c760 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c761 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2747 3125 kl5Tree480_t4_b2_c761 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n756 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 247 625 kl5Tree480_t4_b2_n756 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c757 chk_kl5Tree480_t4_b2_c758 chk_kl5Tree480_t4_b2_c759 chk_kl5Tree480_t4_b2_c760 chk_kl5Tree480_t4_b2_c761
private theorem chk_kl5Tree480_t4_b2_c763 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 372 3125 kl5Tree480_t4_b2_c763 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c764 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 997 3125 kl5Tree480_t4_b2_c764 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c765 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1622 3125 kl5Tree480_t4_b2_c765 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c766 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2247 3125 kl5Tree480_t4_b2_c766 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c767 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2872 3125 kl5Tree480_t4_b2_c767 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n762 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 372 625 kl5Tree480_t4_b2_n762 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c763 chk_kl5Tree480_t4_b2_c764 chk_kl5Tree480_t4_b2_c765 chk_kl5Tree480_t4_b2_c766 chk_kl5Tree480_t4_b2_c767
private theorem chk_kl5Tree480_t4_b2_c769 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 497 3125 kl5Tree480_t4_b2_c769 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c770 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1122 3125 kl5Tree480_t4_b2_c770 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c771 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1747 3125 kl5Tree480_t4_b2_c771 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c772 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2372 3125 kl5Tree480_t4_b2_c772 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c773 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2997 3125 kl5Tree480_t4_b2_c773 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n768 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 497 625 kl5Tree480_t4_b2_n768 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c769 chk_kl5Tree480_t4_b2_c770 chk_kl5Tree480_t4_b2_c771 chk_kl5Tree480_t4_b2_c772 chk_kl5Tree480_t4_b2_c773
private theorem chk_kl5Tree480_t4_b2_c775 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 622 3125 kl5Tree480_t4_b2_c775 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c776 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1247 3125 kl5Tree480_t4_b2_c776 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c777 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1872 3125 kl5Tree480_t4_b2_c777 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c778 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2497 3125 kl5Tree480_t4_b2_c778 = true := rfl
private theorem chk_kl5Tree480_t4_b2_c779 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3122 3125 kl5Tree480_t4_b2_c779 = true := rfl
private theorem chk_kl5Tree480_t4_b2_n774 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 622 625 kl5Tree480_t4_b2_n774 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_c775 chk_kl5Tree480_t4_b2_c776 chk_kl5Tree480_t4_b2_c777 chk_kl5Tree480_t4_b2_c778 chk_kl5Tree480_t4_b2_c779
private theorem chk_kl5Tree480_t4_b2_n749 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 122 125 kl5Tree480_t4_b2_n749 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_n750 chk_kl5Tree480_t4_b2_n756 chk_kl5Tree480_t4_b2_n762 chk_kl5Tree480_t4_b2_n768 chk_kl5Tree480_t4_b2_n774
private theorem chk_kl5Tree480_t4_b2_n624 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 2 22 25 kl5Tree480_t4_b2_n624 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_n625 chk_kl5Tree480_t4_b2_n656 chk_kl5Tree480_t4_b2_n687 chk_kl5Tree480_t4_b2_n718 chk_kl5Tree480_t4_b2_n749

/-- Verified check shard for `kl5Tree480_t4_c2` (79,045 leaves). -/
theorem kl5Tree480_t4_c2_check : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 kl5Params480.wl kl5Params480.w16 kl5Params480.w5_4 1 2 5 kl5Tree480_t4_c2 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b2_n0 chk_kl5Tree480_t4_b2_n156 chk_kl5Tree480_t4_b2_n312 chk_kl5Tree480_t4_b2_n468 chk_kl5Tree480_t4_b2_n624

end
