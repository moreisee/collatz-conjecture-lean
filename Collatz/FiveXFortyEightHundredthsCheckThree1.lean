module

public import Collatz.FiveXFortyEightHundredthsTreeZero
public import Collatz.FiveXFortyEightHundredthsTreeOne
public import Collatz.FiveXFortyEightHundredthsTreeThree
public import Collatz.FiveXFortyEightHundredthsTreeFour

/-! # `5x + 1` `0.480` Check Shard `t3_c1` (65,945 leaves) -/

@[expose] public section

private theorem chk_kl5Tree480_t3_b1_c3 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1 3125 kl5Tree480_t3_b1_c3 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c4 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 626 3125 kl5Tree480_t3_b1_c4 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c5 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1251 3125 kl5Tree480_t3_b1_c5 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c6 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1876 3125 kl5Tree480_t3_b1_c6 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c7 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2501 3125 kl5Tree480_t3_b1_c7 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n2 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 1 625 kl5Tree480_t3_b1_n2 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c3 chk_kl5Tree480_t3_b1_c4 chk_kl5Tree480_t3_b1_c5 chk_kl5Tree480_t3_b1_c6 chk_kl5Tree480_t3_b1_c7
private theorem chk_kl5Tree480_t3_b1_c9 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 126 3125 kl5Tree480_t3_b1_c9 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c10 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 751 3125 kl5Tree480_t3_b1_c10 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c11 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1376 3125 kl5Tree480_t3_b1_c11 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c12 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2001 3125 kl5Tree480_t3_b1_c12 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c13 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2626 3125 kl5Tree480_t3_b1_c13 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n8 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 126 625 kl5Tree480_t3_b1_n8 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c9 chk_kl5Tree480_t3_b1_c10 chk_kl5Tree480_t3_b1_c11 chk_kl5Tree480_t3_b1_c12 chk_kl5Tree480_t3_b1_c13
private theorem chk_kl5Tree480_t3_b1_c15 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 251 3125 kl5Tree480_t3_b1_c15 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c16 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 876 3125 kl5Tree480_t3_b1_c16 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c17 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1501 3125 kl5Tree480_t3_b1_c17 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c18 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2126 3125 kl5Tree480_t3_b1_c18 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c19 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2751 3125 kl5Tree480_t3_b1_c19 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n14 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 251 625 kl5Tree480_t3_b1_n14 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c15 chk_kl5Tree480_t3_b1_c16 chk_kl5Tree480_t3_b1_c17 chk_kl5Tree480_t3_b1_c18 chk_kl5Tree480_t3_b1_c19
private theorem chk_kl5Tree480_t3_b1_c21 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 376 3125 kl5Tree480_t3_b1_c21 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c22 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1001 3125 kl5Tree480_t3_b1_c22 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c23 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1626 3125 kl5Tree480_t3_b1_c23 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c24 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2251 3125 kl5Tree480_t3_b1_c24 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c25 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2876 3125 kl5Tree480_t3_b1_c25 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n20 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 376 625 kl5Tree480_t3_b1_n20 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c21 chk_kl5Tree480_t3_b1_c22 chk_kl5Tree480_t3_b1_c23 chk_kl5Tree480_t3_b1_c24 chk_kl5Tree480_t3_b1_c25
private theorem chk_kl5Tree480_t3_b1_c27 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 501 3125 kl5Tree480_t3_b1_c27 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c28 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1126 3125 kl5Tree480_t3_b1_c28 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c29 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1751 3125 kl5Tree480_t3_b1_c29 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c30 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2376 3125 kl5Tree480_t3_b1_c30 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c31 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3001 3125 kl5Tree480_t3_b1_c31 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n26 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 501 625 kl5Tree480_t3_b1_n26 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c27 chk_kl5Tree480_t3_b1_c28 chk_kl5Tree480_t3_b1_c29 chk_kl5Tree480_t3_b1_c30 chk_kl5Tree480_t3_b1_c31
private theorem chk_kl5Tree480_t3_b1_n1 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 1 125 kl5Tree480_t3_b1_n1 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_n2 chk_kl5Tree480_t3_b1_n8 chk_kl5Tree480_t3_b1_n14 chk_kl5Tree480_t3_b1_n20 chk_kl5Tree480_t3_b1_n26
private theorem chk_kl5Tree480_t3_b1_c34 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 26 3125 kl5Tree480_t3_b1_c34 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c35 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 651 3125 kl5Tree480_t3_b1_c35 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c36 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1276 3125 kl5Tree480_t3_b1_c36 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c37 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1901 3125 kl5Tree480_t3_b1_c37 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c38 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2526 3125 kl5Tree480_t3_b1_c38 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n33 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 26 625 kl5Tree480_t3_b1_n33 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c34 chk_kl5Tree480_t3_b1_c35 chk_kl5Tree480_t3_b1_c36 chk_kl5Tree480_t3_b1_c37 chk_kl5Tree480_t3_b1_c38
private theorem chk_kl5Tree480_t3_b1_c40 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 151 3125 kl5Tree480_t3_b1_c40 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c41 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 776 3125 kl5Tree480_t3_b1_c41 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c42 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1401 3125 kl5Tree480_t3_b1_c42 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c43 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2026 3125 kl5Tree480_t3_b1_c43 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c44 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2651 3125 kl5Tree480_t3_b1_c44 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n39 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 151 625 kl5Tree480_t3_b1_n39 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c40 chk_kl5Tree480_t3_b1_c41 chk_kl5Tree480_t3_b1_c42 chk_kl5Tree480_t3_b1_c43 chk_kl5Tree480_t3_b1_c44
private theorem chk_kl5Tree480_t3_b1_c46 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 276 3125 kl5Tree480_t3_b1_c46 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c47 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 901 3125 kl5Tree480_t3_b1_c47 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c48 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1526 3125 kl5Tree480_t3_b1_c48 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c49 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2151 3125 kl5Tree480_t3_b1_c49 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c50 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2776 3125 kl5Tree480_t3_b1_c50 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n45 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 276 625 kl5Tree480_t3_b1_n45 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c46 chk_kl5Tree480_t3_b1_c47 chk_kl5Tree480_t3_b1_c48 chk_kl5Tree480_t3_b1_c49 chk_kl5Tree480_t3_b1_c50
private theorem chk_kl5Tree480_t3_b1_c52 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 401 3125 kl5Tree480_t3_b1_c52 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c53 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1026 3125 kl5Tree480_t3_b1_c53 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c54 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1651 3125 kl5Tree480_t3_b1_c54 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c55 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2276 3125 kl5Tree480_t3_b1_c55 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c56 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2901 3125 kl5Tree480_t3_b1_c56 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n51 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 401 625 kl5Tree480_t3_b1_n51 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c52 chk_kl5Tree480_t3_b1_c53 chk_kl5Tree480_t3_b1_c54 chk_kl5Tree480_t3_b1_c55 chk_kl5Tree480_t3_b1_c56
private theorem chk_kl5Tree480_t3_b1_c58 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 526 3125 kl5Tree480_t3_b1_c58 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c59 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1151 3125 kl5Tree480_t3_b1_c59 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c60 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1776 3125 kl5Tree480_t3_b1_c60 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c61 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2401 3125 kl5Tree480_t3_b1_c61 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c62 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3026 3125 kl5Tree480_t3_b1_c62 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n57 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 526 625 kl5Tree480_t3_b1_n57 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c58 chk_kl5Tree480_t3_b1_c59 chk_kl5Tree480_t3_b1_c60 chk_kl5Tree480_t3_b1_c61 chk_kl5Tree480_t3_b1_c62
private theorem chk_kl5Tree480_t3_b1_n32 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 26 125 kl5Tree480_t3_b1_n32 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_n33 chk_kl5Tree480_t3_b1_n39 chk_kl5Tree480_t3_b1_n45 chk_kl5Tree480_t3_b1_n51 chk_kl5Tree480_t3_b1_n57
private theorem chk_kl5Tree480_t3_b1_c65 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 51 3125 kl5Tree480_t3_b1_c65 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c66 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 676 3125 kl5Tree480_t3_b1_c66 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c67 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1301 3125 kl5Tree480_t3_b1_c67 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c68 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1926 3125 kl5Tree480_t3_b1_c68 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c69 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2551 3125 kl5Tree480_t3_b1_c69 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n64 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 51 625 kl5Tree480_t3_b1_n64 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c65 chk_kl5Tree480_t3_b1_c66 chk_kl5Tree480_t3_b1_c67 chk_kl5Tree480_t3_b1_c68 chk_kl5Tree480_t3_b1_c69
private theorem chk_kl5Tree480_t3_b1_c71 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 176 3125 kl5Tree480_t3_b1_c71 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c72 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 801 3125 kl5Tree480_t3_b1_c72 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c73 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1426 3125 kl5Tree480_t3_b1_c73 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c74 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2051 3125 kl5Tree480_t3_b1_c74 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c75 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2676 3125 kl5Tree480_t3_b1_c75 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n70 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 176 625 kl5Tree480_t3_b1_n70 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c71 chk_kl5Tree480_t3_b1_c72 chk_kl5Tree480_t3_b1_c73 chk_kl5Tree480_t3_b1_c74 chk_kl5Tree480_t3_b1_c75
private theorem chk_kl5Tree480_t3_b1_c77 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 301 3125 kl5Tree480_t3_b1_c77 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c78 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 926 3125 kl5Tree480_t3_b1_c78 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c79 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1551 3125 kl5Tree480_t3_b1_c79 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c80 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2176 3125 kl5Tree480_t3_b1_c80 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c81 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2801 3125 kl5Tree480_t3_b1_c81 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n76 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 301 625 kl5Tree480_t3_b1_n76 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c77 chk_kl5Tree480_t3_b1_c78 chk_kl5Tree480_t3_b1_c79 chk_kl5Tree480_t3_b1_c80 chk_kl5Tree480_t3_b1_c81
private theorem chk_kl5Tree480_t3_b1_c83 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 426 3125 kl5Tree480_t3_b1_c83 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c84 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1051 3125 kl5Tree480_t3_b1_c84 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c85 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1676 3125 kl5Tree480_t3_b1_c85 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c86 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2301 3125 kl5Tree480_t3_b1_c86 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c87 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2926 3125 kl5Tree480_t3_b1_c87 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n82 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 426 625 kl5Tree480_t3_b1_n82 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c83 chk_kl5Tree480_t3_b1_c84 chk_kl5Tree480_t3_b1_c85 chk_kl5Tree480_t3_b1_c86 chk_kl5Tree480_t3_b1_c87
private theorem chk_kl5Tree480_t3_b1_c89 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 551 3125 kl5Tree480_t3_b1_c89 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c90 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1176 3125 kl5Tree480_t3_b1_c90 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c91 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1801 3125 kl5Tree480_t3_b1_c91 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c92 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2426 3125 kl5Tree480_t3_b1_c92 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c93 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3051 3125 kl5Tree480_t3_b1_c93 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n88 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 551 625 kl5Tree480_t3_b1_n88 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c89 chk_kl5Tree480_t3_b1_c90 chk_kl5Tree480_t3_b1_c91 chk_kl5Tree480_t3_b1_c92 chk_kl5Tree480_t3_b1_c93
private theorem chk_kl5Tree480_t3_b1_n63 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 51 125 kl5Tree480_t3_b1_n63 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_n64 chk_kl5Tree480_t3_b1_n70 chk_kl5Tree480_t3_b1_n76 chk_kl5Tree480_t3_b1_n82 chk_kl5Tree480_t3_b1_n88
private theorem chk_kl5Tree480_t3_b1_c96 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 76 3125 kl5Tree480_t3_b1_c96 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c97 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 701 3125 kl5Tree480_t3_b1_c97 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c98 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1326 3125 kl5Tree480_t3_b1_c98 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c99 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1951 3125 kl5Tree480_t3_b1_c99 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c100 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2576 3125 kl5Tree480_t3_b1_c100 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n95 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 76 625 kl5Tree480_t3_b1_n95 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c96 chk_kl5Tree480_t3_b1_c97 chk_kl5Tree480_t3_b1_c98 chk_kl5Tree480_t3_b1_c99 chk_kl5Tree480_t3_b1_c100
private theorem chk_kl5Tree480_t3_b1_c102 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 201 3125 kl5Tree480_t3_b1_c102 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c103 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 826 3125 kl5Tree480_t3_b1_c103 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c104 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1451 3125 kl5Tree480_t3_b1_c104 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c105 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2076 3125 kl5Tree480_t3_b1_c105 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c106 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2701 3125 kl5Tree480_t3_b1_c106 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n101 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 201 625 kl5Tree480_t3_b1_n101 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c102 chk_kl5Tree480_t3_b1_c103 chk_kl5Tree480_t3_b1_c104 chk_kl5Tree480_t3_b1_c105 chk_kl5Tree480_t3_b1_c106
private theorem chk_kl5Tree480_t3_b1_c108 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 326 3125 kl5Tree480_t3_b1_c108 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c109 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 951 3125 kl5Tree480_t3_b1_c109 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c110 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1576 3125 kl5Tree480_t3_b1_c110 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c111 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2201 3125 kl5Tree480_t3_b1_c111 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c112 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2826 3125 kl5Tree480_t3_b1_c112 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n107 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 326 625 kl5Tree480_t3_b1_n107 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c108 chk_kl5Tree480_t3_b1_c109 chk_kl5Tree480_t3_b1_c110 chk_kl5Tree480_t3_b1_c111 chk_kl5Tree480_t3_b1_c112
private theorem chk_kl5Tree480_t3_b1_c114 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 451 3125 kl5Tree480_t3_b1_c114 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c115 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1076 3125 kl5Tree480_t3_b1_c115 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c116 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1701 3125 kl5Tree480_t3_b1_c116 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c117 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2326 3125 kl5Tree480_t3_b1_c117 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c118 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2951 3125 kl5Tree480_t3_b1_c118 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n113 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 451 625 kl5Tree480_t3_b1_n113 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c114 chk_kl5Tree480_t3_b1_c115 chk_kl5Tree480_t3_b1_c116 chk_kl5Tree480_t3_b1_c117 chk_kl5Tree480_t3_b1_c118
private theorem chk_kl5Tree480_t3_b1_c120 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 576 3125 kl5Tree480_t3_b1_c120 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c121 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1201 3125 kl5Tree480_t3_b1_c121 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c122 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1826 3125 kl5Tree480_t3_b1_c122 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c123 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2451 3125 kl5Tree480_t3_b1_c123 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c124 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3076 3125 kl5Tree480_t3_b1_c124 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n119 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 576 625 kl5Tree480_t3_b1_n119 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c120 chk_kl5Tree480_t3_b1_c121 chk_kl5Tree480_t3_b1_c122 chk_kl5Tree480_t3_b1_c123 chk_kl5Tree480_t3_b1_c124
private theorem chk_kl5Tree480_t3_b1_n94 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 76 125 kl5Tree480_t3_b1_n94 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_n95 chk_kl5Tree480_t3_b1_n101 chk_kl5Tree480_t3_b1_n107 chk_kl5Tree480_t3_b1_n113 chk_kl5Tree480_t3_b1_n119
private theorem chk_kl5Tree480_t3_b1_c127 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 101 3125 kl5Tree480_t3_b1_c127 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c128 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 726 3125 kl5Tree480_t3_b1_c128 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c129 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1351 3125 kl5Tree480_t3_b1_c129 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c130 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1976 3125 kl5Tree480_t3_b1_c130 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c131 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2601 3125 kl5Tree480_t3_b1_c131 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n126 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 101 625 kl5Tree480_t3_b1_n126 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c127 chk_kl5Tree480_t3_b1_c128 chk_kl5Tree480_t3_b1_c129 chk_kl5Tree480_t3_b1_c130 chk_kl5Tree480_t3_b1_c131
private theorem chk_kl5Tree480_t3_b1_c133 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 226 3125 kl5Tree480_t3_b1_c133 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c134 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 851 3125 kl5Tree480_t3_b1_c134 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c135 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1476 3125 kl5Tree480_t3_b1_c135 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c136 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2101 3125 kl5Tree480_t3_b1_c136 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c137 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2726 3125 kl5Tree480_t3_b1_c137 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n132 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 226 625 kl5Tree480_t3_b1_n132 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c133 chk_kl5Tree480_t3_b1_c134 chk_kl5Tree480_t3_b1_c135 chk_kl5Tree480_t3_b1_c136 chk_kl5Tree480_t3_b1_c137
private theorem chk_kl5Tree480_t3_b1_c139 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 351 3125 kl5Tree480_t3_b1_c139 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c140 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 976 3125 kl5Tree480_t3_b1_c140 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c141 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1601 3125 kl5Tree480_t3_b1_c141 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c142 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2226 3125 kl5Tree480_t3_b1_c142 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c143 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2851 3125 kl5Tree480_t3_b1_c143 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n138 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 351 625 kl5Tree480_t3_b1_n138 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c139 chk_kl5Tree480_t3_b1_c140 chk_kl5Tree480_t3_b1_c141 chk_kl5Tree480_t3_b1_c142 chk_kl5Tree480_t3_b1_c143
private theorem chk_kl5Tree480_t3_b1_c145 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 476 3125 kl5Tree480_t3_b1_c145 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c146 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1101 3125 kl5Tree480_t3_b1_c146 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c147 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1726 3125 kl5Tree480_t3_b1_c147 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c148 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2351 3125 kl5Tree480_t3_b1_c148 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c149 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2976 3125 kl5Tree480_t3_b1_c149 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n144 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 476 625 kl5Tree480_t3_b1_n144 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c145 chk_kl5Tree480_t3_b1_c146 chk_kl5Tree480_t3_b1_c147 chk_kl5Tree480_t3_b1_c148 chk_kl5Tree480_t3_b1_c149
private theorem chk_kl5Tree480_t3_b1_c151 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 601 3125 kl5Tree480_t3_b1_c151 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c152 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1226 3125 kl5Tree480_t3_b1_c152 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c153 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1851 3125 kl5Tree480_t3_b1_c153 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c154 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2476 3125 kl5Tree480_t3_b1_c154 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c155 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3101 3125 kl5Tree480_t3_b1_c155 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n150 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 601 625 kl5Tree480_t3_b1_n150 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c151 chk_kl5Tree480_t3_b1_c152 chk_kl5Tree480_t3_b1_c153 chk_kl5Tree480_t3_b1_c154 chk_kl5Tree480_t3_b1_c155
private theorem chk_kl5Tree480_t3_b1_n125 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 101 125 kl5Tree480_t3_b1_n125 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_n126 chk_kl5Tree480_t3_b1_n132 chk_kl5Tree480_t3_b1_n138 chk_kl5Tree480_t3_b1_n144 chk_kl5Tree480_t3_b1_n150
private theorem chk_kl5Tree480_t3_b1_n0 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 2 1 25 kl5Tree480_t3_b1_n0 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_n1 chk_kl5Tree480_t3_b1_n32 chk_kl5Tree480_t3_b1_n63 chk_kl5Tree480_t3_b1_n94 chk_kl5Tree480_t3_b1_n125
private theorem chk_kl5Tree480_t3_b1_c159 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 6 3125 kl5Tree480_t3_b1_c159 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c160 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 631 3125 kl5Tree480_t3_b1_c160 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c161 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1256 3125 kl5Tree480_t3_b1_c161 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c162 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1881 3125 kl5Tree480_t3_b1_c162 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c163 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2506 3125 kl5Tree480_t3_b1_c163 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n158 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 6 625 kl5Tree480_t3_b1_n158 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c159 chk_kl5Tree480_t3_b1_c160 chk_kl5Tree480_t3_b1_c161 chk_kl5Tree480_t3_b1_c162 chk_kl5Tree480_t3_b1_c163
private theorem chk_kl5Tree480_t3_b1_c164 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 131 625 kl5Tree480_t3_b1_c164 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c166 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 256 3125 kl5Tree480_t3_b1_c166 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c167 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 881 3125 kl5Tree480_t3_b1_c167 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c168 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1506 3125 kl5Tree480_t3_b1_c168 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c169 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2131 3125 kl5Tree480_t3_b1_c169 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c170 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2756 3125 kl5Tree480_t3_b1_c170 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n165 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 256 625 kl5Tree480_t3_b1_n165 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c166 chk_kl5Tree480_t3_b1_c167 chk_kl5Tree480_t3_b1_c168 chk_kl5Tree480_t3_b1_c169 chk_kl5Tree480_t3_b1_c170
private theorem chk_kl5Tree480_t3_b1_c172 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 381 3125 kl5Tree480_t3_b1_c172 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c173 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1006 3125 kl5Tree480_t3_b1_c173 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c174 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1631 3125 kl5Tree480_t3_b1_c174 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c175 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2256 3125 kl5Tree480_t3_b1_c175 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c176 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2881 3125 kl5Tree480_t3_b1_c176 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n171 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 381 625 kl5Tree480_t3_b1_n171 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c172 chk_kl5Tree480_t3_b1_c173 chk_kl5Tree480_t3_b1_c174 chk_kl5Tree480_t3_b1_c175 chk_kl5Tree480_t3_b1_c176
private theorem chk_kl5Tree480_t3_b1_c178 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 506 3125 kl5Tree480_t3_b1_c178 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c179 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1131 3125 kl5Tree480_t3_b1_c179 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c180 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1756 3125 kl5Tree480_t3_b1_c180 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c181 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2381 3125 kl5Tree480_t3_b1_c181 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c182 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3006 3125 kl5Tree480_t3_b1_c182 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n177 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 506 625 kl5Tree480_t3_b1_n177 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c178 chk_kl5Tree480_t3_b1_c179 chk_kl5Tree480_t3_b1_c180 chk_kl5Tree480_t3_b1_c181 chk_kl5Tree480_t3_b1_c182
private theorem chk_kl5Tree480_t3_b1_n157 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 6 125 kl5Tree480_t3_b1_n157 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_n158 chk_kl5Tree480_t3_b1_c164 chk_kl5Tree480_t3_b1_n165 chk_kl5Tree480_t3_b1_n171 chk_kl5Tree480_t3_b1_n177
private theorem chk_kl5Tree480_t3_b1_c185 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 31 3125 kl5Tree480_t3_b1_c185 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c186 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 656 3125 kl5Tree480_t3_b1_c186 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c187 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1281 3125 kl5Tree480_t3_b1_c187 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c188 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1906 3125 kl5Tree480_t3_b1_c188 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c189 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2531 3125 kl5Tree480_t3_b1_c189 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n184 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 31 625 kl5Tree480_t3_b1_n184 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c185 chk_kl5Tree480_t3_b1_c186 chk_kl5Tree480_t3_b1_c187 chk_kl5Tree480_t3_b1_c188 chk_kl5Tree480_t3_b1_c189
private theorem chk_kl5Tree480_t3_b1_c191 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 156 3125 kl5Tree480_t3_b1_c191 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c192 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 781 3125 kl5Tree480_t3_b1_c192 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c193 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1406 3125 kl5Tree480_t3_b1_c193 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c194 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2031 3125 kl5Tree480_t3_b1_c194 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c195 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2656 3125 kl5Tree480_t3_b1_c195 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n190 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 156 625 kl5Tree480_t3_b1_n190 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c191 chk_kl5Tree480_t3_b1_c192 chk_kl5Tree480_t3_b1_c193 chk_kl5Tree480_t3_b1_c194 chk_kl5Tree480_t3_b1_c195
private theorem chk_kl5Tree480_t3_b1_c196 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 281 625 kl5Tree480_t3_b1_c196 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c198 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 406 3125 kl5Tree480_t3_b1_c198 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c199 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1031 3125 kl5Tree480_t3_b1_c199 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c200 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1656 3125 kl5Tree480_t3_b1_c200 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c201 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2281 3125 kl5Tree480_t3_b1_c201 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c202 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2906 3125 kl5Tree480_t3_b1_c202 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n197 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 406 625 kl5Tree480_t3_b1_n197 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c198 chk_kl5Tree480_t3_b1_c199 chk_kl5Tree480_t3_b1_c200 chk_kl5Tree480_t3_b1_c201 chk_kl5Tree480_t3_b1_c202
private theorem chk_kl5Tree480_t3_b1_c203 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 531 625 kl5Tree480_t3_b1_c203 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n183 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 31 125 kl5Tree480_t3_b1_n183 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_n184 chk_kl5Tree480_t3_b1_n190 chk_kl5Tree480_t3_b1_c196 chk_kl5Tree480_t3_b1_n197 chk_kl5Tree480_t3_b1_c203
private theorem chk_kl5Tree480_t3_b1_c206 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 56 3125 kl5Tree480_t3_b1_c206 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c207 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 681 3125 kl5Tree480_t3_b1_c207 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c208 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1306 3125 kl5Tree480_t3_b1_c208 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c209 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1931 3125 kl5Tree480_t3_b1_c209 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c210 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2556 3125 kl5Tree480_t3_b1_c210 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n205 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 56 625 kl5Tree480_t3_b1_n205 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c206 chk_kl5Tree480_t3_b1_c207 chk_kl5Tree480_t3_b1_c208 chk_kl5Tree480_t3_b1_c209 chk_kl5Tree480_t3_b1_c210
private theorem chk_kl5Tree480_t3_b1_c212 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 181 3125 kl5Tree480_t3_b1_c212 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c213 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 806 3125 kl5Tree480_t3_b1_c213 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c214 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1431 3125 kl5Tree480_t3_b1_c214 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c215 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2056 3125 kl5Tree480_t3_b1_c215 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c216 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2681 3125 kl5Tree480_t3_b1_c216 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n211 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 181 625 kl5Tree480_t3_b1_n211 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c212 chk_kl5Tree480_t3_b1_c213 chk_kl5Tree480_t3_b1_c214 chk_kl5Tree480_t3_b1_c215 chk_kl5Tree480_t3_b1_c216
private theorem chk_kl5Tree480_t3_b1_c218 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 306 3125 kl5Tree480_t3_b1_c218 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c219 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 931 3125 kl5Tree480_t3_b1_c219 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c220 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1556 3125 kl5Tree480_t3_b1_c220 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c221 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2181 3125 kl5Tree480_t3_b1_c221 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c222 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2806 3125 kl5Tree480_t3_b1_c222 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n217 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 306 625 kl5Tree480_t3_b1_n217 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c218 chk_kl5Tree480_t3_b1_c219 chk_kl5Tree480_t3_b1_c220 chk_kl5Tree480_t3_b1_c221 chk_kl5Tree480_t3_b1_c222
private theorem chk_kl5Tree480_t3_b1_c224 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 431 3125 kl5Tree480_t3_b1_c224 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c225 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1056 3125 kl5Tree480_t3_b1_c225 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c226 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1681 3125 kl5Tree480_t3_b1_c226 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c227 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2306 3125 kl5Tree480_t3_b1_c227 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c228 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2931 3125 kl5Tree480_t3_b1_c228 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n223 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 431 625 kl5Tree480_t3_b1_n223 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c224 chk_kl5Tree480_t3_b1_c225 chk_kl5Tree480_t3_b1_c226 chk_kl5Tree480_t3_b1_c227 chk_kl5Tree480_t3_b1_c228
private theorem chk_kl5Tree480_t3_b1_c230 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 556 3125 kl5Tree480_t3_b1_c230 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c231 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1181 3125 kl5Tree480_t3_b1_c231 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c232 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1806 3125 kl5Tree480_t3_b1_c232 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c233 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2431 3125 kl5Tree480_t3_b1_c233 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c234 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3056 3125 kl5Tree480_t3_b1_c234 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n229 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 556 625 kl5Tree480_t3_b1_n229 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c230 chk_kl5Tree480_t3_b1_c231 chk_kl5Tree480_t3_b1_c232 chk_kl5Tree480_t3_b1_c233 chk_kl5Tree480_t3_b1_c234
private theorem chk_kl5Tree480_t3_b1_n204 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 56 125 kl5Tree480_t3_b1_n204 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_n205 chk_kl5Tree480_t3_b1_n211 chk_kl5Tree480_t3_b1_n217 chk_kl5Tree480_t3_b1_n223 chk_kl5Tree480_t3_b1_n229
private theorem chk_kl5Tree480_t3_b1_c237 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 81 3125 kl5Tree480_t3_b1_c237 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c238 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 706 3125 kl5Tree480_t3_b1_c238 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c239 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1331 3125 kl5Tree480_t3_b1_c239 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c240 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1956 3125 kl5Tree480_t3_b1_c240 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c241 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2581 3125 kl5Tree480_t3_b1_c241 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n236 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 81 625 kl5Tree480_t3_b1_n236 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c237 chk_kl5Tree480_t3_b1_c238 chk_kl5Tree480_t3_b1_c239 chk_kl5Tree480_t3_b1_c240 chk_kl5Tree480_t3_b1_c241
private theorem chk_kl5Tree480_t3_b1_c243 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 206 3125 kl5Tree480_t3_b1_c243 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c244 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 831 3125 kl5Tree480_t3_b1_c244 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c245 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1456 3125 kl5Tree480_t3_b1_c245 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c246 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2081 3125 kl5Tree480_t3_b1_c246 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c247 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2706 3125 kl5Tree480_t3_b1_c247 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n242 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 206 625 kl5Tree480_t3_b1_n242 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c243 chk_kl5Tree480_t3_b1_c244 chk_kl5Tree480_t3_b1_c245 chk_kl5Tree480_t3_b1_c246 chk_kl5Tree480_t3_b1_c247
private theorem chk_kl5Tree480_t3_b1_c249 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 331 3125 kl5Tree480_t3_b1_c249 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c250 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 956 3125 kl5Tree480_t3_b1_c250 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c251 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1581 3125 kl5Tree480_t3_b1_c251 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c252 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2206 3125 kl5Tree480_t3_b1_c252 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c253 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2831 3125 kl5Tree480_t3_b1_c253 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n248 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 331 625 kl5Tree480_t3_b1_n248 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c249 chk_kl5Tree480_t3_b1_c250 chk_kl5Tree480_t3_b1_c251 chk_kl5Tree480_t3_b1_c252 chk_kl5Tree480_t3_b1_c253
private theorem chk_kl5Tree480_t3_b1_c255 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 456 3125 kl5Tree480_t3_b1_c255 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c256 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1081 3125 kl5Tree480_t3_b1_c256 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c257 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1706 3125 kl5Tree480_t3_b1_c257 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c258 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2331 3125 kl5Tree480_t3_b1_c258 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c259 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2956 3125 kl5Tree480_t3_b1_c259 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n254 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 456 625 kl5Tree480_t3_b1_n254 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c255 chk_kl5Tree480_t3_b1_c256 chk_kl5Tree480_t3_b1_c257 chk_kl5Tree480_t3_b1_c258 chk_kl5Tree480_t3_b1_c259
private theorem chk_kl5Tree480_t3_b1_c261 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 581 3125 kl5Tree480_t3_b1_c261 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c262 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1206 3125 kl5Tree480_t3_b1_c262 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c263 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1831 3125 kl5Tree480_t3_b1_c263 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c264 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2456 3125 kl5Tree480_t3_b1_c264 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c265 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3081 3125 kl5Tree480_t3_b1_c265 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n260 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 581 625 kl5Tree480_t3_b1_n260 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c261 chk_kl5Tree480_t3_b1_c262 chk_kl5Tree480_t3_b1_c263 chk_kl5Tree480_t3_b1_c264 chk_kl5Tree480_t3_b1_c265
private theorem chk_kl5Tree480_t3_b1_n235 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 81 125 kl5Tree480_t3_b1_n235 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_n236 chk_kl5Tree480_t3_b1_n242 chk_kl5Tree480_t3_b1_n248 chk_kl5Tree480_t3_b1_n254 chk_kl5Tree480_t3_b1_n260
private theorem chk_kl5Tree480_t3_b1_c268 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 106 3125 kl5Tree480_t3_b1_c268 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c269 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 731 3125 kl5Tree480_t3_b1_c269 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c270 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1356 3125 kl5Tree480_t3_b1_c270 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c271 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1981 3125 kl5Tree480_t3_b1_c271 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c272 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2606 3125 kl5Tree480_t3_b1_c272 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n267 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 106 625 kl5Tree480_t3_b1_n267 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c268 chk_kl5Tree480_t3_b1_c269 chk_kl5Tree480_t3_b1_c270 chk_kl5Tree480_t3_b1_c271 chk_kl5Tree480_t3_b1_c272
private theorem chk_kl5Tree480_t3_b1_c274 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 231 3125 kl5Tree480_t3_b1_c274 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c275 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 856 3125 kl5Tree480_t3_b1_c275 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c276 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1481 3125 kl5Tree480_t3_b1_c276 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c277 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2106 3125 kl5Tree480_t3_b1_c277 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c278 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2731 3125 kl5Tree480_t3_b1_c278 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n273 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 231 625 kl5Tree480_t3_b1_n273 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c274 chk_kl5Tree480_t3_b1_c275 chk_kl5Tree480_t3_b1_c276 chk_kl5Tree480_t3_b1_c277 chk_kl5Tree480_t3_b1_c278
private theorem chk_kl5Tree480_t3_b1_c280 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 356 3125 kl5Tree480_t3_b1_c280 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c281 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 981 3125 kl5Tree480_t3_b1_c281 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c282 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1606 3125 kl5Tree480_t3_b1_c282 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c283 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2231 3125 kl5Tree480_t3_b1_c283 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c284 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2856 3125 kl5Tree480_t3_b1_c284 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n279 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 356 625 kl5Tree480_t3_b1_n279 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c280 chk_kl5Tree480_t3_b1_c281 chk_kl5Tree480_t3_b1_c282 chk_kl5Tree480_t3_b1_c283 chk_kl5Tree480_t3_b1_c284
private theorem chk_kl5Tree480_t3_b1_c286 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 481 3125 kl5Tree480_t3_b1_c286 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c287 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1106 3125 kl5Tree480_t3_b1_c287 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c288 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1731 3125 kl5Tree480_t3_b1_c288 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c289 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2356 3125 kl5Tree480_t3_b1_c289 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c290 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2981 3125 kl5Tree480_t3_b1_c290 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n285 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 481 625 kl5Tree480_t3_b1_n285 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c286 chk_kl5Tree480_t3_b1_c287 chk_kl5Tree480_t3_b1_c288 chk_kl5Tree480_t3_b1_c289 chk_kl5Tree480_t3_b1_c290
private theorem chk_kl5Tree480_t3_b1_c292 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 606 3125 kl5Tree480_t3_b1_c292 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c293 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1231 3125 kl5Tree480_t3_b1_c293 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c294 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1856 3125 kl5Tree480_t3_b1_c294 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c295 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2481 3125 kl5Tree480_t3_b1_c295 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c296 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3106 3125 kl5Tree480_t3_b1_c296 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n291 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 606 625 kl5Tree480_t3_b1_n291 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c292 chk_kl5Tree480_t3_b1_c293 chk_kl5Tree480_t3_b1_c294 chk_kl5Tree480_t3_b1_c295 chk_kl5Tree480_t3_b1_c296
private theorem chk_kl5Tree480_t3_b1_n266 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 106 125 kl5Tree480_t3_b1_n266 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_n267 chk_kl5Tree480_t3_b1_n273 chk_kl5Tree480_t3_b1_n279 chk_kl5Tree480_t3_b1_n285 chk_kl5Tree480_t3_b1_n291
private theorem chk_kl5Tree480_t3_b1_n156 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 2 6 25 kl5Tree480_t3_b1_n156 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_n157 chk_kl5Tree480_t3_b1_n183 chk_kl5Tree480_t3_b1_n204 chk_kl5Tree480_t3_b1_n235 chk_kl5Tree480_t3_b1_n266
private theorem chk_kl5Tree480_t3_b1_c300 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 11 3125 kl5Tree480_t3_b1_c300 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c301 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 636 3125 kl5Tree480_t3_b1_c301 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c302 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1261 3125 kl5Tree480_t3_b1_c302 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c303 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1886 3125 kl5Tree480_t3_b1_c303 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c304 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2511 3125 kl5Tree480_t3_b1_c304 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n299 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 11 625 kl5Tree480_t3_b1_n299 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c300 chk_kl5Tree480_t3_b1_c301 chk_kl5Tree480_t3_b1_c302 chk_kl5Tree480_t3_b1_c303 chk_kl5Tree480_t3_b1_c304
private theorem chk_kl5Tree480_t3_b1_c306 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 136 3125 kl5Tree480_t3_b1_c306 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c307 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 761 3125 kl5Tree480_t3_b1_c307 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c308 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1386 3125 kl5Tree480_t3_b1_c308 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c309 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2011 3125 kl5Tree480_t3_b1_c309 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c310 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2636 3125 kl5Tree480_t3_b1_c310 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n305 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 136 625 kl5Tree480_t3_b1_n305 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c306 chk_kl5Tree480_t3_b1_c307 chk_kl5Tree480_t3_b1_c308 chk_kl5Tree480_t3_b1_c309 chk_kl5Tree480_t3_b1_c310
private theorem chk_kl5Tree480_t3_b1_c312 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 261 3125 kl5Tree480_t3_b1_c312 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c313 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 886 3125 kl5Tree480_t3_b1_c313 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c314 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1511 3125 kl5Tree480_t3_b1_c314 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c315 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2136 3125 kl5Tree480_t3_b1_c315 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c316 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2761 3125 kl5Tree480_t3_b1_c316 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n311 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 261 625 kl5Tree480_t3_b1_n311 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c312 chk_kl5Tree480_t3_b1_c313 chk_kl5Tree480_t3_b1_c314 chk_kl5Tree480_t3_b1_c315 chk_kl5Tree480_t3_b1_c316
private theorem chk_kl5Tree480_t3_b1_c318 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 386 3125 kl5Tree480_t3_b1_c318 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c319 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1011 3125 kl5Tree480_t3_b1_c319 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c320 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1636 3125 kl5Tree480_t3_b1_c320 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c321 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2261 3125 kl5Tree480_t3_b1_c321 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c322 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2886 3125 kl5Tree480_t3_b1_c322 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n317 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 386 625 kl5Tree480_t3_b1_n317 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c318 chk_kl5Tree480_t3_b1_c319 chk_kl5Tree480_t3_b1_c320 chk_kl5Tree480_t3_b1_c321 chk_kl5Tree480_t3_b1_c322
private theorem chk_kl5Tree480_t3_b1_c324 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 511 3125 kl5Tree480_t3_b1_c324 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c325 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1136 3125 kl5Tree480_t3_b1_c325 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c326 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1761 3125 kl5Tree480_t3_b1_c326 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c327 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2386 3125 kl5Tree480_t3_b1_c327 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c328 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3011 3125 kl5Tree480_t3_b1_c328 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n323 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 511 625 kl5Tree480_t3_b1_n323 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c324 chk_kl5Tree480_t3_b1_c325 chk_kl5Tree480_t3_b1_c326 chk_kl5Tree480_t3_b1_c327 chk_kl5Tree480_t3_b1_c328
private theorem chk_kl5Tree480_t3_b1_n298 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 11 125 kl5Tree480_t3_b1_n298 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_n299 chk_kl5Tree480_t3_b1_n305 chk_kl5Tree480_t3_b1_n311 chk_kl5Tree480_t3_b1_n317 chk_kl5Tree480_t3_b1_n323
private theorem chk_kl5Tree480_t3_b1_c331 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 36 3125 kl5Tree480_t3_b1_c331 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c332 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 661 3125 kl5Tree480_t3_b1_c332 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c333 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1286 3125 kl5Tree480_t3_b1_c333 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c334 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1911 3125 kl5Tree480_t3_b1_c334 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c335 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2536 3125 kl5Tree480_t3_b1_c335 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n330 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 36 625 kl5Tree480_t3_b1_n330 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c331 chk_kl5Tree480_t3_b1_c332 chk_kl5Tree480_t3_b1_c333 chk_kl5Tree480_t3_b1_c334 chk_kl5Tree480_t3_b1_c335
private theorem chk_kl5Tree480_t3_b1_c337 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 161 3125 kl5Tree480_t3_b1_c337 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c338 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 786 3125 kl5Tree480_t3_b1_c338 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c339 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1411 3125 kl5Tree480_t3_b1_c339 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c340 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2036 3125 kl5Tree480_t3_b1_c340 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c341 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2661 3125 kl5Tree480_t3_b1_c341 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n336 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 161 625 kl5Tree480_t3_b1_n336 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c337 chk_kl5Tree480_t3_b1_c338 chk_kl5Tree480_t3_b1_c339 chk_kl5Tree480_t3_b1_c340 chk_kl5Tree480_t3_b1_c341
private theorem chk_kl5Tree480_t3_b1_c343 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 286 3125 kl5Tree480_t3_b1_c343 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c344 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 911 3125 kl5Tree480_t3_b1_c344 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c345 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1536 3125 kl5Tree480_t3_b1_c345 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c346 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2161 3125 kl5Tree480_t3_b1_c346 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c347 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2786 3125 kl5Tree480_t3_b1_c347 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n342 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 286 625 kl5Tree480_t3_b1_n342 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c343 chk_kl5Tree480_t3_b1_c344 chk_kl5Tree480_t3_b1_c345 chk_kl5Tree480_t3_b1_c346 chk_kl5Tree480_t3_b1_c347
private theorem chk_kl5Tree480_t3_b1_c349 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 411 3125 kl5Tree480_t3_b1_c349 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c350 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1036 3125 kl5Tree480_t3_b1_c350 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c351 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1661 3125 kl5Tree480_t3_b1_c351 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c352 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2286 3125 kl5Tree480_t3_b1_c352 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c353 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2911 3125 kl5Tree480_t3_b1_c353 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n348 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 411 625 kl5Tree480_t3_b1_n348 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c349 chk_kl5Tree480_t3_b1_c350 chk_kl5Tree480_t3_b1_c351 chk_kl5Tree480_t3_b1_c352 chk_kl5Tree480_t3_b1_c353
private theorem chk_kl5Tree480_t3_b1_c355 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 536 3125 kl5Tree480_t3_b1_c355 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c356 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1161 3125 kl5Tree480_t3_b1_c356 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c357 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1786 3125 kl5Tree480_t3_b1_c357 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c358 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2411 3125 kl5Tree480_t3_b1_c358 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c359 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3036 3125 kl5Tree480_t3_b1_c359 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n354 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 536 625 kl5Tree480_t3_b1_n354 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c355 chk_kl5Tree480_t3_b1_c356 chk_kl5Tree480_t3_b1_c357 chk_kl5Tree480_t3_b1_c358 chk_kl5Tree480_t3_b1_c359
private theorem chk_kl5Tree480_t3_b1_n329 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 36 125 kl5Tree480_t3_b1_n329 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_n330 chk_kl5Tree480_t3_b1_n336 chk_kl5Tree480_t3_b1_n342 chk_kl5Tree480_t3_b1_n348 chk_kl5Tree480_t3_b1_n354
private theorem chk_kl5Tree480_t3_b1_c362 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 61 3125 kl5Tree480_t3_b1_c362 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c363 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 686 3125 kl5Tree480_t3_b1_c363 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c364 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1311 3125 kl5Tree480_t3_b1_c364 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c365 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1936 3125 kl5Tree480_t3_b1_c365 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c366 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2561 3125 kl5Tree480_t3_b1_c366 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n361 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 61 625 kl5Tree480_t3_b1_n361 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c362 chk_kl5Tree480_t3_b1_c363 chk_kl5Tree480_t3_b1_c364 chk_kl5Tree480_t3_b1_c365 chk_kl5Tree480_t3_b1_c366
private theorem chk_kl5Tree480_t3_b1_c368 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 186 3125 kl5Tree480_t3_b1_c368 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c369 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 811 3125 kl5Tree480_t3_b1_c369 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c370 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1436 3125 kl5Tree480_t3_b1_c370 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c371 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2061 3125 kl5Tree480_t3_b1_c371 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c372 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2686 3125 kl5Tree480_t3_b1_c372 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n367 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 186 625 kl5Tree480_t3_b1_n367 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c368 chk_kl5Tree480_t3_b1_c369 chk_kl5Tree480_t3_b1_c370 chk_kl5Tree480_t3_b1_c371 chk_kl5Tree480_t3_b1_c372
private theorem chk_kl5Tree480_t3_b1_c374 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 311 3125 kl5Tree480_t3_b1_c374 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c375 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 936 3125 kl5Tree480_t3_b1_c375 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c376 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1561 3125 kl5Tree480_t3_b1_c376 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c377 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2186 3125 kl5Tree480_t3_b1_c377 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c378 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2811 3125 kl5Tree480_t3_b1_c378 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n373 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 311 625 kl5Tree480_t3_b1_n373 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c374 chk_kl5Tree480_t3_b1_c375 chk_kl5Tree480_t3_b1_c376 chk_kl5Tree480_t3_b1_c377 chk_kl5Tree480_t3_b1_c378
private theorem chk_kl5Tree480_t3_b1_c380 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 436 3125 kl5Tree480_t3_b1_c380 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c381 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1061 3125 kl5Tree480_t3_b1_c381 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c382 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1686 3125 kl5Tree480_t3_b1_c382 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c383 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2311 3125 kl5Tree480_t3_b1_c383 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c384 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2936 3125 kl5Tree480_t3_b1_c384 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n379 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 436 625 kl5Tree480_t3_b1_n379 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c380 chk_kl5Tree480_t3_b1_c381 chk_kl5Tree480_t3_b1_c382 chk_kl5Tree480_t3_b1_c383 chk_kl5Tree480_t3_b1_c384
private theorem chk_kl5Tree480_t3_b1_c386 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 561 3125 kl5Tree480_t3_b1_c386 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c387 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1186 3125 kl5Tree480_t3_b1_c387 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c388 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1811 3125 kl5Tree480_t3_b1_c388 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c389 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2436 3125 kl5Tree480_t3_b1_c389 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c390 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3061 3125 kl5Tree480_t3_b1_c390 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n385 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 561 625 kl5Tree480_t3_b1_n385 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c386 chk_kl5Tree480_t3_b1_c387 chk_kl5Tree480_t3_b1_c388 chk_kl5Tree480_t3_b1_c389 chk_kl5Tree480_t3_b1_c390
private theorem chk_kl5Tree480_t3_b1_n360 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 61 125 kl5Tree480_t3_b1_n360 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_n361 chk_kl5Tree480_t3_b1_n367 chk_kl5Tree480_t3_b1_n373 chk_kl5Tree480_t3_b1_n379 chk_kl5Tree480_t3_b1_n385
private theorem chk_kl5Tree480_t3_b1_c393 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 86 3125 kl5Tree480_t3_b1_c393 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c394 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 711 3125 kl5Tree480_t3_b1_c394 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c395 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1336 3125 kl5Tree480_t3_b1_c395 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c396 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1961 3125 kl5Tree480_t3_b1_c396 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c397 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2586 3125 kl5Tree480_t3_b1_c397 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n392 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 86 625 kl5Tree480_t3_b1_n392 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c393 chk_kl5Tree480_t3_b1_c394 chk_kl5Tree480_t3_b1_c395 chk_kl5Tree480_t3_b1_c396 chk_kl5Tree480_t3_b1_c397
private theorem chk_kl5Tree480_t3_b1_c399 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 211 3125 kl5Tree480_t3_b1_c399 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c400 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 836 3125 kl5Tree480_t3_b1_c400 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c401 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1461 3125 kl5Tree480_t3_b1_c401 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c402 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2086 3125 kl5Tree480_t3_b1_c402 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c403 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2711 3125 kl5Tree480_t3_b1_c403 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n398 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 211 625 kl5Tree480_t3_b1_n398 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c399 chk_kl5Tree480_t3_b1_c400 chk_kl5Tree480_t3_b1_c401 chk_kl5Tree480_t3_b1_c402 chk_kl5Tree480_t3_b1_c403
private theorem chk_kl5Tree480_t3_b1_c405 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 336 3125 kl5Tree480_t3_b1_c405 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c406 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 961 3125 kl5Tree480_t3_b1_c406 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c407 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1586 3125 kl5Tree480_t3_b1_c407 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c408 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2211 3125 kl5Tree480_t3_b1_c408 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c409 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2836 3125 kl5Tree480_t3_b1_c409 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n404 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 336 625 kl5Tree480_t3_b1_n404 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c405 chk_kl5Tree480_t3_b1_c406 chk_kl5Tree480_t3_b1_c407 chk_kl5Tree480_t3_b1_c408 chk_kl5Tree480_t3_b1_c409
private theorem chk_kl5Tree480_t3_b1_c411 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 461 3125 kl5Tree480_t3_b1_c411 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c412 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1086 3125 kl5Tree480_t3_b1_c412 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c413 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1711 3125 kl5Tree480_t3_b1_c413 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c414 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2336 3125 kl5Tree480_t3_b1_c414 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c415 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2961 3125 kl5Tree480_t3_b1_c415 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n410 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 461 625 kl5Tree480_t3_b1_n410 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c411 chk_kl5Tree480_t3_b1_c412 chk_kl5Tree480_t3_b1_c413 chk_kl5Tree480_t3_b1_c414 chk_kl5Tree480_t3_b1_c415
private theorem chk_kl5Tree480_t3_b1_c417 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 586 3125 kl5Tree480_t3_b1_c417 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c418 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1211 3125 kl5Tree480_t3_b1_c418 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c419 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1836 3125 kl5Tree480_t3_b1_c419 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c420 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2461 3125 kl5Tree480_t3_b1_c420 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c421 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3086 3125 kl5Tree480_t3_b1_c421 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n416 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 586 625 kl5Tree480_t3_b1_n416 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c417 chk_kl5Tree480_t3_b1_c418 chk_kl5Tree480_t3_b1_c419 chk_kl5Tree480_t3_b1_c420 chk_kl5Tree480_t3_b1_c421
private theorem chk_kl5Tree480_t3_b1_n391 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 86 125 kl5Tree480_t3_b1_n391 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_n392 chk_kl5Tree480_t3_b1_n398 chk_kl5Tree480_t3_b1_n404 chk_kl5Tree480_t3_b1_n410 chk_kl5Tree480_t3_b1_n416
private theorem chk_kl5Tree480_t3_b1_c424 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 111 3125 kl5Tree480_t3_b1_c424 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c425 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 736 3125 kl5Tree480_t3_b1_c425 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c426 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1361 3125 kl5Tree480_t3_b1_c426 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c427 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1986 3125 kl5Tree480_t3_b1_c427 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c428 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2611 3125 kl5Tree480_t3_b1_c428 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n423 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 111 625 kl5Tree480_t3_b1_n423 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c424 chk_kl5Tree480_t3_b1_c425 chk_kl5Tree480_t3_b1_c426 chk_kl5Tree480_t3_b1_c427 chk_kl5Tree480_t3_b1_c428
private theorem chk_kl5Tree480_t3_b1_c430 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 236 3125 kl5Tree480_t3_b1_c430 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c431 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 861 3125 kl5Tree480_t3_b1_c431 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c432 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1486 3125 kl5Tree480_t3_b1_c432 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c433 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2111 3125 kl5Tree480_t3_b1_c433 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c434 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2736 3125 kl5Tree480_t3_b1_c434 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n429 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 236 625 kl5Tree480_t3_b1_n429 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c430 chk_kl5Tree480_t3_b1_c431 chk_kl5Tree480_t3_b1_c432 chk_kl5Tree480_t3_b1_c433 chk_kl5Tree480_t3_b1_c434
private theorem chk_kl5Tree480_t3_b1_c436 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 361 3125 kl5Tree480_t3_b1_c436 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c437 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 986 3125 kl5Tree480_t3_b1_c437 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c438 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1611 3125 kl5Tree480_t3_b1_c438 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c439 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2236 3125 kl5Tree480_t3_b1_c439 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c440 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2861 3125 kl5Tree480_t3_b1_c440 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n435 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 361 625 kl5Tree480_t3_b1_n435 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c436 chk_kl5Tree480_t3_b1_c437 chk_kl5Tree480_t3_b1_c438 chk_kl5Tree480_t3_b1_c439 chk_kl5Tree480_t3_b1_c440
private theorem chk_kl5Tree480_t3_b1_c442 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 486 3125 kl5Tree480_t3_b1_c442 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c443 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1111 3125 kl5Tree480_t3_b1_c443 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c444 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1736 3125 kl5Tree480_t3_b1_c444 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c445 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2361 3125 kl5Tree480_t3_b1_c445 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c446 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2986 3125 kl5Tree480_t3_b1_c446 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n441 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 486 625 kl5Tree480_t3_b1_n441 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c442 chk_kl5Tree480_t3_b1_c443 chk_kl5Tree480_t3_b1_c444 chk_kl5Tree480_t3_b1_c445 chk_kl5Tree480_t3_b1_c446
private theorem chk_kl5Tree480_t3_b1_c448 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 611 3125 kl5Tree480_t3_b1_c448 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c449 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1236 3125 kl5Tree480_t3_b1_c449 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c450 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1861 3125 kl5Tree480_t3_b1_c450 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c451 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2486 3125 kl5Tree480_t3_b1_c451 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c452 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3111 3125 kl5Tree480_t3_b1_c452 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n447 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 611 625 kl5Tree480_t3_b1_n447 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c448 chk_kl5Tree480_t3_b1_c449 chk_kl5Tree480_t3_b1_c450 chk_kl5Tree480_t3_b1_c451 chk_kl5Tree480_t3_b1_c452
private theorem chk_kl5Tree480_t3_b1_n422 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 111 125 kl5Tree480_t3_b1_n422 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_n423 chk_kl5Tree480_t3_b1_n429 chk_kl5Tree480_t3_b1_n435 chk_kl5Tree480_t3_b1_n441 chk_kl5Tree480_t3_b1_n447
private theorem chk_kl5Tree480_t3_b1_n297 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 2 11 25 kl5Tree480_t3_b1_n297 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_n298 chk_kl5Tree480_t3_b1_n329 chk_kl5Tree480_t3_b1_n360 chk_kl5Tree480_t3_b1_n391 chk_kl5Tree480_t3_b1_n422
private theorem chk_kl5Tree480_t3_b1_c456 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 16 3125 kl5Tree480_t3_b1_c456 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c457 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 641 3125 kl5Tree480_t3_b1_c457 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c458 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1266 3125 kl5Tree480_t3_b1_c458 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c459 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1891 3125 kl5Tree480_t3_b1_c459 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c460 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2516 3125 kl5Tree480_t3_b1_c460 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n455 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 16 625 kl5Tree480_t3_b1_n455 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c456 chk_kl5Tree480_t3_b1_c457 chk_kl5Tree480_t3_b1_c458 chk_kl5Tree480_t3_b1_c459 chk_kl5Tree480_t3_b1_c460
private theorem chk_kl5Tree480_t3_b1_c462 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 141 3125 kl5Tree480_t3_b1_c462 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c463 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 766 3125 kl5Tree480_t3_b1_c463 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c464 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1391 3125 kl5Tree480_t3_b1_c464 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c465 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2016 3125 kl5Tree480_t3_b1_c465 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c466 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2641 3125 kl5Tree480_t3_b1_c466 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n461 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 141 625 kl5Tree480_t3_b1_n461 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c462 chk_kl5Tree480_t3_b1_c463 chk_kl5Tree480_t3_b1_c464 chk_kl5Tree480_t3_b1_c465 chk_kl5Tree480_t3_b1_c466
private theorem chk_kl5Tree480_t3_b1_c468 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 266 3125 kl5Tree480_t3_b1_c468 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c469 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 891 3125 kl5Tree480_t3_b1_c469 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c470 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1516 3125 kl5Tree480_t3_b1_c470 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c471 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2141 3125 kl5Tree480_t3_b1_c471 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c472 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2766 3125 kl5Tree480_t3_b1_c472 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n467 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 266 625 kl5Tree480_t3_b1_n467 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c468 chk_kl5Tree480_t3_b1_c469 chk_kl5Tree480_t3_b1_c470 chk_kl5Tree480_t3_b1_c471 chk_kl5Tree480_t3_b1_c472
private theorem chk_kl5Tree480_t3_b1_c474 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 391 3125 kl5Tree480_t3_b1_c474 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c475 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1016 3125 kl5Tree480_t3_b1_c475 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c476 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1641 3125 kl5Tree480_t3_b1_c476 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c477 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2266 3125 kl5Tree480_t3_b1_c477 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c478 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2891 3125 kl5Tree480_t3_b1_c478 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n473 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 391 625 kl5Tree480_t3_b1_n473 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c474 chk_kl5Tree480_t3_b1_c475 chk_kl5Tree480_t3_b1_c476 chk_kl5Tree480_t3_b1_c477 chk_kl5Tree480_t3_b1_c478
private theorem chk_kl5Tree480_t3_b1_c480 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 516 3125 kl5Tree480_t3_b1_c480 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c481 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1141 3125 kl5Tree480_t3_b1_c481 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c482 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1766 3125 kl5Tree480_t3_b1_c482 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c483 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2391 3125 kl5Tree480_t3_b1_c483 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c484 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3016 3125 kl5Tree480_t3_b1_c484 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n479 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 516 625 kl5Tree480_t3_b1_n479 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c480 chk_kl5Tree480_t3_b1_c481 chk_kl5Tree480_t3_b1_c482 chk_kl5Tree480_t3_b1_c483 chk_kl5Tree480_t3_b1_c484
private theorem chk_kl5Tree480_t3_b1_n454 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 16 125 kl5Tree480_t3_b1_n454 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_n455 chk_kl5Tree480_t3_b1_n461 chk_kl5Tree480_t3_b1_n467 chk_kl5Tree480_t3_b1_n473 chk_kl5Tree480_t3_b1_n479
private theorem chk_kl5Tree480_t3_b1_c487 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 41 3125 kl5Tree480_t3_b1_c487 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c488 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 666 3125 kl5Tree480_t3_b1_c488 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c489 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1291 3125 kl5Tree480_t3_b1_c489 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c490 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1916 3125 kl5Tree480_t3_b1_c490 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c491 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2541 3125 kl5Tree480_t3_b1_c491 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n486 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 41 625 kl5Tree480_t3_b1_n486 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c487 chk_kl5Tree480_t3_b1_c488 chk_kl5Tree480_t3_b1_c489 chk_kl5Tree480_t3_b1_c490 chk_kl5Tree480_t3_b1_c491
private theorem chk_kl5Tree480_t3_b1_c493 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 166 3125 kl5Tree480_t3_b1_c493 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c494 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 791 3125 kl5Tree480_t3_b1_c494 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c495 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1416 3125 kl5Tree480_t3_b1_c495 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c496 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2041 3125 kl5Tree480_t3_b1_c496 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c497 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2666 3125 kl5Tree480_t3_b1_c497 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n492 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 166 625 kl5Tree480_t3_b1_n492 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c493 chk_kl5Tree480_t3_b1_c494 chk_kl5Tree480_t3_b1_c495 chk_kl5Tree480_t3_b1_c496 chk_kl5Tree480_t3_b1_c497
private theorem chk_kl5Tree480_t3_b1_c499 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 291 3125 kl5Tree480_t3_b1_c499 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c500 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 916 3125 kl5Tree480_t3_b1_c500 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c501 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1541 3125 kl5Tree480_t3_b1_c501 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c502 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2166 3125 kl5Tree480_t3_b1_c502 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c503 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2791 3125 kl5Tree480_t3_b1_c503 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n498 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 291 625 kl5Tree480_t3_b1_n498 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c499 chk_kl5Tree480_t3_b1_c500 chk_kl5Tree480_t3_b1_c501 chk_kl5Tree480_t3_b1_c502 chk_kl5Tree480_t3_b1_c503
private theorem chk_kl5Tree480_t3_b1_c505 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 416 3125 kl5Tree480_t3_b1_c505 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c506 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1041 3125 kl5Tree480_t3_b1_c506 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c507 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1666 3125 kl5Tree480_t3_b1_c507 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c508 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2291 3125 kl5Tree480_t3_b1_c508 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c509 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2916 3125 kl5Tree480_t3_b1_c509 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n504 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 416 625 kl5Tree480_t3_b1_n504 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c505 chk_kl5Tree480_t3_b1_c506 chk_kl5Tree480_t3_b1_c507 chk_kl5Tree480_t3_b1_c508 chk_kl5Tree480_t3_b1_c509
private theorem chk_kl5Tree480_t3_b1_c511 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 541 3125 kl5Tree480_t3_b1_c511 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c512 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1166 3125 kl5Tree480_t3_b1_c512 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c513 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1791 3125 kl5Tree480_t3_b1_c513 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c514 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2416 3125 kl5Tree480_t3_b1_c514 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c515 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3041 3125 kl5Tree480_t3_b1_c515 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n510 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 541 625 kl5Tree480_t3_b1_n510 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c511 chk_kl5Tree480_t3_b1_c512 chk_kl5Tree480_t3_b1_c513 chk_kl5Tree480_t3_b1_c514 chk_kl5Tree480_t3_b1_c515
private theorem chk_kl5Tree480_t3_b1_n485 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 41 125 kl5Tree480_t3_b1_n485 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_n486 chk_kl5Tree480_t3_b1_n492 chk_kl5Tree480_t3_b1_n498 chk_kl5Tree480_t3_b1_n504 chk_kl5Tree480_t3_b1_n510
private theorem chk_kl5Tree480_t3_b1_c518 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 66 3125 kl5Tree480_t3_b1_c518 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c519 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 691 3125 kl5Tree480_t3_b1_c519 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c520 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1316 3125 kl5Tree480_t3_b1_c520 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c521 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1941 3125 kl5Tree480_t3_b1_c521 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c522 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2566 3125 kl5Tree480_t3_b1_c522 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n517 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 66 625 kl5Tree480_t3_b1_n517 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c518 chk_kl5Tree480_t3_b1_c519 chk_kl5Tree480_t3_b1_c520 chk_kl5Tree480_t3_b1_c521 chk_kl5Tree480_t3_b1_c522
private theorem chk_kl5Tree480_t3_b1_c524 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 191 3125 kl5Tree480_t3_b1_c524 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c525 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 816 3125 kl5Tree480_t3_b1_c525 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c526 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1441 3125 kl5Tree480_t3_b1_c526 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c527 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2066 3125 kl5Tree480_t3_b1_c527 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c528 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2691 3125 kl5Tree480_t3_b1_c528 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n523 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 191 625 kl5Tree480_t3_b1_n523 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c524 chk_kl5Tree480_t3_b1_c525 chk_kl5Tree480_t3_b1_c526 chk_kl5Tree480_t3_b1_c527 chk_kl5Tree480_t3_b1_c528
private theorem chk_kl5Tree480_t3_b1_c530 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 316 3125 kl5Tree480_t3_b1_c530 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c531 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 941 3125 kl5Tree480_t3_b1_c531 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c532 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1566 3125 kl5Tree480_t3_b1_c532 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c533 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2191 3125 kl5Tree480_t3_b1_c533 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c534 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2816 3125 kl5Tree480_t3_b1_c534 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n529 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 316 625 kl5Tree480_t3_b1_n529 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c530 chk_kl5Tree480_t3_b1_c531 chk_kl5Tree480_t3_b1_c532 chk_kl5Tree480_t3_b1_c533 chk_kl5Tree480_t3_b1_c534
private theorem chk_kl5Tree480_t3_b1_c536 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 441 3125 kl5Tree480_t3_b1_c536 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c537 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1066 3125 kl5Tree480_t3_b1_c537 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c538 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1691 3125 kl5Tree480_t3_b1_c538 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c539 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2316 3125 kl5Tree480_t3_b1_c539 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c540 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2941 3125 kl5Tree480_t3_b1_c540 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n535 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 441 625 kl5Tree480_t3_b1_n535 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c536 chk_kl5Tree480_t3_b1_c537 chk_kl5Tree480_t3_b1_c538 chk_kl5Tree480_t3_b1_c539 chk_kl5Tree480_t3_b1_c540
private theorem chk_kl5Tree480_t3_b1_c542 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 566 3125 kl5Tree480_t3_b1_c542 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c543 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1191 3125 kl5Tree480_t3_b1_c543 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c544 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1816 3125 kl5Tree480_t3_b1_c544 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c545 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2441 3125 kl5Tree480_t3_b1_c545 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c546 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3066 3125 kl5Tree480_t3_b1_c546 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n541 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 566 625 kl5Tree480_t3_b1_n541 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c542 chk_kl5Tree480_t3_b1_c543 chk_kl5Tree480_t3_b1_c544 chk_kl5Tree480_t3_b1_c545 chk_kl5Tree480_t3_b1_c546
private theorem chk_kl5Tree480_t3_b1_n516 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 66 125 kl5Tree480_t3_b1_n516 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_n517 chk_kl5Tree480_t3_b1_n523 chk_kl5Tree480_t3_b1_n529 chk_kl5Tree480_t3_b1_n535 chk_kl5Tree480_t3_b1_n541
private theorem chk_kl5Tree480_t3_b1_c549 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 91 3125 kl5Tree480_t3_b1_c549 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c550 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 716 3125 kl5Tree480_t3_b1_c550 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c551 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1341 3125 kl5Tree480_t3_b1_c551 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c552 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1966 3125 kl5Tree480_t3_b1_c552 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c553 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2591 3125 kl5Tree480_t3_b1_c553 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n548 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 91 625 kl5Tree480_t3_b1_n548 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c549 chk_kl5Tree480_t3_b1_c550 chk_kl5Tree480_t3_b1_c551 chk_kl5Tree480_t3_b1_c552 chk_kl5Tree480_t3_b1_c553
private theorem chk_kl5Tree480_t3_b1_c555 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 216 3125 kl5Tree480_t3_b1_c555 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c556 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 841 3125 kl5Tree480_t3_b1_c556 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c557 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1466 3125 kl5Tree480_t3_b1_c557 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c558 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2091 3125 kl5Tree480_t3_b1_c558 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c559 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2716 3125 kl5Tree480_t3_b1_c559 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n554 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 216 625 kl5Tree480_t3_b1_n554 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c555 chk_kl5Tree480_t3_b1_c556 chk_kl5Tree480_t3_b1_c557 chk_kl5Tree480_t3_b1_c558 chk_kl5Tree480_t3_b1_c559
private theorem chk_kl5Tree480_t3_b1_c561 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 341 3125 kl5Tree480_t3_b1_c561 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c562 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 966 3125 kl5Tree480_t3_b1_c562 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c563 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1591 3125 kl5Tree480_t3_b1_c563 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c564 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2216 3125 kl5Tree480_t3_b1_c564 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c565 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2841 3125 kl5Tree480_t3_b1_c565 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n560 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 341 625 kl5Tree480_t3_b1_n560 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c561 chk_kl5Tree480_t3_b1_c562 chk_kl5Tree480_t3_b1_c563 chk_kl5Tree480_t3_b1_c564 chk_kl5Tree480_t3_b1_c565
private theorem chk_kl5Tree480_t3_b1_c567 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 466 3125 kl5Tree480_t3_b1_c567 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c568 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1091 3125 kl5Tree480_t3_b1_c568 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c569 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1716 3125 kl5Tree480_t3_b1_c569 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c570 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2341 3125 kl5Tree480_t3_b1_c570 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c571 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2966 3125 kl5Tree480_t3_b1_c571 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n566 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 466 625 kl5Tree480_t3_b1_n566 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c567 chk_kl5Tree480_t3_b1_c568 chk_kl5Tree480_t3_b1_c569 chk_kl5Tree480_t3_b1_c570 chk_kl5Tree480_t3_b1_c571
private theorem chk_kl5Tree480_t3_b1_c573 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 591 3125 kl5Tree480_t3_b1_c573 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c574 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1216 3125 kl5Tree480_t3_b1_c574 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c575 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1841 3125 kl5Tree480_t3_b1_c575 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c576 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2466 3125 kl5Tree480_t3_b1_c576 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c577 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3091 3125 kl5Tree480_t3_b1_c577 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n572 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 591 625 kl5Tree480_t3_b1_n572 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c573 chk_kl5Tree480_t3_b1_c574 chk_kl5Tree480_t3_b1_c575 chk_kl5Tree480_t3_b1_c576 chk_kl5Tree480_t3_b1_c577
private theorem chk_kl5Tree480_t3_b1_n547 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 91 125 kl5Tree480_t3_b1_n547 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_n548 chk_kl5Tree480_t3_b1_n554 chk_kl5Tree480_t3_b1_n560 chk_kl5Tree480_t3_b1_n566 chk_kl5Tree480_t3_b1_n572
private theorem chk_kl5Tree480_t3_b1_c580 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 116 3125 kl5Tree480_t3_b1_c580 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c581 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 741 3125 kl5Tree480_t3_b1_c581 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c582 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1366 3125 kl5Tree480_t3_b1_c582 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c583 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1991 3125 kl5Tree480_t3_b1_c583 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c584 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2616 3125 kl5Tree480_t3_b1_c584 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n579 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 116 625 kl5Tree480_t3_b1_n579 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c580 chk_kl5Tree480_t3_b1_c581 chk_kl5Tree480_t3_b1_c582 chk_kl5Tree480_t3_b1_c583 chk_kl5Tree480_t3_b1_c584
private theorem chk_kl5Tree480_t3_b1_c586 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 241 3125 kl5Tree480_t3_b1_c586 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c587 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 866 3125 kl5Tree480_t3_b1_c587 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c588 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1491 3125 kl5Tree480_t3_b1_c588 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c589 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2116 3125 kl5Tree480_t3_b1_c589 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c590 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2741 3125 kl5Tree480_t3_b1_c590 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n585 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 241 625 kl5Tree480_t3_b1_n585 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c586 chk_kl5Tree480_t3_b1_c587 chk_kl5Tree480_t3_b1_c588 chk_kl5Tree480_t3_b1_c589 chk_kl5Tree480_t3_b1_c590
private theorem chk_kl5Tree480_t3_b1_c592 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 366 3125 kl5Tree480_t3_b1_c592 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c593 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 991 3125 kl5Tree480_t3_b1_c593 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c594 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1616 3125 kl5Tree480_t3_b1_c594 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c595 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2241 3125 kl5Tree480_t3_b1_c595 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c596 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2866 3125 kl5Tree480_t3_b1_c596 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n591 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 366 625 kl5Tree480_t3_b1_n591 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c592 chk_kl5Tree480_t3_b1_c593 chk_kl5Tree480_t3_b1_c594 chk_kl5Tree480_t3_b1_c595 chk_kl5Tree480_t3_b1_c596
private theorem chk_kl5Tree480_t3_b1_c598 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 491 3125 kl5Tree480_t3_b1_c598 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c599 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1116 3125 kl5Tree480_t3_b1_c599 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c600 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1741 3125 kl5Tree480_t3_b1_c600 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c601 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2366 3125 kl5Tree480_t3_b1_c601 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c602 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2991 3125 kl5Tree480_t3_b1_c602 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n597 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 491 625 kl5Tree480_t3_b1_n597 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c598 chk_kl5Tree480_t3_b1_c599 chk_kl5Tree480_t3_b1_c600 chk_kl5Tree480_t3_b1_c601 chk_kl5Tree480_t3_b1_c602
private theorem chk_kl5Tree480_t3_b1_c604 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 616 3125 kl5Tree480_t3_b1_c604 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c605 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1241 3125 kl5Tree480_t3_b1_c605 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c606 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1866 3125 kl5Tree480_t3_b1_c606 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c607 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2491 3125 kl5Tree480_t3_b1_c607 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c608 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3116 3125 kl5Tree480_t3_b1_c608 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n603 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 616 625 kl5Tree480_t3_b1_n603 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c604 chk_kl5Tree480_t3_b1_c605 chk_kl5Tree480_t3_b1_c606 chk_kl5Tree480_t3_b1_c607 chk_kl5Tree480_t3_b1_c608
private theorem chk_kl5Tree480_t3_b1_n578 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 116 125 kl5Tree480_t3_b1_n578 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_n579 chk_kl5Tree480_t3_b1_n585 chk_kl5Tree480_t3_b1_n591 chk_kl5Tree480_t3_b1_n597 chk_kl5Tree480_t3_b1_n603
private theorem chk_kl5Tree480_t3_b1_n453 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 2 16 25 kl5Tree480_t3_b1_n453 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_n454 chk_kl5Tree480_t3_b1_n485 chk_kl5Tree480_t3_b1_n516 chk_kl5Tree480_t3_b1_n547 chk_kl5Tree480_t3_b1_n578
private theorem chk_kl5Tree480_t3_b1_c612 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 21 3125 kl5Tree480_t3_b1_c612 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c613 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 646 3125 kl5Tree480_t3_b1_c613 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c614 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1271 3125 kl5Tree480_t3_b1_c614 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c615 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1896 3125 kl5Tree480_t3_b1_c615 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c616 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2521 3125 kl5Tree480_t3_b1_c616 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n611 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 21 625 kl5Tree480_t3_b1_n611 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c612 chk_kl5Tree480_t3_b1_c613 chk_kl5Tree480_t3_b1_c614 chk_kl5Tree480_t3_b1_c615 chk_kl5Tree480_t3_b1_c616
private theorem chk_kl5Tree480_t3_b1_c618 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 146 3125 kl5Tree480_t3_b1_c618 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c619 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 771 3125 kl5Tree480_t3_b1_c619 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c620 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1396 3125 kl5Tree480_t3_b1_c620 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c621 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2021 3125 kl5Tree480_t3_b1_c621 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c622 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2646 3125 kl5Tree480_t3_b1_c622 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n617 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 146 625 kl5Tree480_t3_b1_n617 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c618 chk_kl5Tree480_t3_b1_c619 chk_kl5Tree480_t3_b1_c620 chk_kl5Tree480_t3_b1_c621 chk_kl5Tree480_t3_b1_c622
private theorem chk_kl5Tree480_t3_b1_c624 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 271 3125 kl5Tree480_t3_b1_c624 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c625 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 896 3125 kl5Tree480_t3_b1_c625 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c626 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1521 3125 kl5Tree480_t3_b1_c626 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c627 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2146 3125 kl5Tree480_t3_b1_c627 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c628 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2771 3125 kl5Tree480_t3_b1_c628 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n623 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 271 625 kl5Tree480_t3_b1_n623 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c624 chk_kl5Tree480_t3_b1_c625 chk_kl5Tree480_t3_b1_c626 chk_kl5Tree480_t3_b1_c627 chk_kl5Tree480_t3_b1_c628
private theorem chk_kl5Tree480_t3_b1_c630 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 396 3125 kl5Tree480_t3_b1_c630 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c631 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1021 3125 kl5Tree480_t3_b1_c631 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c632 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1646 3125 kl5Tree480_t3_b1_c632 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c633 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2271 3125 kl5Tree480_t3_b1_c633 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c634 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2896 3125 kl5Tree480_t3_b1_c634 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n629 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 396 625 kl5Tree480_t3_b1_n629 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c630 chk_kl5Tree480_t3_b1_c631 chk_kl5Tree480_t3_b1_c632 chk_kl5Tree480_t3_b1_c633 chk_kl5Tree480_t3_b1_c634
private theorem chk_kl5Tree480_t3_b1_c636 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 521 3125 kl5Tree480_t3_b1_c636 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c637 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1146 3125 kl5Tree480_t3_b1_c637 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c638 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1771 3125 kl5Tree480_t3_b1_c638 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c639 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2396 3125 kl5Tree480_t3_b1_c639 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c640 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3021 3125 kl5Tree480_t3_b1_c640 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n635 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 521 625 kl5Tree480_t3_b1_n635 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c636 chk_kl5Tree480_t3_b1_c637 chk_kl5Tree480_t3_b1_c638 chk_kl5Tree480_t3_b1_c639 chk_kl5Tree480_t3_b1_c640
private theorem chk_kl5Tree480_t3_b1_n610 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 21 125 kl5Tree480_t3_b1_n610 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_n611 chk_kl5Tree480_t3_b1_n617 chk_kl5Tree480_t3_b1_n623 chk_kl5Tree480_t3_b1_n629 chk_kl5Tree480_t3_b1_n635
private theorem chk_kl5Tree480_t3_b1_c643 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 46 3125 kl5Tree480_t3_b1_c643 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c644 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 671 3125 kl5Tree480_t3_b1_c644 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c645 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1296 3125 kl5Tree480_t3_b1_c645 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c646 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1921 3125 kl5Tree480_t3_b1_c646 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c647 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2546 3125 kl5Tree480_t3_b1_c647 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n642 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 46 625 kl5Tree480_t3_b1_n642 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c643 chk_kl5Tree480_t3_b1_c644 chk_kl5Tree480_t3_b1_c645 chk_kl5Tree480_t3_b1_c646 chk_kl5Tree480_t3_b1_c647
private theorem chk_kl5Tree480_t3_b1_c649 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 171 3125 kl5Tree480_t3_b1_c649 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c650 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 796 3125 kl5Tree480_t3_b1_c650 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c651 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1421 3125 kl5Tree480_t3_b1_c651 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c652 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2046 3125 kl5Tree480_t3_b1_c652 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c653 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2671 3125 kl5Tree480_t3_b1_c653 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n648 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 171 625 kl5Tree480_t3_b1_n648 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c649 chk_kl5Tree480_t3_b1_c650 chk_kl5Tree480_t3_b1_c651 chk_kl5Tree480_t3_b1_c652 chk_kl5Tree480_t3_b1_c653
private theorem chk_kl5Tree480_t3_b1_c655 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 296 3125 kl5Tree480_t3_b1_c655 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c656 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 921 3125 kl5Tree480_t3_b1_c656 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c657 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1546 3125 kl5Tree480_t3_b1_c657 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c658 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2171 3125 kl5Tree480_t3_b1_c658 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c659 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2796 3125 kl5Tree480_t3_b1_c659 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n654 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 296 625 kl5Tree480_t3_b1_n654 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c655 chk_kl5Tree480_t3_b1_c656 chk_kl5Tree480_t3_b1_c657 chk_kl5Tree480_t3_b1_c658 chk_kl5Tree480_t3_b1_c659
private theorem chk_kl5Tree480_t3_b1_c661 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 421 3125 kl5Tree480_t3_b1_c661 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c662 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1046 3125 kl5Tree480_t3_b1_c662 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c663 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1671 3125 kl5Tree480_t3_b1_c663 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c664 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2296 3125 kl5Tree480_t3_b1_c664 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c665 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2921 3125 kl5Tree480_t3_b1_c665 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n660 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 421 625 kl5Tree480_t3_b1_n660 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c661 chk_kl5Tree480_t3_b1_c662 chk_kl5Tree480_t3_b1_c663 chk_kl5Tree480_t3_b1_c664 chk_kl5Tree480_t3_b1_c665
private theorem chk_kl5Tree480_t3_b1_c667 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 546 3125 kl5Tree480_t3_b1_c667 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c668 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1171 3125 kl5Tree480_t3_b1_c668 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c669 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1796 3125 kl5Tree480_t3_b1_c669 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c670 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2421 3125 kl5Tree480_t3_b1_c670 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c671 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3046 3125 kl5Tree480_t3_b1_c671 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n666 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 546 625 kl5Tree480_t3_b1_n666 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c667 chk_kl5Tree480_t3_b1_c668 chk_kl5Tree480_t3_b1_c669 chk_kl5Tree480_t3_b1_c670 chk_kl5Tree480_t3_b1_c671
private theorem chk_kl5Tree480_t3_b1_n641 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 46 125 kl5Tree480_t3_b1_n641 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_n642 chk_kl5Tree480_t3_b1_n648 chk_kl5Tree480_t3_b1_n654 chk_kl5Tree480_t3_b1_n660 chk_kl5Tree480_t3_b1_n666
private theorem chk_kl5Tree480_t3_b1_c674 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 71 3125 kl5Tree480_t3_b1_c674 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c675 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 696 3125 kl5Tree480_t3_b1_c675 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c676 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1321 3125 kl5Tree480_t3_b1_c676 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c677 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1946 3125 kl5Tree480_t3_b1_c677 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c678 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2571 3125 kl5Tree480_t3_b1_c678 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n673 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 71 625 kl5Tree480_t3_b1_n673 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c674 chk_kl5Tree480_t3_b1_c675 chk_kl5Tree480_t3_b1_c676 chk_kl5Tree480_t3_b1_c677 chk_kl5Tree480_t3_b1_c678
private theorem chk_kl5Tree480_t3_b1_c680 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 196 3125 kl5Tree480_t3_b1_c680 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c681 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 821 3125 kl5Tree480_t3_b1_c681 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c682 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1446 3125 kl5Tree480_t3_b1_c682 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c683 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2071 3125 kl5Tree480_t3_b1_c683 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c684 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2696 3125 kl5Tree480_t3_b1_c684 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n679 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 196 625 kl5Tree480_t3_b1_n679 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c680 chk_kl5Tree480_t3_b1_c681 chk_kl5Tree480_t3_b1_c682 chk_kl5Tree480_t3_b1_c683 chk_kl5Tree480_t3_b1_c684
private theorem chk_kl5Tree480_t3_b1_c686 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 321 3125 kl5Tree480_t3_b1_c686 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c687 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 946 3125 kl5Tree480_t3_b1_c687 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c688 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1571 3125 kl5Tree480_t3_b1_c688 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c689 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2196 3125 kl5Tree480_t3_b1_c689 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c690 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2821 3125 kl5Tree480_t3_b1_c690 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n685 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 321 625 kl5Tree480_t3_b1_n685 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c686 chk_kl5Tree480_t3_b1_c687 chk_kl5Tree480_t3_b1_c688 chk_kl5Tree480_t3_b1_c689 chk_kl5Tree480_t3_b1_c690
private theorem chk_kl5Tree480_t3_b1_c692 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 446 3125 kl5Tree480_t3_b1_c692 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c693 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1071 3125 kl5Tree480_t3_b1_c693 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c694 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1696 3125 kl5Tree480_t3_b1_c694 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c695 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2321 3125 kl5Tree480_t3_b1_c695 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c696 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2946 3125 kl5Tree480_t3_b1_c696 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n691 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 446 625 kl5Tree480_t3_b1_n691 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c692 chk_kl5Tree480_t3_b1_c693 chk_kl5Tree480_t3_b1_c694 chk_kl5Tree480_t3_b1_c695 chk_kl5Tree480_t3_b1_c696
private theorem chk_kl5Tree480_t3_b1_c698 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 571 3125 kl5Tree480_t3_b1_c698 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c699 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1196 3125 kl5Tree480_t3_b1_c699 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c700 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1821 3125 kl5Tree480_t3_b1_c700 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c701 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2446 3125 kl5Tree480_t3_b1_c701 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c702 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3071 3125 kl5Tree480_t3_b1_c702 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n697 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 571 625 kl5Tree480_t3_b1_n697 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c698 chk_kl5Tree480_t3_b1_c699 chk_kl5Tree480_t3_b1_c700 chk_kl5Tree480_t3_b1_c701 chk_kl5Tree480_t3_b1_c702
private theorem chk_kl5Tree480_t3_b1_n672 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 71 125 kl5Tree480_t3_b1_n672 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_n673 chk_kl5Tree480_t3_b1_n679 chk_kl5Tree480_t3_b1_n685 chk_kl5Tree480_t3_b1_n691 chk_kl5Tree480_t3_b1_n697
private theorem chk_kl5Tree480_t3_b1_c705 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 96 3125 kl5Tree480_t3_b1_c705 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c706 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 721 3125 kl5Tree480_t3_b1_c706 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c707 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1346 3125 kl5Tree480_t3_b1_c707 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c708 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1971 3125 kl5Tree480_t3_b1_c708 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c709 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2596 3125 kl5Tree480_t3_b1_c709 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n704 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 96 625 kl5Tree480_t3_b1_n704 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c705 chk_kl5Tree480_t3_b1_c706 chk_kl5Tree480_t3_b1_c707 chk_kl5Tree480_t3_b1_c708 chk_kl5Tree480_t3_b1_c709
private theorem chk_kl5Tree480_t3_b1_c711 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 221 3125 kl5Tree480_t3_b1_c711 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c712 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 846 3125 kl5Tree480_t3_b1_c712 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c713 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1471 3125 kl5Tree480_t3_b1_c713 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c714 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2096 3125 kl5Tree480_t3_b1_c714 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c715 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2721 3125 kl5Tree480_t3_b1_c715 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n710 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 221 625 kl5Tree480_t3_b1_n710 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c711 chk_kl5Tree480_t3_b1_c712 chk_kl5Tree480_t3_b1_c713 chk_kl5Tree480_t3_b1_c714 chk_kl5Tree480_t3_b1_c715
private theorem chk_kl5Tree480_t3_b1_c717 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 346 3125 kl5Tree480_t3_b1_c717 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c718 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 971 3125 kl5Tree480_t3_b1_c718 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c719 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1596 3125 kl5Tree480_t3_b1_c719 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c720 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2221 3125 kl5Tree480_t3_b1_c720 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c721 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2846 3125 kl5Tree480_t3_b1_c721 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n716 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 346 625 kl5Tree480_t3_b1_n716 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c717 chk_kl5Tree480_t3_b1_c718 chk_kl5Tree480_t3_b1_c719 chk_kl5Tree480_t3_b1_c720 chk_kl5Tree480_t3_b1_c721
private theorem chk_kl5Tree480_t3_b1_c723 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 471 3125 kl5Tree480_t3_b1_c723 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c724 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1096 3125 kl5Tree480_t3_b1_c724 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c725 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1721 3125 kl5Tree480_t3_b1_c725 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c726 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2346 3125 kl5Tree480_t3_b1_c726 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c727 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2971 3125 kl5Tree480_t3_b1_c727 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n722 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 471 625 kl5Tree480_t3_b1_n722 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c723 chk_kl5Tree480_t3_b1_c724 chk_kl5Tree480_t3_b1_c725 chk_kl5Tree480_t3_b1_c726 chk_kl5Tree480_t3_b1_c727
private theorem chk_kl5Tree480_t3_b1_c729 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 596 3125 kl5Tree480_t3_b1_c729 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c730 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1221 3125 kl5Tree480_t3_b1_c730 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c731 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1846 3125 kl5Tree480_t3_b1_c731 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c732 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2471 3125 kl5Tree480_t3_b1_c732 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c733 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3096 3125 kl5Tree480_t3_b1_c733 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n728 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 596 625 kl5Tree480_t3_b1_n728 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c729 chk_kl5Tree480_t3_b1_c730 chk_kl5Tree480_t3_b1_c731 chk_kl5Tree480_t3_b1_c732 chk_kl5Tree480_t3_b1_c733
private theorem chk_kl5Tree480_t3_b1_n703 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 96 125 kl5Tree480_t3_b1_n703 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_n704 chk_kl5Tree480_t3_b1_n710 chk_kl5Tree480_t3_b1_n716 chk_kl5Tree480_t3_b1_n722 chk_kl5Tree480_t3_b1_n728
private theorem chk_kl5Tree480_t3_b1_c736 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 121 3125 kl5Tree480_t3_b1_c736 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c737 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 746 3125 kl5Tree480_t3_b1_c737 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c738 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1371 3125 kl5Tree480_t3_b1_c738 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c739 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1996 3125 kl5Tree480_t3_b1_c739 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c740 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2621 3125 kl5Tree480_t3_b1_c740 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n735 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 121 625 kl5Tree480_t3_b1_n735 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c736 chk_kl5Tree480_t3_b1_c737 chk_kl5Tree480_t3_b1_c738 chk_kl5Tree480_t3_b1_c739 chk_kl5Tree480_t3_b1_c740
private theorem chk_kl5Tree480_t3_b1_c741 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 246 625 kl5Tree480_t3_b1_c741 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c743 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 371 3125 kl5Tree480_t3_b1_c743 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c744 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 996 3125 kl5Tree480_t3_b1_c744 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c745 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1621 3125 kl5Tree480_t3_b1_c745 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c746 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2246 3125 kl5Tree480_t3_b1_c746 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c747 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2871 3125 kl5Tree480_t3_b1_c747 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n742 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 371 625 kl5Tree480_t3_b1_n742 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c743 chk_kl5Tree480_t3_b1_c744 chk_kl5Tree480_t3_b1_c745 chk_kl5Tree480_t3_b1_c746 chk_kl5Tree480_t3_b1_c747
private theorem chk_kl5Tree480_t3_b1_c749 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 496 3125 kl5Tree480_t3_b1_c749 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c750 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1121 3125 kl5Tree480_t3_b1_c750 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c751 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1746 3125 kl5Tree480_t3_b1_c751 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c752 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2371 3125 kl5Tree480_t3_b1_c752 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c753 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2996 3125 kl5Tree480_t3_b1_c753 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n748 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 496 625 kl5Tree480_t3_b1_n748 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c749 chk_kl5Tree480_t3_b1_c750 chk_kl5Tree480_t3_b1_c751 chk_kl5Tree480_t3_b1_c752 chk_kl5Tree480_t3_b1_c753
private theorem chk_kl5Tree480_t3_b1_c755 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 621 3125 kl5Tree480_t3_b1_c755 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c756 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1246 3125 kl5Tree480_t3_b1_c756 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c757 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1871 3125 kl5Tree480_t3_b1_c757 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c758 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2496 3125 kl5Tree480_t3_b1_c758 = true := rfl
private theorem chk_kl5Tree480_t3_b1_c759 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3121 3125 kl5Tree480_t3_b1_c759 = true := rfl
private theorem chk_kl5Tree480_t3_b1_n754 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 621 625 kl5Tree480_t3_b1_n754 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_c755 chk_kl5Tree480_t3_b1_c756 chk_kl5Tree480_t3_b1_c757 chk_kl5Tree480_t3_b1_c758 chk_kl5Tree480_t3_b1_c759
private theorem chk_kl5Tree480_t3_b1_n734 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 121 125 kl5Tree480_t3_b1_n734 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_n735 chk_kl5Tree480_t3_b1_c741 chk_kl5Tree480_t3_b1_n742 chk_kl5Tree480_t3_b1_n748 chk_kl5Tree480_t3_b1_n754
private theorem chk_kl5Tree480_t3_b1_n609 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 2 21 25 kl5Tree480_t3_b1_n609 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_n610 chk_kl5Tree480_t3_b1_n641 chk_kl5Tree480_t3_b1_n672 chk_kl5Tree480_t3_b1_n703 chk_kl5Tree480_t3_b1_n734

/-- Verified check shard for `kl5Tree480_t3_c1` (65,945 leaves). -/
theorem kl5Tree480_t3_c1_check : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 kl5Params480.wl kl5Params480.w16 kl5Params480.w5_8 1 1 5 kl5Tree480_t3_c1 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b1_n0 chk_kl5Tree480_t3_b1_n156 chk_kl5Tree480_t3_b1_n297 chk_kl5Tree480_t3_b1_n453 chk_kl5Tree480_t3_b1_n609

end
