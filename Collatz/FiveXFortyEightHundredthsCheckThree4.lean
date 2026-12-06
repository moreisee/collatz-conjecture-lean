module

public import Collatz.FiveXFortyEightHundredthsTreeZero
public import Collatz.FiveXFortyEightHundredthsTreeOne
public import Collatz.FiveXFortyEightHundredthsTreeThree
public import Collatz.FiveXFortyEightHundredthsTreeFour

/-! # `5x + 1` `0.480` Check Shard `t3_c4` (60,245 leaves) -/

@[expose] public section

private theorem chk_kl5Tree480_t3_b4_c3 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 4 3125 kl5Tree480_t3_b4_c3 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c4 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 629 3125 kl5Tree480_t3_b4_c4 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c5 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1254 3125 kl5Tree480_t3_b4_c5 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c6 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1879 3125 kl5Tree480_t3_b4_c6 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c7 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2504 3125 kl5Tree480_t3_b4_c7 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n2 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 4 625 kl5Tree480_t3_b4_n2 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c3 chk_kl5Tree480_t3_b4_c4 chk_kl5Tree480_t3_b4_c5 chk_kl5Tree480_t3_b4_c6 chk_kl5Tree480_t3_b4_c7
private theorem chk_kl5Tree480_t3_b4_c9 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 129 3125 kl5Tree480_t3_b4_c9 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c10 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 754 3125 kl5Tree480_t3_b4_c10 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c11 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1379 3125 kl5Tree480_t3_b4_c11 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c12 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2004 3125 kl5Tree480_t3_b4_c12 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c13 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2629 3125 kl5Tree480_t3_b4_c13 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n8 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 129 625 kl5Tree480_t3_b4_n8 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c9 chk_kl5Tree480_t3_b4_c10 chk_kl5Tree480_t3_b4_c11 chk_kl5Tree480_t3_b4_c12 chk_kl5Tree480_t3_b4_c13
private theorem chk_kl5Tree480_t3_b4_c15 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 254 3125 kl5Tree480_t3_b4_c15 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c16 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 879 3125 kl5Tree480_t3_b4_c16 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c17 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1504 3125 kl5Tree480_t3_b4_c17 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c18 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2129 3125 kl5Tree480_t3_b4_c18 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c19 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2754 3125 kl5Tree480_t3_b4_c19 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n14 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 254 625 kl5Tree480_t3_b4_n14 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c15 chk_kl5Tree480_t3_b4_c16 chk_kl5Tree480_t3_b4_c17 chk_kl5Tree480_t3_b4_c18 chk_kl5Tree480_t3_b4_c19
private theorem chk_kl5Tree480_t3_b4_c21 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 379 3125 kl5Tree480_t3_b4_c21 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c22 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1004 3125 kl5Tree480_t3_b4_c22 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c23 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1629 3125 kl5Tree480_t3_b4_c23 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c24 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2254 3125 kl5Tree480_t3_b4_c24 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c25 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2879 3125 kl5Tree480_t3_b4_c25 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n20 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 379 625 kl5Tree480_t3_b4_n20 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c21 chk_kl5Tree480_t3_b4_c22 chk_kl5Tree480_t3_b4_c23 chk_kl5Tree480_t3_b4_c24 chk_kl5Tree480_t3_b4_c25
private theorem chk_kl5Tree480_t3_b4_c27 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 504 3125 kl5Tree480_t3_b4_c27 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c28 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1129 3125 kl5Tree480_t3_b4_c28 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c29 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1754 3125 kl5Tree480_t3_b4_c29 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c30 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2379 3125 kl5Tree480_t3_b4_c30 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c31 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3004 3125 kl5Tree480_t3_b4_c31 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n26 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 504 625 kl5Tree480_t3_b4_n26 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c27 chk_kl5Tree480_t3_b4_c28 chk_kl5Tree480_t3_b4_c29 chk_kl5Tree480_t3_b4_c30 chk_kl5Tree480_t3_b4_c31
private theorem chk_kl5Tree480_t3_b4_n1 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 4 125 kl5Tree480_t3_b4_n1 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_n2 chk_kl5Tree480_t3_b4_n8 chk_kl5Tree480_t3_b4_n14 chk_kl5Tree480_t3_b4_n20 chk_kl5Tree480_t3_b4_n26
private theorem chk_kl5Tree480_t3_b4_c34 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 29 3125 kl5Tree480_t3_b4_c34 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c35 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 654 3125 kl5Tree480_t3_b4_c35 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c36 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1279 3125 kl5Tree480_t3_b4_c36 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c37 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1904 3125 kl5Tree480_t3_b4_c37 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c38 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2529 3125 kl5Tree480_t3_b4_c38 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n33 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 29 625 kl5Tree480_t3_b4_n33 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c34 chk_kl5Tree480_t3_b4_c35 chk_kl5Tree480_t3_b4_c36 chk_kl5Tree480_t3_b4_c37 chk_kl5Tree480_t3_b4_c38
private theorem chk_kl5Tree480_t3_b4_c40 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 154 3125 kl5Tree480_t3_b4_c40 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c41 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 779 3125 kl5Tree480_t3_b4_c41 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c42 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1404 3125 kl5Tree480_t3_b4_c42 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c43 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2029 3125 kl5Tree480_t3_b4_c43 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c44 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2654 3125 kl5Tree480_t3_b4_c44 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n39 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 154 625 kl5Tree480_t3_b4_n39 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c40 chk_kl5Tree480_t3_b4_c41 chk_kl5Tree480_t3_b4_c42 chk_kl5Tree480_t3_b4_c43 chk_kl5Tree480_t3_b4_c44
private theorem chk_kl5Tree480_t3_b4_c45 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 279 625 kl5Tree480_t3_b4_c45 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c46 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 404 625 kl5Tree480_t3_b4_c46 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c48 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 529 3125 kl5Tree480_t3_b4_c48 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c49 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1154 3125 kl5Tree480_t3_b4_c49 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c50 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1779 3125 kl5Tree480_t3_b4_c50 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c51 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2404 3125 kl5Tree480_t3_b4_c51 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c52 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3029 3125 kl5Tree480_t3_b4_c52 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n47 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 529 625 kl5Tree480_t3_b4_n47 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c48 chk_kl5Tree480_t3_b4_c49 chk_kl5Tree480_t3_b4_c50 chk_kl5Tree480_t3_b4_c51 chk_kl5Tree480_t3_b4_c52
private theorem chk_kl5Tree480_t3_b4_n32 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 29 125 kl5Tree480_t3_b4_n32 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_n33 chk_kl5Tree480_t3_b4_n39 chk_kl5Tree480_t3_b4_c45 chk_kl5Tree480_t3_b4_c46 chk_kl5Tree480_t3_b4_n47
private theorem chk_kl5Tree480_t3_b4_c55 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 54 3125 kl5Tree480_t3_b4_c55 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c56 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 679 3125 kl5Tree480_t3_b4_c56 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c57 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1304 3125 kl5Tree480_t3_b4_c57 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c58 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1929 3125 kl5Tree480_t3_b4_c58 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c59 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2554 3125 kl5Tree480_t3_b4_c59 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n54 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 54 625 kl5Tree480_t3_b4_n54 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c55 chk_kl5Tree480_t3_b4_c56 chk_kl5Tree480_t3_b4_c57 chk_kl5Tree480_t3_b4_c58 chk_kl5Tree480_t3_b4_c59
private theorem chk_kl5Tree480_t3_b4_c61 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 179 3125 kl5Tree480_t3_b4_c61 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c62 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 804 3125 kl5Tree480_t3_b4_c62 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c63 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1429 3125 kl5Tree480_t3_b4_c63 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c64 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2054 3125 kl5Tree480_t3_b4_c64 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c65 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2679 3125 kl5Tree480_t3_b4_c65 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n60 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 179 625 kl5Tree480_t3_b4_n60 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c61 chk_kl5Tree480_t3_b4_c62 chk_kl5Tree480_t3_b4_c63 chk_kl5Tree480_t3_b4_c64 chk_kl5Tree480_t3_b4_c65
private theorem chk_kl5Tree480_t3_b4_c67 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 304 3125 kl5Tree480_t3_b4_c67 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c68 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 929 3125 kl5Tree480_t3_b4_c68 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c69 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1554 3125 kl5Tree480_t3_b4_c69 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c70 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2179 3125 kl5Tree480_t3_b4_c70 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c71 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2804 3125 kl5Tree480_t3_b4_c71 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n66 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 304 625 kl5Tree480_t3_b4_n66 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c67 chk_kl5Tree480_t3_b4_c68 chk_kl5Tree480_t3_b4_c69 chk_kl5Tree480_t3_b4_c70 chk_kl5Tree480_t3_b4_c71
private theorem chk_kl5Tree480_t3_b4_c73 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 429 3125 kl5Tree480_t3_b4_c73 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c74 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1054 3125 kl5Tree480_t3_b4_c74 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c75 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1679 3125 kl5Tree480_t3_b4_c75 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c76 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2304 3125 kl5Tree480_t3_b4_c76 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c77 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2929 3125 kl5Tree480_t3_b4_c77 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n72 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 429 625 kl5Tree480_t3_b4_n72 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c73 chk_kl5Tree480_t3_b4_c74 chk_kl5Tree480_t3_b4_c75 chk_kl5Tree480_t3_b4_c76 chk_kl5Tree480_t3_b4_c77
private theorem chk_kl5Tree480_t3_b4_c79 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 554 3125 kl5Tree480_t3_b4_c79 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c80 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1179 3125 kl5Tree480_t3_b4_c80 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c81 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1804 3125 kl5Tree480_t3_b4_c81 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c82 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2429 3125 kl5Tree480_t3_b4_c82 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c83 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3054 3125 kl5Tree480_t3_b4_c83 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n78 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 554 625 kl5Tree480_t3_b4_n78 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c79 chk_kl5Tree480_t3_b4_c80 chk_kl5Tree480_t3_b4_c81 chk_kl5Tree480_t3_b4_c82 chk_kl5Tree480_t3_b4_c83
private theorem chk_kl5Tree480_t3_b4_n53 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 54 125 kl5Tree480_t3_b4_n53 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_n54 chk_kl5Tree480_t3_b4_n60 chk_kl5Tree480_t3_b4_n66 chk_kl5Tree480_t3_b4_n72 chk_kl5Tree480_t3_b4_n78
private theorem chk_kl5Tree480_t3_b4_c86 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 79 3125 kl5Tree480_t3_b4_c86 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c87 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 704 3125 kl5Tree480_t3_b4_c87 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c88 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1329 3125 kl5Tree480_t3_b4_c88 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c89 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1954 3125 kl5Tree480_t3_b4_c89 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c90 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2579 3125 kl5Tree480_t3_b4_c90 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n85 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 79 625 kl5Tree480_t3_b4_n85 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c86 chk_kl5Tree480_t3_b4_c87 chk_kl5Tree480_t3_b4_c88 chk_kl5Tree480_t3_b4_c89 chk_kl5Tree480_t3_b4_c90
private theorem chk_kl5Tree480_t3_b4_c92 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 204 3125 kl5Tree480_t3_b4_c92 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c93 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 829 3125 kl5Tree480_t3_b4_c93 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c94 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1454 3125 kl5Tree480_t3_b4_c94 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c95 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2079 3125 kl5Tree480_t3_b4_c95 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c96 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2704 3125 kl5Tree480_t3_b4_c96 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n91 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 204 625 kl5Tree480_t3_b4_n91 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c92 chk_kl5Tree480_t3_b4_c93 chk_kl5Tree480_t3_b4_c94 chk_kl5Tree480_t3_b4_c95 chk_kl5Tree480_t3_b4_c96
private theorem chk_kl5Tree480_t3_b4_c98 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 329 3125 kl5Tree480_t3_b4_c98 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c99 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 954 3125 kl5Tree480_t3_b4_c99 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c100 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1579 3125 kl5Tree480_t3_b4_c100 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c101 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2204 3125 kl5Tree480_t3_b4_c101 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c102 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2829 3125 kl5Tree480_t3_b4_c102 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n97 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 329 625 kl5Tree480_t3_b4_n97 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c98 chk_kl5Tree480_t3_b4_c99 chk_kl5Tree480_t3_b4_c100 chk_kl5Tree480_t3_b4_c101 chk_kl5Tree480_t3_b4_c102
private theorem chk_kl5Tree480_t3_b4_c104 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 454 3125 kl5Tree480_t3_b4_c104 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c105 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1079 3125 kl5Tree480_t3_b4_c105 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c106 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1704 3125 kl5Tree480_t3_b4_c106 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c107 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2329 3125 kl5Tree480_t3_b4_c107 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c108 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2954 3125 kl5Tree480_t3_b4_c108 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n103 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 454 625 kl5Tree480_t3_b4_n103 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c104 chk_kl5Tree480_t3_b4_c105 chk_kl5Tree480_t3_b4_c106 chk_kl5Tree480_t3_b4_c107 chk_kl5Tree480_t3_b4_c108
private theorem chk_kl5Tree480_t3_b4_c110 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 579 3125 kl5Tree480_t3_b4_c110 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c111 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1204 3125 kl5Tree480_t3_b4_c111 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c112 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1829 3125 kl5Tree480_t3_b4_c112 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c113 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2454 3125 kl5Tree480_t3_b4_c113 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c114 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3079 3125 kl5Tree480_t3_b4_c114 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n109 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 579 625 kl5Tree480_t3_b4_n109 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c110 chk_kl5Tree480_t3_b4_c111 chk_kl5Tree480_t3_b4_c112 chk_kl5Tree480_t3_b4_c113 chk_kl5Tree480_t3_b4_c114
private theorem chk_kl5Tree480_t3_b4_n84 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 79 125 kl5Tree480_t3_b4_n84 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_n85 chk_kl5Tree480_t3_b4_n91 chk_kl5Tree480_t3_b4_n97 chk_kl5Tree480_t3_b4_n103 chk_kl5Tree480_t3_b4_n109
private theorem chk_kl5Tree480_t3_b4_c116 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 104 625 kl5Tree480_t3_b4_c116 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c118 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 229 3125 kl5Tree480_t3_b4_c118 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c119 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 854 3125 kl5Tree480_t3_b4_c119 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c120 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1479 3125 kl5Tree480_t3_b4_c120 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c121 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2104 3125 kl5Tree480_t3_b4_c121 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c122 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2729 3125 kl5Tree480_t3_b4_c122 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n117 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 229 625 kl5Tree480_t3_b4_n117 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c118 chk_kl5Tree480_t3_b4_c119 chk_kl5Tree480_t3_b4_c120 chk_kl5Tree480_t3_b4_c121 chk_kl5Tree480_t3_b4_c122
private theorem chk_kl5Tree480_t3_b4_c124 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 354 3125 kl5Tree480_t3_b4_c124 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c125 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 979 3125 kl5Tree480_t3_b4_c125 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c126 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1604 3125 kl5Tree480_t3_b4_c126 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c127 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2229 3125 kl5Tree480_t3_b4_c127 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c128 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2854 3125 kl5Tree480_t3_b4_c128 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n123 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 354 625 kl5Tree480_t3_b4_n123 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c124 chk_kl5Tree480_t3_b4_c125 chk_kl5Tree480_t3_b4_c126 chk_kl5Tree480_t3_b4_c127 chk_kl5Tree480_t3_b4_c128
private theorem chk_kl5Tree480_t3_b4_c130 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 479 3125 kl5Tree480_t3_b4_c130 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c131 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1104 3125 kl5Tree480_t3_b4_c131 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c132 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1729 3125 kl5Tree480_t3_b4_c132 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c133 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2354 3125 kl5Tree480_t3_b4_c133 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c134 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2979 3125 kl5Tree480_t3_b4_c134 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n129 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 479 625 kl5Tree480_t3_b4_n129 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c130 chk_kl5Tree480_t3_b4_c131 chk_kl5Tree480_t3_b4_c132 chk_kl5Tree480_t3_b4_c133 chk_kl5Tree480_t3_b4_c134
private theorem chk_kl5Tree480_t3_b4_c136 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 604 3125 kl5Tree480_t3_b4_c136 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c137 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1229 3125 kl5Tree480_t3_b4_c137 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c138 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1854 3125 kl5Tree480_t3_b4_c138 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c139 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2479 3125 kl5Tree480_t3_b4_c139 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c140 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3104 3125 kl5Tree480_t3_b4_c140 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n135 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 604 625 kl5Tree480_t3_b4_n135 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c136 chk_kl5Tree480_t3_b4_c137 chk_kl5Tree480_t3_b4_c138 chk_kl5Tree480_t3_b4_c139 chk_kl5Tree480_t3_b4_c140
private theorem chk_kl5Tree480_t3_b4_n115 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 104 125 kl5Tree480_t3_b4_n115 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c116 chk_kl5Tree480_t3_b4_n117 chk_kl5Tree480_t3_b4_n123 chk_kl5Tree480_t3_b4_n129 chk_kl5Tree480_t3_b4_n135
private theorem chk_kl5Tree480_t3_b4_n0 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 2 4 25 kl5Tree480_t3_b4_n0 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_n1 chk_kl5Tree480_t3_b4_n32 chk_kl5Tree480_t3_b4_n53 chk_kl5Tree480_t3_b4_n84 chk_kl5Tree480_t3_b4_n115
private theorem chk_kl5Tree480_t3_b4_c144 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 9 3125 kl5Tree480_t3_b4_c144 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c145 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 634 3125 kl5Tree480_t3_b4_c145 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c146 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1259 3125 kl5Tree480_t3_b4_c146 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c147 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1884 3125 kl5Tree480_t3_b4_c147 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c148 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2509 3125 kl5Tree480_t3_b4_c148 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n143 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 9 625 kl5Tree480_t3_b4_n143 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c144 chk_kl5Tree480_t3_b4_c145 chk_kl5Tree480_t3_b4_c146 chk_kl5Tree480_t3_b4_c147 chk_kl5Tree480_t3_b4_c148
private theorem chk_kl5Tree480_t3_b4_c150 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 134 3125 kl5Tree480_t3_b4_c150 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c151 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 759 3125 kl5Tree480_t3_b4_c151 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c152 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1384 3125 kl5Tree480_t3_b4_c152 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c153 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2009 3125 kl5Tree480_t3_b4_c153 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c154 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2634 3125 kl5Tree480_t3_b4_c154 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n149 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 134 625 kl5Tree480_t3_b4_n149 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c150 chk_kl5Tree480_t3_b4_c151 chk_kl5Tree480_t3_b4_c152 chk_kl5Tree480_t3_b4_c153 chk_kl5Tree480_t3_b4_c154
private theorem chk_kl5Tree480_t3_b4_c156 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 259 3125 kl5Tree480_t3_b4_c156 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c157 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 884 3125 kl5Tree480_t3_b4_c157 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c158 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1509 3125 kl5Tree480_t3_b4_c158 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c159 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2134 3125 kl5Tree480_t3_b4_c159 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c160 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2759 3125 kl5Tree480_t3_b4_c160 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n155 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 259 625 kl5Tree480_t3_b4_n155 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c156 chk_kl5Tree480_t3_b4_c157 chk_kl5Tree480_t3_b4_c158 chk_kl5Tree480_t3_b4_c159 chk_kl5Tree480_t3_b4_c160
private theorem chk_kl5Tree480_t3_b4_c162 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 384 3125 kl5Tree480_t3_b4_c162 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c163 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1009 3125 kl5Tree480_t3_b4_c163 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c164 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1634 3125 kl5Tree480_t3_b4_c164 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c165 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2259 3125 kl5Tree480_t3_b4_c165 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c166 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2884 3125 kl5Tree480_t3_b4_c166 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n161 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 384 625 kl5Tree480_t3_b4_n161 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c162 chk_kl5Tree480_t3_b4_c163 chk_kl5Tree480_t3_b4_c164 chk_kl5Tree480_t3_b4_c165 chk_kl5Tree480_t3_b4_c166
private theorem chk_kl5Tree480_t3_b4_c168 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 509 3125 kl5Tree480_t3_b4_c168 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c169 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1134 3125 kl5Tree480_t3_b4_c169 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c170 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1759 3125 kl5Tree480_t3_b4_c170 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c171 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2384 3125 kl5Tree480_t3_b4_c171 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c172 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3009 3125 kl5Tree480_t3_b4_c172 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n167 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 509 625 kl5Tree480_t3_b4_n167 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c168 chk_kl5Tree480_t3_b4_c169 chk_kl5Tree480_t3_b4_c170 chk_kl5Tree480_t3_b4_c171 chk_kl5Tree480_t3_b4_c172
private theorem chk_kl5Tree480_t3_b4_n142 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 9 125 kl5Tree480_t3_b4_n142 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_n143 chk_kl5Tree480_t3_b4_n149 chk_kl5Tree480_t3_b4_n155 chk_kl5Tree480_t3_b4_n161 chk_kl5Tree480_t3_b4_n167
private theorem chk_kl5Tree480_t3_b4_c175 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 34 3125 kl5Tree480_t3_b4_c175 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c176 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 659 3125 kl5Tree480_t3_b4_c176 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c177 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1284 3125 kl5Tree480_t3_b4_c177 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c178 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1909 3125 kl5Tree480_t3_b4_c178 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c179 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2534 3125 kl5Tree480_t3_b4_c179 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n174 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 34 625 kl5Tree480_t3_b4_n174 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c175 chk_kl5Tree480_t3_b4_c176 chk_kl5Tree480_t3_b4_c177 chk_kl5Tree480_t3_b4_c178 chk_kl5Tree480_t3_b4_c179
private theorem chk_kl5Tree480_t3_b4_c181 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 159 3125 kl5Tree480_t3_b4_c181 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c182 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 784 3125 kl5Tree480_t3_b4_c182 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c183 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1409 3125 kl5Tree480_t3_b4_c183 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c184 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2034 3125 kl5Tree480_t3_b4_c184 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c185 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2659 3125 kl5Tree480_t3_b4_c185 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n180 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 159 625 kl5Tree480_t3_b4_n180 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c181 chk_kl5Tree480_t3_b4_c182 chk_kl5Tree480_t3_b4_c183 chk_kl5Tree480_t3_b4_c184 chk_kl5Tree480_t3_b4_c185
private theorem chk_kl5Tree480_t3_b4_c187 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 284 3125 kl5Tree480_t3_b4_c187 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c188 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 909 3125 kl5Tree480_t3_b4_c188 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c189 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1534 3125 kl5Tree480_t3_b4_c189 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c190 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2159 3125 kl5Tree480_t3_b4_c190 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c191 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2784 3125 kl5Tree480_t3_b4_c191 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n186 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 284 625 kl5Tree480_t3_b4_n186 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c187 chk_kl5Tree480_t3_b4_c188 chk_kl5Tree480_t3_b4_c189 chk_kl5Tree480_t3_b4_c190 chk_kl5Tree480_t3_b4_c191
private theorem chk_kl5Tree480_t3_b4_c193 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 409 3125 kl5Tree480_t3_b4_c193 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c194 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1034 3125 kl5Tree480_t3_b4_c194 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c195 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1659 3125 kl5Tree480_t3_b4_c195 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c196 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2284 3125 kl5Tree480_t3_b4_c196 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c197 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2909 3125 kl5Tree480_t3_b4_c197 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n192 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 409 625 kl5Tree480_t3_b4_n192 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c193 chk_kl5Tree480_t3_b4_c194 chk_kl5Tree480_t3_b4_c195 chk_kl5Tree480_t3_b4_c196 chk_kl5Tree480_t3_b4_c197
private theorem chk_kl5Tree480_t3_b4_c199 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 534 3125 kl5Tree480_t3_b4_c199 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c200 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1159 3125 kl5Tree480_t3_b4_c200 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c201 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1784 3125 kl5Tree480_t3_b4_c201 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c202 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2409 3125 kl5Tree480_t3_b4_c202 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c203 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3034 3125 kl5Tree480_t3_b4_c203 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n198 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 534 625 kl5Tree480_t3_b4_n198 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c199 chk_kl5Tree480_t3_b4_c200 chk_kl5Tree480_t3_b4_c201 chk_kl5Tree480_t3_b4_c202 chk_kl5Tree480_t3_b4_c203
private theorem chk_kl5Tree480_t3_b4_n173 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 34 125 kl5Tree480_t3_b4_n173 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_n174 chk_kl5Tree480_t3_b4_n180 chk_kl5Tree480_t3_b4_n186 chk_kl5Tree480_t3_b4_n192 chk_kl5Tree480_t3_b4_n198
private theorem chk_kl5Tree480_t3_b4_c206 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 59 3125 kl5Tree480_t3_b4_c206 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c207 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 684 3125 kl5Tree480_t3_b4_c207 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c208 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1309 3125 kl5Tree480_t3_b4_c208 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c209 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1934 3125 kl5Tree480_t3_b4_c209 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c210 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2559 3125 kl5Tree480_t3_b4_c210 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n205 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 59 625 kl5Tree480_t3_b4_n205 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c206 chk_kl5Tree480_t3_b4_c207 chk_kl5Tree480_t3_b4_c208 chk_kl5Tree480_t3_b4_c209 chk_kl5Tree480_t3_b4_c210
private theorem chk_kl5Tree480_t3_b4_c212 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 184 3125 kl5Tree480_t3_b4_c212 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c213 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 809 3125 kl5Tree480_t3_b4_c213 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c214 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1434 3125 kl5Tree480_t3_b4_c214 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c215 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2059 3125 kl5Tree480_t3_b4_c215 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c216 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2684 3125 kl5Tree480_t3_b4_c216 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n211 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 184 625 kl5Tree480_t3_b4_n211 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c212 chk_kl5Tree480_t3_b4_c213 chk_kl5Tree480_t3_b4_c214 chk_kl5Tree480_t3_b4_c215 chk_kl5Tree480_t3_b4_c216
private theorem chk_kl5Tree480_t3_b4_c218 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 309 3125 kl5Tree480_t3_b4_c218 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c219 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 934 3125 kl5Tree480_t3_b4_c219 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c220 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1559 3125 kl5Tree480_t3_b4_c220 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c221 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2184 3125 kl5Tree480_t3_b4_c221 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c222 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2809 3125 kl5Tree480_t3_b4_c222 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n217 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 309 625 kl5Tree480_t3_b4_n217 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c218 chk_kl5Tree480_t3_b4_c219 chk_kl5Tree480_t3_b4_c220 chk_kl5Tree480_t3_b4_c221 chk_kl5Tree480_t3_b4_c222
private theorem chk_kl5Tree480_t3_b4_c224 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 434 3125 kl5Tree480_t3_b4_c224 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c225 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1059 3125 kl5Tree480_t3_b4_c225 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c226 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1684 3125 kl5Tree480_t3_b4_c226 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c227 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2309 3125 kl5Tree480_t3_b4_c227 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c228 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2934 3125 kl5Tree480_t3_b4_c228 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n223 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 434 625 kl5Tree480_t3_b4_n223 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c224 chk_kl5Tree480_t3_b4_c225 chk_kl5Tree480_t3_b4_c226 chk_kl5Tree480_t3_b4_c227 chk_kl5Tree480_t3_b4_c228
private theorem chk_kl5Tree480_t3_b4_c230 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 559 3125 kl5Tree480_t3_b4_c230 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c231 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1184 3125 kl5Tree480_t3_b4_c231 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c232 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1809 3125 kl5Tree480_t3_b4_c232 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c233 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2434 3125 kl5Tree480_t3_b4_c233 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c234 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3059 3125 kl5Tree480_t3_b4_c234 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n229 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 559 625 kl5Tree480_t3_b4_n229 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c230 chk_kl5Tree480_t3_b4_c231 chk_kl5Tree480_t3_b4_c232 chk_kl5Tree480_t3_b4_c233 chk_kl5Tree480_t3_b4_c234
private theorem chk_kl5Tree480_t3_b4_n204 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 59 125 kl5Tree480_t3_b4_n204 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_n205 chk_kl5Tree480_t3_b4_n211 chk_kl5Tree480_t3_b4_n217 chk_kl5Tree480_t3_b4_n223 chk_kl5Tree480_t3_b4_n229
private theorem chk_kl5Tree480_t3_b4_c237 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 84 3125 kl5Tree480_t3_b4_c237 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c238 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 709 3125 kl5Tree480_t3_b4_c238 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c239 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1334 3125 kl5Tree480_t3_b4_c239 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c240 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1959 3125 kl5Tree480_t3_b4_c240 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c241 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2584 3125 kl5Tree480_t3_b4_c241 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n236 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 84 625 kl5Tree480_t3_b4_n236 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c237 chk_kl5Tree480_t3_b4_c238 chk_kl5Tree480_t3_b4_c239 chk_kl5Tree480_t3_b4_c240 chk_kl5Tree480_t3_b4_c241
private theorem chk_kl5Tree480_t3_b4_c243 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 209 3125 kl5Tree480_t3_b4_c243 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c244 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 834 3125 kl5Tree480_t3_b4_c244 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c245 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1459 3125 kl5Tree480_t3_b4_c245 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c246 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2084 3125 kl5Tree480_t3_b4_c246 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c247 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2709 3125 kl5Tree480_t3_b4_c247 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n242 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 209 625 kl5Tree480_t3_b4_n242 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c243 chk_kl5Tree480_t3_b4_c244 chk_kl5Tree480_t3_b4_c245 chk_kl5Tree480_t3_b4_c246 chk_kl5Tree480_t3_b4_c247
private theorem chk_kl5Tree480_t3_b4_c249 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 334 3125 kl5Tree480_t3_b4_c249 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c250 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 959 3125 kl5Tree480_t3_b4_c250 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c251 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1584 3125 kl5Tree480_t3_b4_c251 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c252 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2209 3125 kl5Tree480_t3_b4_c252 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c253 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2834 3125 kl5Tree480_t3_b4_c253 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n248 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 334 625 kl5Tree480_t3_b4_n248 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c249 chk_kl5Tree480_t3_b4_c250 chk_kl5Tree480_t3_b4_c251 chk_kl5Tree480_t3_b4_c252 chk_kl5Tree480_t3_b4_c253
private theorem chk_kl5Tree480_t3_b4_c255 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 459 3125 kl5Tree480_t3_b4_c255 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c256 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1084 3125 kl5Tree480_t3_b4_c256 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c257 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1709 3125 kl5Tree480_t3_b4_c257 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c258 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2334 3125 kl5Tree480_t3_b4_c258 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c259 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2959 3125 kl5Tree480_t3_b4_c259 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n254 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 459 625 kl5Tree480_t3_b4_n254 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c255 chk_kl5Tree480_t3_b4_c256 chk_kl5Tree480_t3_b4_c257 chk_kl5Tree480_t3_b4_c258 chk_kl5Tree480_t3_b4_c259
private theorem chk_kl5Tree480_t3_b4_c261 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 584 3125 kl5Tree480_t3_b4_c261 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c262 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1209 3125 kl5Tree480_t3_b4_c262 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c263 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1834 3125 kl5Tree480_t3_b4_c263 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c264 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2459 3125 kl5Tree480_t3_b4_c264 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c265 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3084 3125 kl5Tree480_t3_b4_c265 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n260 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 584 625 kl5Tree480_t3_b4_n260 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c261 chk_kl5Tree480_t3_b4_c262 chk_kl5Tree480_t3_b4_c263 chk_kl5Tree480_t3_b4_c264 chk_kl5Tree480_t3_b4_c265
private theorem chk_kl5Tree480_t3_b4_n235 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 84 125 kl5Tree480_t3_b4_n235 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_n236 chk_kl5Tree480_t3_b4_n242 chk_kl5Tree480_t3_b4_n248 chk_kl5Tree480_t3_b4_n254 chk_kl5Tree480_t3_b4_n260
private theorem chk_kl5Tree480_t3_b4_c268 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 109 3125 kl5Tree480_t3_b4_c268 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c269 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 734 3125 kl5Tree480_t3_b4_c269 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c270 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1359 3125 kl5Tree480_t3_b4_c270 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c271 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1984 3125 kl5Tree480_t3_b4_c271 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c272 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2609 3125 kl5Tree480_t3_b4_c272 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n267 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 109 625 kl5Tree480_t3_b4_n267 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c268 chk_kl5Tree480_t3_b4_c269 chk_kl5Tree480_t3_b4_c270 chk_kl5Tree480_t3_b4_c271 chk_kl5Tree480_t3_b4_c272
private theorem chk_kl5Tree480_t3_b4_c274 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 234 3125 kl5Tree480_t3_b4_c274 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c275 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 859 3125 kl5Tree480_t3_b4_c275 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c276 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1484 3125 kl5Tree480_t3_b4_c276 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c277 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2109 3125 kl5Tree480_t3_b4_c277 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c278 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2734 3125 kl5Tree480_t3_b4_c278 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n273 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 234 625 kl5Tree480_t3_b4_n273 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c274 chk_kl5Tree480_t3_b4_c275 chk_kl5Tree480_t3_b4_c276 chk_kl5Tree480_t3_b4_c277 chk_kl5Tree480_t3_b4_c278
private theorem chk_kl5Tree480_t3_b4_c280 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 359 3125 kl5Tree480_t3_b4_c280 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c281 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 984 3125 kl5Tree480_t3_b4_c281 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c282 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1609 3125 kl5Tree480_t3_b4_c282 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c283 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2234 3125 kl5Tree480_t3_b4_c283 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c284 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2859 3125 kl5Tree480_t3_b4_c284 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n279 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 359 625 kl5Tree480_t3_b4_n279 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c280 chk_kl5Tree480_t3_b4_c281 chk_kl5Tree480_t3_b4_c282 chk_kl5Tree480_t3_b4_c283 chk_kl5Tree480_t3_b4_c284
private theorem chk_kl5Tree480_t3_b4_c286 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 484 3125 kl5Tree480_t3_b4_c286 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c287 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1109 3125 kl5Tree480_t3_b4_c287 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c288 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1734 3125 kl5Tree480_t3_b4_c288 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c289 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2359 3125 kl5Tree480_t3_b4_c289 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c290 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2984 3125 kl5Tree480_t3_b4_c290 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n285 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 484 625 kl5Tree480_t3_b4_n285 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c286 chk_kl5Tree480_t3_b4_c287 chk_kl5Tree480_t3_b4_c288 chk_kl5Tree480_t3_b4_c289 chk_kl5Tree480_t3_b4_c290
private theorem chk_kl5Tree480_t3_b4_c292 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 609 3125 kl5Tree480_t3_b4_c292 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c293 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1234 3125 kl5Tree480_t3_b4_c293 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c294 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1859 3125 kl5Tree480_t3_b4_c294 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c295 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2484 3125 kl5Tree480_t3_b4_c295 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c296 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3109 3125 kl5Tree480_t3_b4_c296 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n291 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 609 625 kl5Tree480_t3_b4_n291 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c292 chk_kl5Tree480_t3_b4_c293 chk_kl5Tree480_t3_b4_c294 chk_kl5Tree480_t3_b4_c295 chk_kl5Tree480_t3_b4_c296
private theorem chk_kl5Tree480_t3_b4_n266 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 109 125 kl5Tree480_t3_b4_n266 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_n267 chk_kl5Tree480_t3_b4_n273 chk_kl5Tree480_t3_b4_n279 chk_kl5Tree480_t3_b4_n285 chk_kl5Tree480_t3_b4_n291
private theorem chk_kl5Tree480_t3_b4_n141 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 2 9 25 kl5Tree480_t3_b4_n141 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_n142 chk_kl5Tree480_t3_b4_n173 chk_kl5Tree480_t3_b4_n204 chk_kl5Tree480_t3_b4_n235 chk_kl5Tree480_t3_b4_n266
private theorem chk_kl5Tree480_t3_b4_c300 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 14 3125 kl5Tree480_t3_b4_c300 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c301 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 639 3125 kl5Tree480_t3_b4_c301 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c302 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1264 3125 kl5Tree480_t3_b4_c302 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c303 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1889 3125 kl5Tree480_t3_b4_c303 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c304 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2514 3125 kl5Tree480_t3_b4_c304 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n299 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 14 625 kl5Tree480_t3_b4_n299 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c300 chk_kl5Tree480_t3_b4_c301 chk_kl5Tree480_t3_b4_c302 chk_kl5Tree480_t3_b4_c303 chk_kl5Tree480_t3_b4_c304
private theorem chk_kl5Tree480_t3_b4_c306 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 139 3125 kl5Tree480_t3_b4_c306 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c307 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 764 3125 kl5Tree480_t3_b4_c307 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c308 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1389 3125 kl5Tree480_t3_b4_c308 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c309 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2014 3125 kl5Tree480_t3_b4_c309 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c310 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2639 3125 kl5Tree480_t3_b4_c310 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n305 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 139 625 kl5Tree480_t3_b4_n305 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c306 chk_kl5Tree480_t3_b4_c307 chk_kl5Tree480_t3_b4_c308 chk_kl5Tree480_t3_b4_c309 chk_kl5Tree480_t3_b4_c310
private theorem chk_kl5Tree480_t3_b4_c312 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 264 3125 kl5Tree480_t3_b4_c312 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c313 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 889 3125 kl5Tree480_t3_b4_c313 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c314 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1514 3125 kl5Tree480_t3_b4_c314 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c315 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2139 3125 kl5Tree480_t3_b4_c315 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c316 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2764 3125 kl5Tree480_t3_b4_c316 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n311 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 264 625 kl5Tree480_t3_b4_n311 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c312 chk_kl5Tree480_t3_b4_c313 chk_kl5Tree480_t3_b4_c314 chk_kl5Tree480_t3_b4_c315 chk_kl5Tree480_t3_b4_c316
private theorem chk_kl5Tree480_t3_b4_c318 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 389 3125 kl5Tree480_t3_b4_c318 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c319 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1014 3125 kl5Tree480_t3_b4_c319 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c320 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1639 3125 kl5Tree480_t3_b4_c320 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c321 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2264 3125 kl5Tree480_t3_b4_c321 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c322 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2889 3125 kl5Tree480_t3_b4_c322 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n317 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 389 625 kl5Tree480_t3_b4_n317 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c318 chk_kl5Tree480_t3_b4_c319 chk_kl5Tree480_t3_b4_c320 chk_kl5Tree480_t3_b4_c321 chk_kl5Tree480_t3_b4_c322
private theorem chk_kl5Tree480_t3_b4_c324 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 514 3125 kl5Tree480_t3_b4_c324 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c325 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1139 3125 kl5Tree480_t3_b4_c325 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c326 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1764 3125 kl5Tree480_t3_b4_c326 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c327 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2389 3125 kl5Tree480_t3_b4_c327 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c328 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3014 3125 kl5Tree480_t3_b4_c328 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n323 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 514 625 kl5Tree480_t3_b4_n323 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c324 chk_kl5Tree480_t3_b4_c325 chk_kl5Tree480_t3_b4_c326 chk_kl5Tree480_t3_b4_c327 chk_kl5Tree480_t3_b4_c328
private theorem chk_kl5Tree480_t3_b4_n298 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 14 125 kl5Tree480_t3_b4_n298 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_n299 chk_kl5Tree480_t3_b4_n305 chk_kl5Tree480_t3_b4_n311 chk_kl5Tree480_t3_b4_n317 chk_kl5Tree480_t3_b4_n323
private theorem chk_kl5Tree480_t3_b4_c331 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 39 3125 kl5Tree480_t3_b4_c331 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c332 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 664 3125 kl5Tree480_t3_b4_c332 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c333 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1289 3125 kl5Tree480_t3_b4_c333 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c334 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1914 3125 kl5Tree480_t3_b4_c334 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c335 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2539 3125 kl5Tree480_t3_b4_c335 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n330 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 39 625 kl5Tree480_t3_b4_n330 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c331 chk_kl5Tree480_t3_b4_c332 chk_kl5Tree480_t3_b4_c333 chk_kl5Tree480_t3_b4_c334 chk_kl5Tree480_t3_b4_c335
private theorem chk_kl5Tree480_t3_b4_c337 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 164 3125 kl5Tree480_t3_b4_c337 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c338 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 789 3125 kl5Tree480_t3_b4_c338 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c339 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1414 3125 kl5Tree480_t3_b4_c339 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c340 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2039 3125 kl5Tree480_t3_b4_c340 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c341 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2664 3125 kl5Tree480_t3_b4_c341 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n336 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 164 625 kl5Tree480_t3_b4_n336 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c337 chk_kl5Tree480_t3_b4_c338 chk_kl5Tree480_t3_b4_c339 chk_kl5Tree480_t3_b4_c340 chk_kl5Tree480_t3_b4_c341
private theorem chk_kl5Tree480_t3_b4_c343 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 289 3125 kl5Tree480_t3_b4_c343 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c344 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 914 3125 kl5Tree480_t3_b4_c344 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c345 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1539 3125 kl5Tree480_t3_b4_c345 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c346 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2164 3125 kl5Tree480_t3_b4_c346 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c347 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2789 3125 kl5Tree480_t3_b4_c347 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n342 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 289 625 kl5Tree480_t3_b4_n342 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c343 chk_kl5Tree480_t3_b4_c344 chk_kl5Tree480_t3_b4_c345 chk_kl5Tree480_t3_b4_c346 chk_kl5Tree480_t3_b4_c347
private theorem chk_kl5Tree480_t3_b4_c349 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 414 3125 kl5Tree480_t3_b4_c349 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c350 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1039 3125 kl5Tree480_t3_b4_c350 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c351 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1664 3125 kl5Tree480_t3_b4_c351 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c352 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2289 3125 kl5Tree480_t3_b4_c352 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c353 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2914 3125 kl5Tree480_t3_b4_c353 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n348 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 414 625 kl5Tree480_t3_b4_n348 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c349 chk_kl5Tree480_t3_b4_c350 chk_kl5Tree480_t3_b4_c351 chk_kl5Tree480_t3_b4_c352 chk_kl5Tree480_t3_b4_c353
private theorem chk_kl5Tree480_t3_b4_c355 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 539 3125 kl5Tree480_t3_b4_c355 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c356 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1164 3125 kl5Tree480_t3_b4_c356 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c357 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1789 3125 kl5Tree480_t3_b4_c357 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c358 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2414 3125 kl5Tree480_t3_b4_c358 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c359 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3039 3125 kl5Tree480_t3_b4_c359 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n354 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 539 625 kl5Tree480_t3_b4_n354 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c355 chk_kl5Tree480_t3_b4_c356 chk_kl5Tree480_t3_b4_c357 chk_kl5Tree480_t3_b4_c358 chk_kl5Tree480_t3_b4_c359
private theorem chk_kl5Tree480_t3_b4_n329 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 39 125 kl5Tree480_t3_b4_n329 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_n330 chk_kl5Tree480_t3_b4_n336 chk_kl5Tree480_t3_b4_n342 chk_kl5Tree480_t3_b4_n348 chk_kl5Tree480_t3_b4_n354
private theorem chk_kl5Tree480_t3_b4_c362 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 64 3125 kl5Tree480_t3_b4_c362 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c363 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 689 3125 kl5Tree480_t3_b4_c363 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c364 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1314 3125 kl5Tree480_t3_b4_c364 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c365 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1939 3125 kl5Tree480_t3_b4_c365 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c366 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2564 3125 kl5Tree480_t3_b4_c366 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n361 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 64 625 kl5Tree480_t3_b4_n361 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c362 chk_kl5Tree480_t3_b4_c363 chk_kl5Tree480_t3_b4_c364 chk_kl5Tree480_t3_b4_c365 chk_kl5Tree480_t3_b4_c366
private theorem chk_kl5Tree480_t3_b4_c367 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 189 625 kl5Tree480_t3_b4_c367 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c369 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 314 3125 kl5Tree480_t3_b4_c369 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c370 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 939 3125 kl5Tree480_t3_b4_c370 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c371 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1564 3125 kl5Tree480_t3_b4_c371 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c372 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2189 3125 kl5Tree480_t3_b4_c372 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c373 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2814 3125 kl5Tree480_t3_b4_c373 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n368 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 314 625 kl5Tree480_t3_b4_n368 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c369 chk_kl5Tree480_t3_b4_c370 chk_kl5Tree480_t3_b4_c371 chk_kl5Tree480_t3_b4_c372 chk_kl5Tree480_t3_b4_c373
private theorem chk_kl5Tree480_t3_b4_c375 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 439 3125 kl5Tree480_t3_b4_c375 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c376 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1064 3125 kl5Tree480_t3_b4_c376 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c377 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1689 3125 kl5Tree480_t3_b4_c377 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c378 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2314 3125 kl5Tree480_t3_b4_c378 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c379 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2939 3125 kl5Tree480_t3_b4_c379 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n374 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 439 625 kl5Tree480_t3_b4_n374 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c375 chk_kl5Tree480_t3_b4_c376 chk_kl5Tree480_t3_b4_c377 chk_kl5Tree480_t3_b4_c378 chk_kl5Tree480_t3_b4_c379
private theorem chk_kl5Tree480_t3_b4_c381 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 564 3125 kl5Tree480_t3_b4_c381 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c382 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1189 3125 kl5Tree480_t3_b4_c382 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c383 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1814 3125 kl5Tree480_t3_b4_c383 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c384 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2439 3125 kl5Tree480_t3_b4_c384 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c385 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3064 3125 kl5Tree480_t3_b4_c385 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n380 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 564 625 kl5Tree480_t3_b4_n380 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c381 chk_kl5Tree480_t3_b4_c382 chk_kl5Tree480_t3_b4_c383 chk_kl5Tree480_t3_b4_c384 chk_kl5Tree480_t3_b4_c385
private theorem chk_kl5Tree480_t3_b4_n360 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 64 125 kl5Tree480_t3_b4_n360 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_n361 chk_kl5Tree480_t3_b4_c367 chk_kl5Tree480_t3_b4_n368 chk_kl5Tree480_t3_b4_n374 chk_kl5Tree480_t3_b4_n380
private theorem chk_kl5Tree480_t3_b4_c388 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 89 3125 kl5Tree480_t3_b4_c388 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c389 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 714 3125 kl5Tree480_t3_b4_c389 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c390 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1339 3125 kl5Tree480_t3_b4_c390 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c391 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1964 3125 kl5Tree480_t3_b4_c391 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c392 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2589 3125 kl5Tree480_t3_b4_c392 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n387 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 89 625 kl5Tree480_t3_b4_n387 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c388 chk_kl5Tree480_t3_b4_c389 chk_kl5Tree480_t3_b4_c390 chk_kl5Tree480_t3_b4_c391 chk_kl5Tree480_t3_b4_c392
private theorem chk_kl5Tree480_t3_b4_c394 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 214 3125 kl5Tree480_t3_b4_c394 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c395 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 839 3125 kl5Tree480_t3_b4_c395 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c396 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1464 3125 kl5Tree480_t3_b4_c396 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c397 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2089 3125 kl5Tree480_t3_b4_c397 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c398 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2714 3125 kl5Tree480_t3_b4_c398 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n393 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 214 625 kl5Tree480_t3_b4_n393 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c394 chk_kl5Tree480_t3_b4_c395 chk_kl5Tree480_t3_b4_c396 chk_kl5Tree480_t3_b4_c397 chk_kl5Tree480_t3_b4_c398
private theorem chk_kl5Tree480_t3_b4_c400 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 339 3125 kl5Tree480_t3_b4_c400 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c401 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 964 3125 kl5Tree480_t3_b4_c401 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c402 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1589 3125 kl5Tree480_t3_b4_c402 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c403 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2214 3125 kl5Tree480_t3_b4_c403 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c404 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2839 3125 kl5Tree480_t3_b4_c404 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n399 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 339 625 kl5Tree480_t3_b4_n399 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c400 chk_kl5Tree480_t3_b4_c401 chk_kl5Tree480_t3_b4_c402 chk_kl5Tree480_t3_b4_c403 chk_kl5Tree480_t3_b4_c404
private theorem chk_kl5Tree480_t3_b4_c406 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 464 3125 kl5Tree480_t3_b4_c406 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c407 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1089 3125 kl5Tree480_t3_b4_c407 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c408 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1714 3125 kl5Tree480_t3_b4_c408 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c409 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2339 3125 kl5Tree480_t3_b4_c409 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c410 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2964 3125 kl5Tree480_t3_b4_c410 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n405 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 464 625 kl5Tree480_t3_b4_n405 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c406 chk_kl5Tree480_t3_b4_c407 chk_kl5Tree480_t3_b4_c408 chk_kl5Tree480_t3_b4_c409 chk_kl5Tree480_t3_b4_c410
private theorem chk_kl5Tree480_t3_b4_c412 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 589 3125 kl5Tree480_t3_b4_c412 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c413 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1214 3125 kl5Tree480_t3_b4_c413 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c414 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1839 3125 kl5Tree480_t3_b4_c414 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c415 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2464 3125 kl5Tree480_t3_b4_c415 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c416 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3089 3125 kl5Tree480_t3_b4_c416 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n411 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 589 625 kl5Tree480_t3_b4_n411 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c412 chk_kl5Tree480_t3_b4_c413 chk_kl5Tree480_t3_b4_c414 chk_kl5Tree480_t3_b4_c415 chk_kl5Tree480_t3_b4_c416
private theorem chk_kl5Tree480_t3_b4_n386 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 89 125 kl5Tree480_t3_b4_n386 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_n387 chk_kl5Tree480_t3_b4_n393 chk_kl5Tree480_t3_b4_n399 chk_kl5Tree480_t3_b4_n405 chk_kl5Tree480_t3_b4_n411
private theorem chk_kl5Tree480_t3_b4_c419 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 114 3125 kl5Tree480_t3_b4_c419 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c420 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 739 3125 kl5Tree480_t3_b4_c420 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c421 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1364 3125 kl5Tree480_t3_b4_c421 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c422 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1989 3125 kl5Tree480_t3_b4_c422 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c423 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2614 3125 kl5Tree480_t3_b4_c423 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n418 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 114 625 kl5Tree480_t3_b4_n418 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c419 chk_kl5Tree480_t3_b4_c420 chk_kl5Tree480_t3_b4_c421 chk_kl5Tree480_t3_b4_c422 chk_kl5Tree480_t3_b4_c423
private theorem chk_kl5Tree480_t3_b4_c425 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 239 3125 kl5Tree480_t3_b4_c425 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c426 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 864 3125 kl5Tree480_t3_b4_c426 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c427 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1489 3125 kl5Tree480_t3_b4_c427 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c428 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2114 3125 kl5Tree480_t3_b4_c428 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c429 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2739 3125 kl5Tree480_t3_b4_c429 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n424 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 239 625 kl5Tree480_t3_b4_n424 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c425 chk_kl5Tree480_t3_b4_c426 chk_kl5Tree480_t3_b4_c427 chk_kl5Tree480_t3_b4_c428 chk_kl5Tree480_t3_b4_c429
private theorem chk_kl5Tree480_t3_b4_c431 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 364 3125 kl5Tree480_t3_b4_c431 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c432 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 989 3125 kl5Tree480_t3_b4_c432 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c433 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1614 3125 kl5Tree480_t3_b4_c433 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c434 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2239 3125 kl5Tree480_t3_b4_c434 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c435 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2864 3125 kl5Tree480_t3_b4_c435 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n430 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 364 625 kl5Tree480_t3_b4_n430 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c431 chk_kl5Tree480_t3_b4_c432 chk_kl5Tree480_t3_b4_c433 chk_kl5Tree480_t3_b4_c434 chk_kl5Tree480_t3_b4_c435
private theorem chk_kl5Tree480_t3_b4_c437 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 489 3125 kl5Tree480_t3_b4_c437 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c438 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1114 3125 kl5Tree480_t3_b4_c438 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c439 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1739 3125 kl5Tree480_t3_b4_c439 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c440 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2364 3125 kl5Tree480_t3_b4_c440 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c441 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2989 3125 kl5Tree480_t3_b4_c441 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n436 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 489 625 kl5Tree480_t3_b4_n436 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c437 chk_kl5Tree480_t3_b4_c438 chk_kl5Tree480_t3_b4_c439 chk_kl5Tree480_t3_b4_c440 chk_kl5Tree480_t3_b4_c441
private theorem chk_kl5Tree480_t3_b4_c443 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 614 3125 kl5Tree480_t3_b4_c443 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c444 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1239 3125 kl5Tree480_t3_b4_c444 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c445 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1864 3125 kl5Tree480_t3_b4_c445 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c446 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2489 3125 kl5Tree480_t3_b4_c446 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c447 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3114 3125 kl5Tree480_t3_b4_c447 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n442 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 614 625 kl5Tree480_t3_b4_n442 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c443 chk_kl5Tree480_t3_b4_c444 chk_kl5Tree480_t3_b4_c445 chk_kl5Tree480_t3_b4_c446 chk_kl5Tree480_t3_b4_c447
private theorem chk_kl5Tree480_t3_b4_n417 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 114 125 kl5Tree480_t3_b4_n417 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_n418 chk_kl5Tree480_t3_b4_n424 chk_kl5Tree480_t3_b4_n430 chk_kl5Tree480_t3_b4_n436 chk_kl5Tree480_t3_b4_n442
private theorem chk_kl5Tree480_t3_b4_n297 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 2 14 25 kl5Tree480_t3_b4_n297 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_n298 chk_kl5Tree480_t3_b4_n329 chk_kl5Tree480_t3_b4_n360 chk_kl5Tree480_t3_b4_n386 chk_kl5Tree480_t3_b4_n417
private theorem chk_kl5Tree480_t3_b4_c451 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 19 3125 kl5Tree480_t3_b4_c451 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c452 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 644 3125 kl5Tree480_t3_b4_c452 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c453 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1269 3125 kl5Tree480_t3_b4_c453 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c454 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1894 3125 kl5Tree480_t3_b4_c454 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c455 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2519 3125 kl5Tree480_t3_b4_c455 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n450 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 19 625 kl5Tree480_t3_b4_n450 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c451 chk_kl5Tree480_t3_b4_c452 chk_kl5Tree480_t3_b4_c453 chk_kl5Tree480_t3_b4_c454 chk_kl5Tree480_t3_b4_c455
private theorem chk_kl5Tree480_t3_b4_c457 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 144 3125 kl5Tree480_t3_b4_c457 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c458 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 769 3125 kl5Tree480_t3_b4_c458 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c459 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1394 3125 kl5Tree480_t3_b4_c459 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c460 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2019 3125 kl5Tree480_t3_b4_c460 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c461 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2644 3125 kl5Tree480_t3_b4_c461 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n456 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 144 625 kl5Tree480_t3_b4_n456 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c457 chk_kl5Tree480_t3_b4_c458 chk_kl5Tree480_t3_b4_c459 chk_kl5Tree480_t3_b4_c460 chk_kl5Tree480_t3_b4_c461
private theorem chk_kl5Tree480_t3_b4_c463 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 269 3125 kl5Tree480_t3_b4_c463 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c464 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 894 3125 kl5Tree480_t3_b4_c464 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c465 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1519 3125 kl5Tree480_t3_b4_c465 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c466 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2144 3125 kl5Tree480_t3_b4_c466 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c467 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2769 3125 kl5Tree480_t3_b4_c467 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n462 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 269 625 kl5Tree480_t3_b4_n462 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c463 chk_kl5Tree480_t3_b4_c464 chk_kl5Tree480_t3_b4_c465 chk_kl5Tree480_t3_b4_c466 chk_kl5Tree480_t3_b4_c467
private theorem chk_kl5Tree480_t3_b4_c469 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 394 3125 kl5Tree480_t3_b4_c469 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c470 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1019 3125 kl5Tree480_t3_b4_c470 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c471 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1644 3125 kl5Tree480_t3_b4_c471 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c472 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2269 3125 kl5Tree480_t3_b4_c472 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c473 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2894 3125 kl5Tree480_t3_b4_c473 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n468 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 394 625 kl5Tree480_t3_b4_n468 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c469 chk_kl5Tree480_t3_b4_c470 chk_kl5Tree480_t3_b4_c471 chk_kl5Tree480_t3_b4_c472 chk_kl5Tree480_t3_b4_c473
private theorem chk_kl5Tree480_t3_b4_c475 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 519 3125 kl5Tree480_t3_b4_c475 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c476 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1144 3125 kl5Tree480_t3_b4_c476 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c477 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1769 3125 kl5Tree480_t3_b4_c477 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c478 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2394 3125 kl5Tree480_t3_b4_c478 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c479 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3019 3125 kl5Tree480_t3_b4_c479 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n474 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 519 625 kl5Tree480_t3_b4_n474 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c475 chk_kl5Tree480_t3_b4_c476 chk_kl5Tree480_t3_b4_c477 chk_kl5Tree480_t3_b4_c478 chk_kl5Tree480_t3_b4_c479
private theorem chk_kl5Tree480_t3_b4_n449 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 19 125 kl5Tree480_t3_b4_n449 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_n450 chk_kl5Tree480_t3_b4_n456 chk_kl5Tree480_t3_b4_n462 chk_kl5Tree480_t3_b4_n468 chk_kl5Tree480_t3_b4_n474
private theorem chk_kl5Tree480_t3_b4_c482 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 44 3125 kl5Tree480_t3_b4_c482 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c483 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 669 3125 kl5Tree480_t3_b4_c483 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c484 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1294 3125 kl5Tree480_t3_b4_c484 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c485 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1919 3125 kl5Tree480_t3_b4_c485 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c486 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2544 3125 kl5Tree480_t3_b4_c486 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n481 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 44 625 kl5Tree480_t3_b4_n481 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c482 chk_kl5Tree480_t3_b4_c483 chk_kl5Tree480_t3_b4_c484 chk_kl5Tree480_t3_b4_c485 chk_kl5Tree480_t3_b4_c486
private theorem chk_kl5Tree480_t3_b4_c488 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 169 3125 kl5Tree480_t3_b4_c488 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c489 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 794 3125 kl5Tree480_t3_b4_c489 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c490 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1419 3125 kl5Tree480_t3_b4_c490 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c491 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2044 3125 kl5Tree480_t3_b4_c491 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c492 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2669 3125 kl5Tree480_t3_b4_c492 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n487 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 169 625 kl5Tree480_t3_b4_n487 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c488 chk_kl5Tree480_t3_b4_c489 chk_kl5Tree480_t3_b4_c490 chk_kl5Tree480_t3_b4_c491 chk_kl5Tree480_t3_b4_c492
private theorem chk_kl5Tree480_t3_b4_c493 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 294 625 kl5Tree480_t3_b4_c493 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c495 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 419 3125 kl5Tree480_t3_b4_c495 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c496 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1044 3125 kl5Tree480_t3_b4_c496 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c497 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1669 3125 kl5Tree480_t3_b4_c497 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c498 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2294 3125 kl5Tree480_t3_b4_c498 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c499 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2919 3125 kl5Tree480_t3_b4_c499 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n494 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 419 625 kl5Tree480_t3_b4_n494 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c495 chk_kl5Tree480_t3_b4_c496 chk_kl5Tree480_t3_b4_c497 chk_kl5Tree480_t3_b4_c498 chk_kl5Tree480_t3_b4_c499
private theorem chk_kl5Tree480_t3_b4_c501 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 544 3125 kl5Tree480_t3_b4_c501 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c502 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1169 3125 kl5Tree480_t3_b4_c502 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c503 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1794 3125 kl5Tree480_t3_b4_c503 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c504 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2419 3125 kl5Tree480_t3_b4_c504 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c505 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3044 3125 kl5Tree480_t3_b4_c505 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n500 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 544 625 kl5Tree480_t3_b4_n500 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c501 chk_kl5Tree480_t3_b4_c502 chk_kl5Tree480_t3_b4_c503 chk_kl5Tree480_t3_b4_c504 chk_kl5Tree480_t3_b4_c505
private theorem chk_kl5Tree480_t3_b4_n480 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 44 125 kl5Tree480_t3_b4_n480 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_n481 chk_kl5Tree480_t3_b4_n487 chk_kl5Tree480_t3_b4_c493 chk_kl5Tree480_t3_b4_n494 chk_kl5Tree480_t3_b4_n500
private theorem chk_kl5Tree480_t3_b4_c508 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 69 3125 kl5Tree480_t3_b4_c508 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c509 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 694 3125 kl5Tree480_t3_b4_c509 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c510 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1319 3125 kl5Tree480_t3_b4_c510 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c511 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1944 3125 kl5Tree480_t3_b4_c511 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c512 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2569 3125 kl5Tree480_t3_b4_c512 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n507 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 69 625 kl5Tree480_t3_b4_n507 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c508 chk_kl5Tree480_t3_b4_c509 chk_kl5Tree480_t3_b4_c510 chk_kl5Tree480_t3_b4_c511 chk_kl5Tree480_t3_b4_c512
private theorem chk_kl5Tree480_t3_b4_c514 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 194 3125 kl5Tree480_t3_b4_c514 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c515 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 819 3125 kl5Tree480_t3_b4_c515 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c516 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1444 3125 kl5Tree480_t3_b4_c516 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c517 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2069 3125 kl5Tree480_t3_b4_c517 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c518 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2694 3125 kl5Tree480_t3_b4_c518 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n513 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 194 625 kl5Tree480_t3_b4_n513 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c514 chk_kl5Tree480_t3_b4_c515 chk_kl5Tree480_t3_b4_c516 chk_kl5Tree480_t3_b4_c517 chk_kl5Tree480_t3_b4_c518
private theorem chk_kl5Tree480_t3_b4_c520 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 319 3125 kl5Tree480_t3_b4_c520 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c521 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 944 3125 kl5Tree480_t3_b4_c521 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c522 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1569 3125 kl5Tree480_t3_b4_c522 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c523 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2194 3125 kl5Tree480_t3_b4_c523 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c524 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2819 3125 kl5Tree480_t3_b4_c524 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n519 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 319 625 kl5Tree480_t3_b4_n519 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c520 chk_kl5Tree480_t3_b4_c521 chk_kl5Tree480_t3_b4_c522 chk_kl5Tree480_t3_b4_c523 chk_kl5Tree480_t3_b4_c524
private theorem chk_kl5Tree480_t3_b4_c526 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 444 3125 kl5Tree480_t3_b4_c526 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c527 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1069 3125 kl5Tree480_t3_b4_c527 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c528 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1694 3125 kl5Tree480_t3_b4_c528 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c529 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2319 3125 kl5Tree480_t3_b4_c529 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c530 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2944 3125 kl5Tree480_t3_b4_c530 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n525 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 444 625 kl5Tree480_t3_b4_n525 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c526 chk_kl5Tree480_t3_b4_c527 chk_kl5Tree480_t3_b4_c528 chk_kl5Tree480_t3_b4_c529 chk_kl5Tree480_t3_b4_c530
private theorem chk_kl5Tree480_t3_b4_c532 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 569 3125 kl5Tree480_t3_b4_c532 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c533 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1194 3125 kl5Tree480_t3_b4_c533 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c534 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1819 3125 kl5Tree480_t3_b4_c534 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c535 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2444 3125 kl5Tree480_t3_b4_c535 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c536 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3069 3125 kl5Tree480_t3_b4_c536 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n531 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 569 625 kl5Tree480_t3_b4_n531 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c532 chk_kl5Tree480_t3_b4_c533 chk_kl5Tree480_t3_b4_c534 chk_kl5Tree480_t3_b4_c535 chk_kl5Tree480_t3_b4_c536
private theorem chk_kl5Tree480_t3_b4_n506 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 69 125 kl5Tree480_t3_b4_n506 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_n507 chk_kl5Tree480_t3_b4_n513 chk_kl5Tree480_t3_b4_n519 chk_kl5Tree480_t3_b4_n525 chk_kl5Tree480_t3_b4_n531
private theorem chk_kl5Tree480_t3_b4_c539 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 94 3125 kl5Tree480_t3_b4_c539 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c540 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 719 3125 kl5Tree480_t3_b4_c540 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c541 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1344 3125 kl5Tree480_t3_b4_c541 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c542 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1969 3125 kl5Tree480_t3_b4_c542 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c543 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2594 3125 kl5Tree480_t3_b4_c543 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n538 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 94 625 kl5Tree480_t3_b4_n538 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c539 chk_kl5Tree480_t3_b4_c540 chk_kl5Tree480_t3_b4_c541 chk_kl5Tree480_t3_b4_c542 chk_kl5Tree480_t3_b4_c543
private theorem chk_kl5Tree480_t3_b4_c545 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 219 3125 kl5Tree480_t3_b4_c545 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c546 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 844 3125 kl5Tree480_t3_b4_c546 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c547 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1469 3125 kl5Tree480_t3_b4_c547 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c548 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2094 3125 kl5Tree480_t3_b4_c548 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c549 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2719 3125 kl5Tree480_t3_b4_c549 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n544 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 219 625 kl5Tree480_t3_b4_n544 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c545 chk_kl5Tree480_t3_b4_c546 chk_kl5Tree480_t3_b4_c547 chk_kl5Tree480_t3_b4_c548 chk_kl5Tree480_t3_b4_c549
private theorem chk_kl5Tree480_t3_b4_c551 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 344 3125 kl5Tree480_t3_b4_c551 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c552 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 969 3125 kl5Tree480_t3_b4_c552 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c553 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1594 3125 kl5Tree480_t3_b4_c553 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c554 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2219 3125 kl5Tree480_t3_b4_c554 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c555 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2844 3125 kl5Tree480_t3_b4_c555 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n550 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 344 625 kl5Tree480_t3_b4_n550 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c551 chk_kl5Tree480_t3_b4_c552 chk_kl5Tree480_t3_b4_c553 chk_kl5Tree480_t3_b4_c554 chk_kl5Tree480_t3_b4_c555
private theorem chk_kl5Tree480_t3_b4_c557 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 469 3125 kl5Tree480_t3_b4_c557 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c558 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1094 3125 kl5Tree480_t3_b4_c558 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c559 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1719 3125 kl5Tree480_t3_b4_c559 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c560 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2344 3125 kl5Tree480_t3_b4_c560 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c561 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2969 3125 kl5Tree480_t3_b4_c561 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n556 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 469 625 kl5Tree480_t3_b4_n556 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c557 chk_kl5Tree480_t3_b4_c558 chk_kl5Tree480_t3_b4_c559 chk_kl5Tree480_t3_b4_c560 chk_kl5Tree480_t3_b4_c561
private theorem chk_kl5Tree480_t3_b4_c562 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 594 625 kl5Tree480_t3_b4_c562 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n537 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 94 125 kl5Tree480_t3_b4_n537 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_n538 chk_kl5Tree480_t3_b4_n544 chk_kl5Tree480_t3_b4_n550 chk_kl5Tree480_t3_b4_n556 chk_kl5Tree480_t3_b4_c562
private theorem chk_kl5Tree480_t3_b4_c565 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 119 3125 kl5Tree480_t3_b4_c565 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c566 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 744 3125 kl5Tree480_t3_b4_c566 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c567 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1369 3125 kl5Tree480_t3_b4_c567 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c568 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1994 3125 kl5Tree480_t3_b4_c568 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c569 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2619 3125 kl5Tree480_t3_b4_c569 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n564 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 119 625 kl5Tree480_t3_b4_n564 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c565 chk_kl5Tree480_t3_b4_c566 chk_kl5Tree480_t3_b4_c567 chk_kl5Tree480_t3_b4_c568 chk_kl5Tree480_t3_b4_c569
private theorem chk_kl5Tree480_t3_b4_c571 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 244 3125 kl5Tree480_t3_b4_c571 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c572 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 869 3125 kl5Tree480_t3_b4_c572 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c573 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1494 3125 kl5Tree480_t3_b4_c573 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c574 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2119 3125 kl5Tree480_t3_b4_c574 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c575 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2744 3125 kl5Tree480_t3_b4_c575 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n570 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 244 625 kl5Tree480_t3_b4_n570 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c571 chk_kl5Tree480_t3_b4_c572 chk_kl5Tree480_t3_b4_c573 chk_kl5Tree480_t3_b4_c574 chk_kl5Tree480_t3_b4_c575
private theorem chk_kl5Tree480_t3_b4_c577 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 369 3125 kl5Tree480_t3_b4_c577 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c578 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 994 3125 kl5Tree480_t3_b4_c578 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c579 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1619 3125 kl5Tree480_t3_b4_c579 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c580 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2244 3125 kl5Tree480_t3_b4_c580 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c581 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2869 3125 kl5Tree480_t3_b4_c581 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n576 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 369 625 kl5Tree480_t3_b4_n576 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c577 chk_kl5Tree480_t3_b4_c578 chk_kl5Tree480_t3_b4_c579 chk_kl5Tree480_t3_b4_c580 chk_kl5Tree480_t3_b4_c581
private theorem chk_kl5Tree480_t3_b4_c583 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 494 3125 kl5Tree480_t3_b4_c583 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c584 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1119 3125 kl5Tree480_t3_b4_c584 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c585 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1744 3125 kl5Tree480_t3_b4_c585 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c586 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2369 3125 kl5Tree480_t3_b4_c586 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c587 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2994 3125 kl5Tree480_t3_b4_c587 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n582 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 494 625 kl5Tree480_t3_b4_n582 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c583 chk_kl5Tree480_t3_b4_c584 chk_kl5Tree480_t3_b4_c585 chk_kl5Tree480_t3_b4_c586 chk_kl5Tree480_t3_b4_c587
private theorem chk_kl5Tree480_t3_b4_c589 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 619 3125 kl5Tree480_t3_b4_c589 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c590 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1244 3125 kl5Tree480_t3_b4_c590 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c591 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1869 3125 kl5Tree480_t3_b4_c591 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c592 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2494 3125 kl5Tree480_t3_b4_c592 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c593 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3119 3125 kl5Tree480_t3_b4_c593 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n588 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 619 625 kl5Tree480_t3_b4_n588 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c589 chk_kl5Tree480_t3_b4_c590 chk_kl5Tree480_t3_b4_c591 chk_kl5Tree480_t3_b4_c592 chk_kl5Tree480_t3_b4_c593
private theorem chk_kl5Tree480_t3_b4_n563 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 119 125 kl5Tree480_t3_b4_n563 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_n564 chk_kl5Tree480_t3_b4_n570 chk_kl5Tree480_t3_b4_n576 chk_kl5Tree480_t3_b4_n582 chk_kl5Tree480_t3_b4_n588
private theorem chk_kl5Tree480_t3_b4_n448 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 2 19 25 kl5Tree480_t3_b4_n448 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_n449 chk_kl5Tree480_t3_b4_n480 chk_kl5Tree480_t3_b4_n506 chk_kl5Tree480_t3_b4_n537 chk_kl5Tree480_t3_b4_n563
private theorem chk_kl5Tree480_t3_b4_c597 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 24 3125 kl5Tree480_t3_b4_c597 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c598 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 649 3125 kl5Tree480_t3_b4_c598 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c599 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1274 3125 kl5Tree480_t3_b4_c599 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c600 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1899 3125 kl5Tree480_t3_b4_c600 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c601 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2524 3125 kl5Tree480_t3_b4_c601 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n596 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 24 625 kl5Tree480_t3_b4_n596 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c597 chk_kl5Tree480_t3_b4_c598 chk_kl5Tree480_t3_b4_c599 chk_kl5Tree480_t3_b4_c600 chk_kl5Tree480_t3_b4_c601
private theorem chk_kl5Tree480_t3_b4_c603 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 149 3125 kl5Tree480_t3_b4_c603 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c604 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 774 3125 kl5Tree480_t3_b4_c604 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c605 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1399 3125 kl5Tree480_t3_b4_c605 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c606 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2024 3125 kl5Tree480_t3_b4_c606 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c607 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2649 3125 kl5Tree480_t3_b4_c607 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n602 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 149 625 kl5Tree480_t3_b4_n602 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c603 chk_kl5Tree480_t3_b4_c604 chk_kl5Tree480_t3_b4_c605 chk_kl5Tree480_t3_b4_c606 chk_kl5Tree480_t3_b4_c607
private theorem chk_kl5Tree480_t3_b4_c609 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 274 3125 kl5Tree480_t3_b4_c609 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c610 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 899 3125 kl5Tree480_t3_b4_c610 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c611 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1524 3125 kl5Tree480_t3_b4_c611 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c612 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2149 3125 kl5Tree480_t3_b4_c612 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c613 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2774 3125 kl5Tree480_t3_b4_c613 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n608 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 274 625 kl5Tree480_t3_b4_n608 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c609 chk_kl5Tree480_t3_b4_c610 chk_kl5Tree480_t3_b4_c611 chk_kl5Tree480_t3_b4_c612 chk_kl5Tree480_t3_b4_c613
private theorem chk_kl5Tree480_t3_b4_c615 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 399 3125 kl5Tree480_t3_b4_c615 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c616 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1024 3125 kl5Tree480_t3_b4_c616 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c617 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1649 3125 kl5Tree480_t3_b4_c617 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c618 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2274 3125 kl5Tree480_t3_b4_c618 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c619 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2899 3125 kl5Tree480_t3_b4_c619 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n614 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 399 625 kl5Tree480_t3_b4_n614 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c615 chk_kl5Tree480_t3_b4_c616 chk_kl5Tree480_t3_b4_c617 chk_kl5Tree480_t3_b4_c618 chk_kl5Tree480_t3_b4_c619
private theorem chk_kl5Tree480_t3_b4_c621 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 524 3125 kl5Tree480_t3_b4_c621 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c622 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1149 3125 kl5Tree480_t3_b4_c622 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c623 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1774 3125 kl5Tree480_t3_b4_c623 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c624 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2399 3125 kl5Tree480_t3_b4_c624 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c625 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3024 3125 kl5Tree480_t3_b4_c625 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n620 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 524 625 kl5Tree480_t3_b4_n620 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c621 chk_kl5Tree480_t3_b4_c622 chk_kl5Tree480_t3_b4_c623 chk_kl5Tree480_t3_b4_c624 chk_kl5Tree480_t3_b4_c625
private theorem chk_kl5Tree480_t3_b4_n595 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 24 125 kl5Tree480_t3_b4_n595 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_n596 chk_kl5Tree480_t3_b4_n602 chk_kl5Tree480_t3_b4_n608 chk_kl5Tree480_t3_b4_n614 chk_kl5Tree480_t3_b4_n620
private theorem chk_kl5Tree480_t3_b4_c628 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 49 3125 kl5Tree480_t3_b4_c628 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c629 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 674 3125 kl5Tree480_t3_b4_c629 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c630 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1299 3125 kl5Tree480_t3_b4_c630 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c631 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1924 3125 kl5Tree480_t3_b4_c631 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c632 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2549 3125 kl5Tree480_t3_b4_c632 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n627 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 49 625 kl5Tree480_t3_b4_n627 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c628 chk_kl5Tree480_t3_b4_c629 chk_kl5Tree480_t3_b4_c630 chk_kl5Tree480_t3_b4_c631 chk_kl5Tree480_t3_b4_c632
private theorem chk_kl5Tree480_t3_b4_c634 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 174 3125 kl5Tree480_t3_b4_c634 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c635 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 799 3125 kl5Tree480_t3_b4_c635 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c636 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1424 3125 kl5Tree480_t3_b4_c636 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c637 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2049 3125 kl5Tree480_t3_b4_c637 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c638 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2674 3125 kl5Tree480_t3_b4_c638 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n633 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 174 625 kl5Tree480_t3_b4_n633 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c634 chk_kl5Tree480_t3_b4_c635 chk_kl5Tree480_t3_b4_c636 chk_kl5Tree480_t3_b4_c637 chk_kl5Tree480_t3_b4_c638
private theorem chk_kl5Tree480_t3_b4_c640 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 299 3125 kl5Tree480_t3_b4_c640 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c641 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 924 3125 kl5Tree480_t3_b4_c641 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c642 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1549 3125 kl5Tree480_t3_b4_c642 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c643 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2174 3125 kl5Tree480_t3_b4_c643 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c644 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2799 3125 kl5Tree480_t3_b4_c644 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n639 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 299 625 kl5Tree480_t3_b4_n639 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c640 chk_kl5Tree480_t3_b4_c641 chk_kl5Tree480_t3_b4_c642 chk_kl5Tree480_t3_b4_c643 chk_kl5Tree480_t3_b4_c644
private theorem chk_kl5Tree480_t3_b4_c645 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 424 625 kl5Tree480_t3_b4_c645 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c647 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 549 3125 kl5Tree480_t3_b4_c647 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c648 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1174 3125 kl5Tree480_t3_b4_c648 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c649 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1799 3125 kl5Tree480_t3_b4_c649 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c650 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2424 3125 kl5Tree480_t3_b4_c650 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c651 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3049 3125 kl5Tree480_t3_b4_c651 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n646 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 549 625 kl5Tree480_t3_b4_n646 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c647 chk_kl5Tree480_t3_b4_c648 chk_kl5Tree480_t3_b4_c649 chk_kl5Tree480_t3_b4_c650 chk_kl5Tree480_t3_b4_c651
private theorem chk_kl5Tree480_t3_b4_n626 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 49 125 kl5Tree480_t3_b4_n626 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_n627 chk_kl5Tree480_t3_b4_n633 chk_kl5Tree480_t3_b4_n639 chk_kl5Tree480_t3_b4_c645 chk_kl5Tree480_t3_b4_n646
private theorem chk_kl5Tree480_t3_b4_c654 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 74 3125 kl5Tree480_t3_b4_c654 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c655 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 699 3125 kl5Tree480_t3_b4_c655 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c656 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1324 3125 kl5Tree480_t3_b4_c656 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c657 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1949 3125 kl5Tree480_t3_b4_c657 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c658 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2574 3125 kl5Tree480_t3_b4_c658 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n653 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 74 625 kl5Tree480_t3_b4_n653 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c654 chk_kl5Tree480_t3_b4_c655 chk_kl5Tree480_t3_b4_c656 chk_kl5Tree480_t3_b4_c657 chk_kl5Tree480_t3_b4_c658
private theorem chk_kl5Tree480_t3_b4_c660 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 199 3125 kl5Tree480_t3_b4_c660 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c661 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 824 3125 kl5Tree480_t3_b4_c661 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c662 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1449 3125 kl5Tree480_t3_b4_c662 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c663 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2074 3125 kl5Tree480_t3_b4_c663 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c664 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2699 3125 kl5Tree480_t3_b4_c664 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n659 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 199 625 kl5Tree480_t3_b4_n659 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c660 chk_kl5Tree480_t3_b4_c661 chk_kl5Tree480_t3_b4_c662 chk_kl5Tree480_t3_b4_c663 chk_kl5Tree480_t3_b4_c664
private theorem chk_kl5Tree480_t3_b4_c666 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 324 3125 kl5Tree480_t3_b4_c666 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c667 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 949 3125 kl5Tree480_t3_b4_c667 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c668 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1574 3125 kl5Tree480_t3_b4_c668 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c669 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2199 3125 kl5Tree480_t3_b4_c669 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c670 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2824 3125 kl5Tree480_t3_b4_c670 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n665 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 324 625 kl5Tree480_t3_b4_n665 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c666 chk_kl5Tree480_t3_b4_c667 chk_kl5Tree480_t3_b4_c668 chk_kl5Tree480_t3_b4_c669 chk_kl5Tree480_t3_b4_c670
private theorem chk_kl5Tree480_t3_b4_c672 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 449 3125 kl5Tree480_t3_b4_c672 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c673 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1074 3125 kl5Tree480_t3_b4_c673 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c674 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1699 3125 kl5Tree480_t3_b4_c674 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c675 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2324 3125 kl5Tree480_t3_b4_c675 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c676 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2949 3125 kl5Tree480_t3_b4_c676 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n671 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 449 625 kl5Tree480_t3_b4_n671 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c672 chk_kl5Tree480_t3_b4_c673 chk_kl5Tree480_t3_b4_c674 chk_kl5Tree480_t3_b4_c675 chk_kl5Tree480_t3_b4_c676
private theorem chk_kl5Tree480_t3_b4_c678 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 574 3125 kl5Tree480_t3_b4_c678 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c679 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1199 3125 kl5Tree480_t3_b4_c679 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c680 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1824 3125 kl5Tree480_t3_b4_c680 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c681 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2449 3125 kl5Tree480_t3_b4_c681 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c682 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3074 3125 kl5Tree480_t3_b4_c682 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n677 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 574 625 kl5Tree480_t3_b4_n677 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c678 chk_kl5Tree480_t3_b4_c679 chk_kl5Tree480_t3_b4_c680 chk_kl5Tree480_t3_b4_c681 chk_kl5Tree480_t3_b4_c682
private theorem chk_kl5Tree480_t3_b4_n652 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 74 125 kl5Tree480_t3_b4_n652 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_n653 chk_kl5Tree480_t3_b4_n659 chk_kl5Tree480_t3_b4_n665 chk_kl5Tree480_t3_b4_n671 chk_kl5Tree480_t3_b4_n677
private theorem chk_kl5Tree480_t3_b4_c685 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 99 3125 kl5Tree480_t3_b4_c685 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c686 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 724 3125 kl5Tree480_t3_b4_c686 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c687 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1349 3125 kl5Tree480_t3_b4_c687 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c688 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1974 3125 kl5Tree480_t3_b4_c688 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c689 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2599 3125 kl5Tree480_t3_b4_c689 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n684 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 99 625 kl5Tree480_t3_b4_n684 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c685 chk_kl5Tree480_t3_b4_c686 chk_kl5Tree480_t3_b4_c687 chk_kl5Tree480_t3_b4_c688 chk_kl5Tree480_t3_b4_c689
private theorem chk_kl5Tree480_t3_b4_c691 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 224 3125 kl5Tree480_t3_b4_c691 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c692 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 849 3125 kl5Tree480_t3_b4_c692 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c693 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1474 3125 kl5Tree480_t3_b4_c693 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c694 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2099 3125 kl5Tree480_t3_b4_c694 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c695 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2724 3125 kl5Tree480_t3_b4_c695 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n690 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 224 625 kl5Tree480_t3_b4_n690 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c691 chk_kl5Tree480_t3_b4_c692 chk_kl5Tree480_t3_b4_c693 chk_kl5Tree480_t3_b4_c694 chk_kl5Tree480_t3_b4_c695
private theorem chk_kl5Tree480_t3_b4_c697 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 349 3125 kl5Tree480_t3_b4_c697 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c698 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 974 3125 kl5Tree480_t3_b4_c698 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c699 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1599 3125 kl5Tree480_t3_b4_c699 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c700 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2224 3125 kl5Tree480_t3_b4_c700 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c701 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2849 3125 kl5Tree480_t3_b4_c701 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n696 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 349 625 kl5Tree480_t3_b4_n696 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c697 chk_kl5Tree480_t3_b4_c698 chk_kl5Tree480_t3_b4_c699 chk_kl5Tree480_t3_b4_c700 chk_kl5Tree480_t3_b4_c701
private theorem chk_kl5Tree480_t3_b4_c702 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 474 625 kl5Tree480_t3_b4_c702 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c704 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 599 3125 kl5Tree480_t3_b4_c704 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c705 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1224 3125 kl5Tree480_t3_b4_c705 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c706 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1849 3125 kl5Tree480_t3_b4_c706 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c707 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2474 3125 kl5Tree480_t3_b4_c707 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c708 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3099 3125 kl5Tree480_t3_b4_c708 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n703 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 599 625 kl5Tree480_t3_b4_n703 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c704 chk_kl5Tree480_t3_b4_c705 chk_kl5Tree480_t3_b4_c706 chk_kl5Tree480_t3_b4_c707 chk_kl5Tree480_t3_b4_c708
private theorem chk_kl5Tree480_t3_b4_n683 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 99 125 kl5Tree480_t3_b4_n683 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_n684 chk_kl5Tree480_t3_b4_n690 chk_kl5Tree480_t3_b4_n696 chk_kl5Tree480_t3_b4_c702 chk_kl5Tree480_t3_b4_n703
private theorem chk_kl5Tree480_t3_b4_c711 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 124 3125 kl5Tree480_t3_b4_c711 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c712 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 749 3125 kl5Tree480_t3_b4_c712 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c713 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1374 3125 kl5Tree480_t3_b4_c713 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c714 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1999 3125 kl5Tree480_t3_b4_c714 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c715 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2624 3125 kl5Tree480_t3_b4_c715 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n710 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 124 625 kl5Tree480_t3_b4_n710 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c711 chk_kl5Tree480_t3_b4_c712 chk_kl5Tree480_t3_b4_c713 chk_kl5Tree480_t3_b4_c714 chk_kl5Tree480_t3_b4_c715
private theorem chk_kl5Tree480_t3_b4_c717 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 249 3125 kl5Tree480_t3_b4_c717 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c718 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 874 3125 kl5Tree480_t3_b4_c718 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c719 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1499 3125 kl5Tree480_t3_b4_c719 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c720 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2124 3125 kl5Tree480_t3_b4_c720 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c721 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2749 3125 kl5Tree480_t3_b4_c721 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n716 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 249 625 kl5Tree480_t3_b4_n716 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c717 chk_kl5Tree480_t3_b4_c718 chk_kl5Tree480_t3_b4_c719 chk_kl5Tree480_t3_b4_c720 chk_kl5Tree480_t3_b4_c721
private theorem chk_kl5Tree480_t3_b4_c723 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 374 3125 kl5Tree480_t3_b4_c723 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c724 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 999 3125 kl5Tree480_t3_b4_c724 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c725 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1624 3125 kl5Tree480_t3_b4_c725 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c726 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2249 3125 kl5Tree480_t3_b4_c726 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c727 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2874 3125 kl5Tree480_t3_b4_c727 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n722 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 374 625 kl5Tree480_t3_b4_n722 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c723 chk_kl5Tree480_t3_b4_c724 chk_kl5Tree480_t3_b4_c725 chk_kl5Tree480_t3_b4_c726 chk_kl5Tree480_t3_b4_c727
private theorem chk_kl5Tree480_t3_b4_c729 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 499 3125 kl5Tree480_t3_b4_c729 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c730 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1124 3125 kl5Tree480_t3_b4_c730 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c731 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1749 3125 kl5Tree480_t3_b4_c731 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c732 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2374 3125 kl5Tree480_t3_b4_c732 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c733 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2999 3125 kl5Tree480_t3_b4_c733 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n728 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 499 625 kl5Tree480_t3_b4_n728 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c729 chk_kl5Tree480_t3_b4_c730 chk_kl5Tree480_t3_b4_c731 chk_kl5Tree480_t3_b4_c732 chk_kl5Tree480_t3_b4_c733
private theorem chk_kl5Tree480_t3_b4_c735 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 624 3125 kl5Tree480_t3_b4_c735 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c736 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1249 3125 kl5Tree480_t3_b4_c736 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c737 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 1874 3125 kl5Tree480_t3_b4_c737 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c738 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 2499 3125 kl5Tree480_t3_b4_c738 = true := rfl
private theorem chk_kl5Tree480_t3_b4_c739 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 5 3124 3125 kl5Tree480_t3_b4_c739 = true := rfl
private theorem chk_kl5Tree480_t3_b4_n734 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 4 624 625 kl5Tree480_t3_b4_n734 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_c735 chk_kl5Tree480_t3_b4_c736 chk_kl5Tree480_t3_b4_c737 chk_kl5Tree480_t3_b4_c738 chk_kl5Tree480_t3_b4_c739
private theorem chk_kl5Tree480_t3_b4_n709 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 3 124 125 kl5Tree480_t3_b4_n709 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_n710 chk_kl5Tree480_t3_b4_n716 chk_kl5Tree480_t3_b4_n722 chk_kl5Tree480_t3_b4_n728 chk_kl5Tree480_t3_b4_n734
private theorem chk_kl5Tree480_t3_b4_n594 : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 79785 2 24 25 kl5Tree480_t3_b4_n594 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_n595 chk_kl5Tree480_t3_b4_n626 chk_kl5Tree480_t3_b4_n652 chk_kl5Tree480_t3_b4_n683 chk_kl5Tree480_t3_b4_n709

/-- Verified check shard for `kl5Tree480_t3_c4` (60,245 leaves). -/
theorem kl5Tree480_t3_c4_check : klMin5CheckSub3 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 kl5Params480.wl kl5Params480.w16 kl5Params480.w5_8 1 4 5 kl5Tree480_t3_c4 = true :=
  klMin5CheckSub3_node chk_kl5Tree480_t3_b4_n0 chk_kl5Tree480_t3_b4_n141 chk_kl5Tree480_t3_b4_n297 chk_kl5Tree480_t3_b4_n448 chk_kl5Tree480_t3_b4_n594

end
