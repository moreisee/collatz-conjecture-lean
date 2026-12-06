module

public import Collatz.FiveXFortyEightHundredthsTreeZero
public import Collatz.FiveXFortyEightHundredthsTreeOne
public import Collatz.FiveXFortyEightHundredthsTreeThree
public import Collatz.FiveXFortyEightHundredthsTreeFour

/-! # `5x + 1` `0.480` Check Shard `t4_c1` (61,905 leaves) -/

@[expose] public section

private theorem chk_kl5Tree480_t4_b1_c2 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 1 625 kl5Tree480_t4_b1_c2 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c4 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 126 3125 kl5Tree480_t4_b1_c4 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c5 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 751 3125 kl5Tree480_t4_b1_c5 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c6 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1376 3125 kl5Tree480_t4_b1_c6 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c7 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2001 3125 kl5Tree480_t4_b1_c7 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c8 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2626 3125 kl5Tree480_t4_b1_c8 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n3 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 126 625 kl5Tree480_t4_b1_n3 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c4 chk_kl5Tree480_t4_b1_c5 chk_kl5Tree480_t4_b1_c6 chk_kl5Tree480_t4_b1_c7 chk_kl5Tree480_t4_b1_c8
private theorem chk_kl5Tree480_t4_b1_c10 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 251 3125 kl5Tree480_t4_b1_c10 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c11 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 876 3125 kl5Tree480_t4_b1_c11 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c12 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1501 3125 kl5Tree480_t4_b1_c12 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c13 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2126 3125 kl5Tree480_t4_b1_c13 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c14 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2751 3125 kl5Tree480_t4_b1_c14 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n9 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 251 625 kl5Tree480_t4_b1_n9 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c10 chk_kl5Tree480_t4_b1_c11 chk_kl5Tree480_t4_b1_c12 chk_kl5Tree480_t4_b1_c13 chk_kl5Tree480_t4_b1_c14
private theorem chk_kl5Tree480_t4_b1_c16 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 376 3125 kl5Tree480_t4_b1_c16 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c17 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1001 3125 kl5Tree480_t4_b1_c17 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c18 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1626 3125 kl5Tree480_t4_b1_c18 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c19 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2251 3125 kl5Tree480_t4_b1_c19 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c20 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2876 3125 kl5Tree480_t4_b1_c20 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n15 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 376 625 kl5Tree480_t4_b1_n15 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c16 chk_kl5Tree480_t4_b1_c17 chk_kl5Tree480_t4_b1_c18 chk_kl5Tree480_t4_b1_c19 chk_kl5Tree480_t4_b1_c20
private theorem chk_kl5Tree480_t4_b1_c22 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 501 3125 kl5Tree480_t4_b1_c22 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c23 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1126 3125 kl5Tree480_t4_b1_c23 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c24 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1751 3125 kl5Tree480_t4_b1_c24 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c25 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2376 3125 kl5Tree480_t4_b1_c25 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c26 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3001 3125 kl5Tree480_t4_b1_c26 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n21 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 501 625 kl5Tree480_t4_b1_n21 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c22 chk_kl5Tree480_t4_b1_c23 chk_kl5Tree480_t4_b1_c24 chk_kl5Tree480_t4_b1_c25 chk_kl5Tree480_t4_b1_c26
private theorem chk_kl5Tree480_t4_b1_n1 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 1 125 kl5Tree480_t4_b1_n1 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c2 chk_kl5Tree480_t4_b1_n3 chk_kl5Tree480_t4_b1_n9 chk_kl5Tree480_t4_b1_n15 chk_kl5Tree480_t4_b1_n21
private theorem chk_kl5Tree480_t4_b1_c29 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 26 3125 kl5Tree480_t4_b1_c29 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c30 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 651 3125 kl5Tree480_t4_b1_c30 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c31 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1276 3125 kl5Tree480_t4_b1_c31 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c32 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1901 3125 kl5Tree480_t4_b1_c32 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c33 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2526 3125 kl5Tree480_t4_b1_c33 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n28 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 26 625 kl5Tree480_t4_b1_n28 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c29 chk_kl5Tree480_t4_b1_c30 chk_kl5Tree480_t4_b1_c31 chk_kl5Tree480_t4_b1_c32 chk_kl5Tree480_t4_b1_c33
private theorem chk_kl5Tree480_t4_b1_c35 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 151 3125 kl5Tree480_t4_b1_c35 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c36 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 776 3125 kl5Tree480_t4_b1_c36 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c37 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1401 3125 kl5Tree480_t4_b1_c37 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c38 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2026 3125 kl5Tree480_t4_b1_c38 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c39 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2651 3125 kl5Tree480_t4_b1_c39 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n34 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 151 625 kl5Tree480_t4_b1_n34 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c35 chk_kl5Tree480_t4_b1_c36 chk_kl5Tree480_t4_b1_c37 chk_kl5Tree480_t4_b1_c38 chk_kl5Tree480_t4_b1_c39
private theorem chk_kl5Tree480_t4_b1_c41 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 276 3125 kl5Tree480_t4_b1_c41 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c42 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 901 3125 kl5Tree480_t4_b1_c42 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c43 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1526 3125 kl5Tree480_t4_b1_c43 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c44 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2151 3125 kl5Tree480_t4_b1_c44 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c45 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2776 3125 kl5Tree480_t4_b1_c45 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n40 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 276 625 kl5Tree480_t4_b1_n40 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c41 chk_kl5Tree480_t4_b1_c42 chk_kl5Tree480_t4_b1_c43 chk_kl5Tree480_t4_b1_c44 chk_kl5Tree480_t4_b1_c45
private theorem chk_kl5Tree480_t4_b1_c47 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 401 3125 kl5Tree480_t4_b1_c47 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c48 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1026 3125 kl5Tree480_t4_b1_c48 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c49 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1651 3125 kl5Tree480_t4_b1_c49 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c50 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2276 3125 kl5Tree480_t4_b1_c50 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c51 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2901 3125 kl5Tree480_t4_b1_c51 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n46 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 401 625 kl5Tree480_t4_b1_n46 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c47 chk_kl5Tree480_t4_b1_c48 chk_kl5Tree480_t4_b1_c49 chk_kl5Tree480_t4_b1_c50 chk_kl5Tree480_t4_b1_c51
private theorem chk_kl5Tree480_t4_b1_c53 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 526 3125 kl5Tree480_t4_b1_c53 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c54 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1151 3125 kl5Tree480_t4_b1_c54 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c55 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1776 3125 kl5Tree480_t4_b1_c55 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c56 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2401 3125 kl5Tree480_t4_b1_c56 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c57 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3026 3125 kl5Tree480_t4_b1_c57 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n52 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 526 625 kl5Tree480_t4_b1_n52 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c53 chk_kl5Tree480_t4_b1_c54 chk_kl5Tree480_t4_b1_c55 chk_kl5Tree480_t4_b1_c56 chk_kl5Tree480_t4_b1_c57
private theorem chk_kl5Tree480_t4_b1_n27 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 26 125 kl5Tree480_t4_b1_n27 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_n28 chk_kl5Tree480_t4_b1_n34 chk_kl5Tree480_t4_b1_n40 chk_kl5Tree480_t4_b1_n46 chk_kl5Tree480_t4_b1_n52
private theorem chk_kl5Tree480_t4_b1_c60 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 51 3125 kl5Tree480_t4_b1_c60 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c61 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 676 3125 kl5Tree480_t4_b1_c61 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c62 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1301 3125 kl5Tree480_t4_b1_c62 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c63 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1926 3125 kl5Tree480_t4_b1_c63 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c64 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2551 3125 kl5Tree480_t4_b1_c64 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n59 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 51 625 kl5Tree480_t4_b1_n59 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c60 chk_kl5Tree480_t4_b1_c61 chk_kl5Tree480_t4_b1_c62 chk_kl5Tree480_t4_b1_c63 chk_kl5Tree480_t4_b1_c64
private theorem chk_kl5Tree480_t4_b1_c66 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 176 3125 kl5Tree480_t4_b1_c66 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c67 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 801 3125 kl5Tree480_t4_b1_c67 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c68 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1426 3125 kl5Tree480_t4_b1_c68 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c69 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2051 3125 kl5Tree480_t4_b1_c69 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c70 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2676 3125 kl5Tree480_t4_b1_c70 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n65 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 176 625 kl5Tree480_t4_b1_n65 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c66 chk_kl5Tree480_t4_b1_c67 chk_kl5Tree480_t4_b1_c68 chk_kl5Tree480_t4_b1_c69 chk_kl5Tree480_t4_b1_c70
private theorem chk_kl5Tree480_t4_b1_c72 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 301 3125 kl5Tree480_t4_b1_c72 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c73 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 926 3125 kl5Tree480_t4_b1_c73 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c74 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1551 3125 kl5Tree480_t4_b1_c74 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c75 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2176 3125 kl5Tree480_t4_b1_c75 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c76 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2801 3125 kl5Tree480_t4_b1_c76 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n71 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 301 625 kl5Tree480_t4_b1_n71 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c72 chk_kl5Tree480_t4_b1_c73 chk_kl5Tree480_t4_b1_c74 chk_kl5Tree480_t4_b1_c75 chk_kl5Tree480_t4_b1_c76
private theorem chk_kl5Tree480_t4_b1_c78 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 426 3125 kl5Tree480_t4_b1_c78 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c79 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1051 3125 kl5Tree480_t4_b1_c79 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c80 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1676 3125 kl5Tree480_t4_b1_c80 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c81 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2301 3125 kl5Tree480_t4_b1_c81 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c82 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2926 3125 kl5Tree480_t4_b1_c82 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n77 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 426 625 kl5Tree480_t4_b1_n77 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c78 chk_kl5Tree480_t4_b1_c79 chk_kl5Tree480_t4_b1_c80 chk_kl5Tree480_t4_b1_c81 chk_kl5Tree480_t4_b1_c82
private theorem chk_kl5Tree480_t4_b1_c84 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 551 3125 kl5Tree480_t4_b1_c84 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c85 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1176 3125 kl5Tree480_t4_b1_c85 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c86 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1801 3125 kl5Tree480_t4_b1_c86 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c87 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2426 3125 kl5Tree480_t4_b1_c87 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c88 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3051 3125 kl5Tree480_t4_b1_c88 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n83 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 551 625 kl5Tree480_t4_b1_n83 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c84 chk_kl5Tree480_t4_b1_c85 chk_kl5Tree480_t4_b1_c86 chk_kl5Tree480_t4_b1_c87 chk_kl5Tree480_t4_b1_c88
private theorem chk_kl5Tree480_t4_b1_n58 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 51 125 kl5Tree480_t4_b1_n58 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_n59 chk_kl5Tree480_t4_b1_n65 chk_kl5Tree480_t4_b1_n71 chk_kl5Tree480_t4_b1_n77 chk_kl5Tree480_t4_b1_n83
private theorem chk_kl5Tree480_t4_b1_c91 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 76 3125 kl5Tree480_t4_b1_c91 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c92 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 701 3125 kl5Tree480_t4_b1_c92 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c93 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1326 3125 kl5Tree480_t4_b1_c93 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c94 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1951 3125 kl5Tree480_t4_b1_c94 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c95 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2576 3125 kl5Tree480_t4_b1_c95 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n90 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 76 625 kl5Tree480_t4_b1_n90 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c91 chk_kl5Tree480_t4_b1_c92 chk_kl5Tree480_t4_b1_c93 chk_kl5Tree480_t4_b1_c94 chk_kl5Tree480_t4_b1_c95
private theorem chk_kl5Tree480_t4_b1_c97 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 201 3125 kl5Tree480_t4_b1_c97 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c98 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 826 3125 kl5Tree480_t4_b1_c98 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c99 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1451 3125 kl5Tree480_t4_b1_c99 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c100 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2076 3125 kl5Tree480_t4_b1_c100 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c101 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2701 3125 kl5Tree480_t4_b1_c101 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n96 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 201 625 kl5Tree480_t4_b1_n96 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c97 chk_kl5Tree480_t4_b1_c98 chk_kl5Tree480_t4_b1_c99 chk_kl5Tree480_t4_b1_c100 chk_kl5Tree480_t4_b1_c101
private theorem chk_kl5Tree480_t4_b1_c103 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 326 3125 kl5Tree480_t4_b1_c103 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c104 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 951 3125 kl5Tree480_t4_b1_c104 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c105 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1576 3125 kl5Tree480_t4_b1_c105 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c106 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2201 3125 kl5Tree480_t4_b1_c106 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c107 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2826 3125 kl5Tree480_t4_b1_c107 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n102 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 326 625 kl5Tree480_t4_b1_n102 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c103 chk_kl5Tree480_t4_b1_c104 chk_kl5Tree480_t4_b1_c105 chk_kl5Tree480_t4_b1_c106 chk_kl5Tree480_t4_b1_c107
private theorem chk_kl5Tree480_t4_b1_c109 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 451 3125 kl5Tree480_t4_b1_c109 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c110 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1076 3125 kl5Tree480_t4_b1_c110 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c111 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1701 3125 kl5Tree480_t4_b1_c111 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c112 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2326 3125 kl5Tree480_t4_b1_c112 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c113 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2951 3125 kl5Tree480_t4_b1_c113 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n108 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 451 625 kl5Tree480_t4_b1_n108 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c109 chk_kl5Tree480_t4_b1_c110 chk_kl5Tree480_t4_b1_c111 chk_kl5Tree480_t4_b1_c112 chk_kl5Tree480_t4_b1_c113
private theorem chk_kl5Tree480_t4_b1_c115 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 576 3125 kl5Tree480_t4_b1_c115 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c116 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1201 3125 kl5Tree480_t4_b1_c116 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c117 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1826 3125 kl5Tree480_t4_b1_c117 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c118 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2451 3125 kl5Tree480_t4_b1_c118 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c119 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3076 3125 kl5Tree480_t4_b1_c119 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n114 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 576 625 kl5Tree480_t4_b1_n114 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c115 chk_kl5Tree480_t4_b1_c116 chk_kl5Tree480_t4_b1_c117 chk_kl5Tree480_t4_b1_c118 chk_kl5Tree480_t4_b1_c119
private theorem chk_kl5Tree480_t4_b1_n89 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 76 125 kl5Tree480_t4_b1_n89 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_n90 chk_kl5Tree480_t4_b1_n96 chk_kl5Tree480_t4_b1_n102 chk_kl5Tree480_t4_b1_n108 chk_kl5Tree480_t4_b1_n114
private theorem chk_kl5Tree480_t4_b1_c122 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 101 3125 kl5Tree480_t4_b1_c122 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c123 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 726 3125 kl5Tree480_t4_b1_c123 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c124 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1351 3125 kl5Tree480_t4_b1_c124 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c125 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1976 3125 kl5Tree480_t4_b1_c125 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c126 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2601 3125 kl5Tree480_t4_b1_c126 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n121 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 101 625 kl5Tree480_t4_b1_n121 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c122 chk_kl5Tree480_t4_b1_c123 chk_kl5Tree480_t4_b1_c124 chk_kl5Tree480_t4_b1_c125 chk_kl5Tree480_t4_b1_c126
private theorem chk_kl5Tree480_t4_b1_c127 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 226 625 kl5Tree480_t4_b1_c127 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c129 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 351 3125 kl5Tree480_t4_b1_c129 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c130 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 976 3125 kl5Tree480_t4_b1_c130 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c131 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1601 3125 kl5Tree480_t4_b1_c131 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c132 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2226 3125 kl5Tree480_t4_b1_c132 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c133 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2851 3125 kl5Tree480_t4_b1_c133 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n128 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 351 625 kl5Tree480_t4_b1_n128 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c129 chk_kl5Tree480_t4_b1_c130 chk_kl5Tree480_t4_b1_c131 chk_kl5Tree480_t4_b1_c132 chk_kl5Tree480_t4_b1_c133
private theorem chk_kl5Tree480_t4_b1_c135 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 476 3125 kl5Tree480_t4_b1_c135 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c136 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1101 3125 kl5Tree480_t4_b1_c136 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c137 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1726 3125 kl5Tree480_t4_b1_c137 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c138 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2351 3125 kl5Tree480_t4_b1_c138 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c139 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2976 3125 kl5Tree480_t4_b1_c139 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n134 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 476 625 kl5Tree480_t4_b1_n134 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c135 chk_kl5Tree480_t4_b1_c136 chk_kl5Tree480_t4_b1_c137 chk_kl5Tree480_t4_b1_c138 chk_kl5Tree480_t4_b1_c139
private theorem chk_kl5Tree480_t4_b1_c141 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 601 3125 kl5Tree480_t4_b1_c141 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c142 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1226 3125 kl5Tree480_t4_b1_c142 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c143 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1851 3125 kl5Tree480_t4_b1_c143 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c144 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2476 3125 kl5Tree480_t4_b1_c144 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c145 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3101 3125 kl5Tree480_t4_b1_c145 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n140 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 601 625 kl5Tree480_t4_b1_n140 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c141 chk_kl5Tree480_t4_b1_c142 chk_kl5Tree480_t4_b1_c143 chk_kl5Tree480_t4_b1_c144 chk_kl5Tree480_t4_b1_c145
private theorem chk_kl5Tree480_t4_b1_n120 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 101 125 kl5Tree480_t4_b1_n120 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_n121 chk_kl5Tree480_t4_b1_c127 chk_kl5Tree480_t4_b1_n128 chk_kl5Tree480_t4_b1_n134 chk_kl5Tree480_t4_b1_n140
private theorem chk_kl5Tree480_t4_b1_n0 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 2 1 25 kl5Tree480_t4_b1_n0 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_n1 chk_kl5Tree480_t4_b1_n27 chk_kl5Tree480_t4_b1_n58 chk_kl5Tree480_t4_b1_n89 chk_kl5Tree480_t4_b1_n120
private theorem chk_kl5Tree480_t4_b1_c149 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 6 3125 kl5Tree480_t4_b1_c149 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c150 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 631 3125 kl5Tree480_t4_b1_c150 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c151 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1256 3125 kl5Tree480_t4_b1_c151 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c152 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1881 3125 kl5Tree480_t4_b1_c152 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c153 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2506 3125 kl5Tree480_t4_b1_c153 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n148 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 6 625 kl5Tree480_t4_b1_n148 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c149 chk_kl5Tree480_t4_b1_c150 chk_kl5Tree480_t4_b1_c151 chk_kl5Tree480_t4_b1_c152 chk_kl5Tree480_t4_b1_c153
private theorem chk_kl5Tree480_t4_b1_c155 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 131 3125 kl5Tree480_t4_b1_c155 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c156 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 756 3125 kl5Tree480_t4_b1_c156 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c157 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1381 3125 kl5Tree480_t4_b1_c157 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c158 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2006 3125 kl5Tree480_t4_b1_c158 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c159 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2631 3125 kl5Tree480_t4_b1_c159 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n154 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 131 625 kl5Tree480_t4_b1_n154 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c155 chk_kl5Tree480_t4_b1_c156 chk_kl5Tree480_t4_b1_c157 chk_kl5Tree480_t4_b1_c158 chk_kl5Tree480_t4_b1_c159
private theorem chk_kl5Tree480_t4_b1_c161 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 256 3125 kl5Tree480_t4_b1_c161 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c162 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 881 3125 kl5Tree480_t4_b1_c162 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c163 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1506 3125 kl5Tree480_t4_b1_c163 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c164 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2131 3125 kl5Tree480_t4_b1_c164 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c165 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2756 3125 kl5Tree480_t4_b1_c165 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n160 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 256 625 kl5Tree480_t4_b1_n160 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c161 chk_kl5Tree480_t4_b1_c162 chk_kl5Tree480_t4_b1_c163 chk_kl5Tree480_t4_b1_c164 chk_kl5Tree480_t4_b1_c165
private theorem chk_kl5Tree480_t4_b1_c167 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 381 3125 kl5Tree480_t4_b1_c167 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c168 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1006 3125 kl5Tree480_t4_b1_c168 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c169 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1631 3125 kl5Tree480_t4_b1_c169 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c170 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2256 3125 kl5Tree480_t4_b1_c170 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c171 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2881 3125 kl5Tree480_t4_b1_c171 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n166 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 381 625 kl5Tree480_t4_b1_n166 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c167 chk_kl5Tree480_t4_b1_c168 chk_kl5Tree480_t4_b1_c169 chk_kl5Tree480_t4_b1_c170 chk_kl5Tree480_t4_b1_c171
private theorem chk_kl5Tree480_t4_b1_c173 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 506 3125 kl5Tree480_t4_b1_c173 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c174 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1131 3125 kl5Tree480_t4_b1_c174 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c175 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1756 3125 kl5Tree480_t4_b1_c175 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c176 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2381 3125 kl5Tree480_t4_b1_c176 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c177 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3006 3125 kl5Tree480_t4_b1_c177 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n172 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 506 625 kl5Tree480_t4_b1_n172 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c173 chk_kl5Tree480_t4_b1_c174 chk_kl5Tree480_t4_b1_c175 chk_kl5Tree480_t4_b1_c176 chk_kl5Tree480_t4_b1_c177
private theorem chk_kl5Tree480_t4_b1_n147 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 6 125 kl5Tree480_t4_b1_n147 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_n148 chk_kl5Tree480_t4_b1_n154 chk_kl5Tree480_t4_b1_n160 chk_kl5Tree480_t4_b1_n166 chk_kl5Tree480_t4_b1_n172
private theorem chk_kl5Tree480_t4_b1_c180 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 31 3125 kl5Tree480_t4_b1_c180 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c181 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 656 3125 kl5Tree480_t4_b1_c181 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c182 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1281 3125 kl5Tree480_t4_b1_c182 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c183 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1906 3125 kl5Tree480_t4_b1_c183 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c184 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2531 3125 kl5Tree480_t4_b1_c184 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n179 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 31 625 kl5Tree480_t4_b1_n179 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c180 chk_kl5Tree480_t4_b1_c181 chk_kl5Tree480_t4_b1_c182 chk_kl5Tree480_t4_b1_c183 chk_kl5Tree480_t4_b1_c184
private theorem chk_kl5Tree480_t4_b1_c186 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 156 3125 kl5Tree480_t4_b1_c186 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c187 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 781 3125 kl5Tree480_t4_b1_c187 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c188 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1406 3125 kl5Tree480_t4_b1_c188 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c189 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2031 3125 kl5Tree480_t4_b1_c189 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c190 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2656 3125 kl5Tree480_t4_b1_c190 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n185 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 156 625 kl5Tree480_t4_b1_n185 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c186 chk_kl5Tree480_t4_b1_c187 chk_kl5Tree480_t4_b1_c188 chk_kl5Tree480_t4_b1_c189 chk_kl5Tree480_t4_b1_c190
private theorem chk_kl5Tree480_t4_b1_c192 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 281 3125 kl5Tree480_t4_b1_c192 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c193 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 906 3125 kl5Tree480_t4_b1_c193 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c194 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1531 3125 kl5Tree480_t4_b1_c194 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c195 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2156 3125 kl5Tree480_t4_b1_c195 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c196 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2781 3125 kl5Tree480_t4_b1_c196 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n191 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 281 625 kl5Tree480_t4_b1_n191 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c192 chk_kl5Tree480_t4_b1_c193 chk_kl5Tree480_t4_b1_c194 chk_kl5Tree480_t4_b1_c195 chk_kl5Tree480_t4_b1_c196
private theorem chk_kl5Tree480_t4_b1_c198 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 406 3125 kl5Tree480_t4_b1_c198 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c199 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1031 3125 kl5Tree480_t4_b1_c199 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c200 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1656 3125 kl5Tree480_t4_b1_c200 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c201 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2281 3125 kl5Tree480_t4_b1_c201 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c202 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2906 3125 kl5Tree480_t4_b1_c202 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n197 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 406 625 kl5Tree480_t4_b1_n197 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c198 chk_kl5Tree480_t4_b1_c199 chk_kl5Tree480_t4_b1_c200 chk_kl5Tree480_t4_b1_c201 chk_kl5Tree480_t4_b1_c202
private theorem chk_kl5Tree480_t4_b1_c204 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 531 3125 kl5Tree480_t4_b1_c204 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c205 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1156 3125 kl5Tree480_t4_b1_c205 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c206 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1781 3125 kl5Tree480_t4_b1_c206 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c207 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2406 3125 kl5Tree480_t4_b1_c207 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c208 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3031 3125 kl5Tree480_t4_b1_c208 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n203 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 531 625 kl5Tree480_t4_b1_n203 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c204 chk_kl5Tree480_t4_b1_c205 chk_kl5Tree480_t4_b1_c206 chk_kl5Tree480_t4_b1_c207 chk_kl5Tree480_t4_b1_c208
private theorem chk_kl5Tree480_t4_b1_n178 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 31 125 kl5Tree480_t4_b1_n178 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_n179 chk_kl5Tree480_t4_b1_n185 chk_kl5Tree480_t4_b1_n191 chk_kl5Tree480_t4_b1_n197 chk_kl5Tree480_t4_b1_n203
private theorem chk_kl5Tree480_t4_b1_c211 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 56 3125 kl5Tree480_t4_b1_c211 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c212 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 681 3125 kl5Tree480_t4_b1_c212 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c213 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1306 3125 kl5Tree480_t4_b1_c213 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c214 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1931 3125 kl5Tree480_t4_b1_c214 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c215 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2556 3125 kl5Tree480_t4_b1_c215 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n210 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 56 625 kl5Tree480_t4_b1_n210 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c211 chk_kl5Tree480_t4_b1_c212 chk_kl5Tree480_t4_b1_c213 chk_kl5Tree480_t4_b1_c214 chk_kl5Tree480_t4_b1_c215
private theorem chk_kl5Tree480_t4_b1_c217 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 181 3125 kl5Tree480_t4_b1_c217 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c218 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 806 3125 kl5Tree480_t4_b1_c218 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c219 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1431 3125 kl5Tree480_t4_b1_c219 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c220 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2056 3125 kl5Tree480_t4_b1_c220 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c221 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2681 3125 kl5Tree480_t4_b1_c221 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n216 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 181 625 kl5Tree480_t4_b1_n216 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c217 chk_kl5Tree480_t4_b1_c218 chk_kl5Tree480_t4_b1_c219 chk_kl5Tree480_t4_b1_c220 chk_kl5Tree480_t4_b1_c221
private theorem chk_kl5Tree480_t4_b1_c223 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 306 3125 kl5Tree480_t4_b1_c223 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c224 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 931 3125 kl5Tree480_t4_b1_c224 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c225 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1556 3125 kl5Tree480_t4_b1_c225 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c226 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2181 3125 kl5Tree480_t4_b1_c226 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c227 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2806 3125 kl5Tree480_t4_b1_c227 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n222 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 306 625 kl5Tree480_t4_b1_n222 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c223 chk_kl5Tree480_t4_b1_c224 chk_kl5Tree480_t4_b1_c225 chk_kl5Tree480_t4_b1_c226 chk_kl5Tree480_t4_b1_c227
private theorem chk_kl5Tree480_t4_b1_c228 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 431 625 kl5Tree480_t4_b1_c228 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c230 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 556 3125 kl5Tree480_t4_b1_c230 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c231 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1181 3125 kl5Tree480_t4_b1_c231 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c232 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1806 3125 kl5Tree480_t4_b1_c232 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c233 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2431 3125 kl5Tree480_t4_b1_c233 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c234 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3056 3125 kl5Tree480_t4_b1_c234 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n229 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 556 625 kl5Tree480_t4_b1_n229 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c230 chk_kl5Tree480_t4_b1_c231 chk_kl5Tree480_t4_b1_c232 chk_kl5Tree480_t4_b1_c233 chk_kl5Tree480_t4_b1_c234
private theorem chk_kl5Tree480_t4_b1_n209 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 56 125 kl5Tree480_t4_b1_n209 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_n210 chk_kl5Tree480_t4_b1_n216 chk_kl5Tree480_t4_b1_n222 chk_kl5Tree480_t4_b1_c228 chk_kl5Tree480_t4_b1_n229
private theorem chk_kl5Tree480_t4_b1_c237 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 81 3125 kl5Tree480_t4_b1_c237 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c238 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 706 3125 kl5Tree480_t4_b1_c238 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c239 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1331 3125 kl5Tree480_t4_b1_c239 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c240 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1956 3125 kl5Tree480_t4_b1_c240 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c241 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2581 3125 kl5Tree480_t4_b1_c241 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n236 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 81 625 kl5Tree480_t4_b1_n236 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c237 chk_kl5Tree480_t4_b1_c238 chk_kl5Tree480_t4_b1_c239 chk_kl5Tree480_t4_b1_c240 chk_kl5Tree480_t4_b1_c241
private theorem chk_kl5Tree480_t4_b1_c243 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 206 3125 kl5Tree480_t4_b1_c243 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c244 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 831 3125 kl5Tree480_t4_b1_c244 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c245 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1456 3125 kl5Tree480_t4_b1_c245 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c246 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2081 3125 kl5Tree480_t4_b1_c246 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c247 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2706 3125 kl5Tree480_t4_b1_c247 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n242 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 206 625 kl5Tree480_t4_b1_n242 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c243 chk_kl5Tree480_t4_b1_c244 chk_kl5Tree480_t4_b1_c245 chk_kl5Tree480_t4_b1_c246 chk_kl5Tree480_t4_b1_c247
private theorem chk_kl5Tree480_t4_b1_c249 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 331 3125 kl5Tree480_t4_b1_c249 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c250 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 956 3125 kl5Tree480_t4_b1_c250 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c251 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1581 3125 kl5Tree480_t4_b1_c251 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c252 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2206 3125 kl5Tree480_t4_b1_c252 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c253 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2831 3125 kl5Tree480_t4_b1_c253 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n248 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 331 625 kl5Tree480_t4_b1_n248 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c249 chk_kl5Tree480_t4_b1_c250 chk_kl5Tree480_t4_b1_c251 chk_kl5Tree480_t4_b1_c252 chk_kl5Tree480_t4_b1_c253
private theorem chk_kl5Tree480_t4_b1_c255 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 456 3125 kl5Tree480_t4_b1_c255 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c256 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1081 3125 kl5Tree480_t4_b1_c256 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c257 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1706 3125 kl5Tree480_t4_b1_c257 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c258 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2331 3125 kl5Tree480_t4_b1_c258 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c259 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2956 3125 kl5Tree480_t4_b1_c259 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n254 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 456 625 kl5Tree480_t4_b1_n254 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c255 chk_kl5Tree480_t4_b1_c256 chk_kl5Tree480_t4_b1_c257 chk_kl5Tree480_t4_b1_c258 chk_kl5Tree480_t4_b1_c259
private theorem chk_kl5Tree480_t4_b1_c261 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 581 3125 kl5Tree480_t4_b1_c261 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c262 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1206 3125 kl5Tree480_t4_b1_c262 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c263 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1831 3125 kl5Tree480_t4_b1_c263 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c264 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2456 3125 kl5Tree480_t4_b1_c264 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c265 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3081 3125 kl5Tree480_t4_b1_c265 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n260 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 581 625 kl5Tree480_t4_b1_n260 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c261 chk_kl5Tree480_t4_b1_c262 chk_kl5Tree480_t4_b1_c263 chk_kl5Tree480_t4_b1_c264 chk_kl5Tree480_t4_b1_c265
private theorem chk_kl5Tree480_t4_b1_n235 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 81 125 kl5Tree480_t4_b1_n235 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_n236 chk_kl5Tree480_t4_b1_n242 chk_kl5Tree480_t4_b1_n248 chk_kl5Tree480_t4_b1_n254 chk_kl5Tree480_t4_b1_n260
private theorem chk_kl5Tree480_t4_b1_c268 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 106 3125 kl5Tree480_t4_b1_c268 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c269 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 731 3125 kl5Tree480_t4_b1_c269 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c270 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1356 3125 kl5Tree480_t4_b1_c270 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c271 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1981 3125 kl5Tree480_t4_b1_c271 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c272 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2606 3125 kl5Tree480_t4_b1_c272 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n267 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 106 625 kl5Tree480_t4_b1_n267 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c268 chk_kl5Tree480_t4_b1_c269 chk_kl5Tree480_t4_b1_c270 chk_kl5Tree480_t4_b1_c271 chk_kl5Tree480_t4_b1_c272
private theorem chk_kl5Tree480_t4_b1_c274 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 231 3125 kl5Tree480_t4_b1_c274 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c275 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 856 3125 kl5Tree480_t4_b1_c275 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c276 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1481 3125 kl5Tree480_t4_b1_c276 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c277 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2106 3125 kl5Tree480_t4_b1_c277 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c278 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2731 3125 kl5Tree480_t4_b1_c278 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n273 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 231 625 kl5Tree480_t4_b1_n273 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c274 chk_kl5Tree480_t4_b1_c275 chk_kl5Tree480_t4_b1_c276 chk_kl5Tree480_t4_b1_c277 chk_kl5Tree480_t4_b1_c278
private theorem chk_kl5Tree480_t4_b1_c280 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 356 3125 kl5Tree480_t4_b1_c280 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c281 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 981 3125 kl5Tree480_t4_b1_c281 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c282 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1606 3125 kl5Tree480_t4_b1_c282 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c283 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2231 3125 kl5Tree480_t4_b1_c283 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c284 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2856 3125 kl5Tree480_t4_b1_c284 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n279 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 356 625 kl5Tree480_t4_b1_n279 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c280 chk_kl5Tree480_t4_b1_c281 chk_kl5Tree480_t4_b1_c282 chk_kl5Tree480_t4_b1_c283 chk_kl5Tree480_t4_b1_c284
private theorem chk_kl5Tree480_t4_b1_c286 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 481 3125 kl5Tree480_t4_b1_c286 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c287 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1106 3125 kl5Tree480_t4_b1_c287 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c288 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1731 3125 kl5Tree480_t4_b1_c288 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c289 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2356 3125 kl5Tree480_t4_b1_c289 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c290 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2981 3125 kl5Tree480_t4_b1_c290 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n285 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 481 625 kl5Tree480_t4_b1_n285 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c286 chk_kl5Tree480_t4_b1_c287 chk_kl5Tree480_t4_b1_c288 chk_kl5Tree480_t4_b1_c289 chk_kl5Tree480_t4_b1_c290
private theorem chk_kl5Tree480_t4_b1_c292 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 606 3125 kl5Tree480_t4_b1_c292 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c293 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1231 3125 kl5Tree480_t4_b1_c293 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c294 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1856 3125 kl5Tree480_t4_b1_c294 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c295 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2481 3125 kl5Tree480_t4_b1_c295 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c296 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3106 3125 kl5Tree480_t4_b1_c296 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n291 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 606 625 kl5Tree480_t4_b1_n291 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c292 chk_kl5Tree480_t4_b1_c293 chk_kl5Tree480_t4_b1_c294 chk_kl5Tree480_t4_b1_c295 chk_kl5Tree480_t4_b1_c296
private theorem chk_kl5Tree480_t4_b1_n266 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 106 125 kl5Tree480_t4_b1_n266 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_n267 chk_kl5Tree480_t4_b1_n273 chk_kl5Tree480_t4_b1_n279 chk_kl5Tree480_t4_b1_n285 chk_kl5Tree480_t4_b1_n291
private theorem chk_kl5Tree480_t4_b1_n146 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 2 6 25 kl5Tree480_t4_b1_n146 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_n147 chk_kl5Tree480_t4_b1_n178 chk_kl5Tree480_t4_b1_n209 chk_kl5Tree480_t4_b1_n235 chk_kl5Tree480_t4_b1_n266
private theorem chk_kl5Tree480_t4_b1_c300 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 11 3125 kl5Tree480_t4_b1_c300 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c301 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 636 3125 kl5Tree480_t4_b1_c301 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c302 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1261 3125 kl5Tree480_t4_b1_c302 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c303 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1886 3125 kl5Tree480_t4_b1_c303 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c304 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2511 3125 kl5Tree480_t4_b1_c304 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n299 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 11 625 kl5Tree480_t4_b1_n299 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c300 chk_kl5Tree480_t4_b1_c301 chk_kl5Tree480_t4_b1_c302 chk_kl5Tree480_t4_b1_c303 chk_kl5Tree480_t4_b1_c304
private theorem chk_kl5Tree480_t4_b1_c306 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 136 3125 kl5Tree480_t4_b1_c306 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c307 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 761 3125 kl5Tree480_t4_b1_c307 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c308 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1386 3125 kl5Tree480_t4_b1_c308 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c309 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2011 3125 kl5Tree480_t4_b1_c309 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c310 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2636 3125 kl5Tree480_t4_b1_c310 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n305 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 136 625 kl5Tree480_t4_b1_n305 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c306 chk_kl5Tree480_t4_b1_c307 chk_kl5Tree480_t4_b1_c308 chk_kl5Tree480_t4_b1_c309 chk_kl5Tree480_t4_b1_c310
private theorem chk_kl5Tree480_t4_b1_c312 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 261 3125 kl5Tree480_t4_b1_c312 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c313 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 886 3125 kl5Tree480_t4_b1_c313 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c314 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1511 3125 kl5Tree480_t4_b1_c314 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c315 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2136 3125 kl5Tree480_t4_b1_c315 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c316 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2761 3125 kl5Tree480_t4_b1_c316 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n311 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 261 625 kl5Tree480_t4_b1_n311 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c312 chk_kl5Tree480_t4_b1_c313 chk_kl5Tree480_t4_b1_c314 chk_kl5Tree480_t4_b1_c315 chk_kl5Tree480_t4_b1_c316
private theorem chk_kl5Tree480_t4_b1_c318 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 386 3125 kl5Tree480_t4_b1_c318 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c319 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1011 3125 kl5Tree480_t4_b1_c319 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c320 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1636 3125 kl5Tree480_t4_b1_c320 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c321 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2261 3125 kl5Tree480_t4_b1_c321 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c322 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2886 3125 kl5Tree480_t4_b1_c322 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n317 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 386 625 kl5Tree480_t4_b1_n317 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c318 chk_kl5Tree480_t4_b1_c319 chk_kl5Tree480_t4_b1_c320 chk_kl5Tree480_t4_b1_c321 chk_kl5Tree480_t4_b1_c322
private theorem chk_kl5Tree480_t4_b1_c324 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 511 3125 kl5Tree480_t4_b1_c324 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c325 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1136 3125 kl5Tree480_t4_b1_c325 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c326 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1761 3125 kl5Tree480_t4_b1_c326 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c327 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2386 3125 kl5Tree480_t4_b1_c327 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c328 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3011 3125 kl5Tree480_t4_b1_c328 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n323 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 511 625 kl5Tree480_t4_b1_n323 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c324 chk_kl5Tree480_t4_b1_c325 chk_kl5Tree480_t4_b1_c326 chk_kl5Tree480_t4_b1_c327 chk_kl5Tree480_t4_b1_c328
private theorem chk_kl5Tree480_t4_b1_n298 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 11 125 kl5Tree480_t4_b1_n298 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_n299 chk_kl5Tree480_t4_b1_n305 chk_kl5Tree480_t4_b1_n311 chk_kl5Tree480_t4_b1_n317 chk_kl5Tree480_t4_b1_n323
private theorem chk_kl5Tree480_t4_b1_c331 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 36 3125 kl5Tree480_t4_b1_c331 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c332 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 661 3125 kl5Tree480_t4_b1_c332 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c333 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1286 3125 kl5Tree480_t4_b1_c333 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c334 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1911 3125 kl5Tree480_t4_b1_c334 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c335 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2536 3125 kl5Tree480_t4_b1_c335 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n330 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 36 625 kl5Tree480_t4_b1_n330 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c331 chk_kl5Tree480_t4_b1_c332 chk_kl5Tree480_t4_b1_c333 chk_kl5Tree480_t4_b1_c334 chk_kl5Tree480_t4_b1_c335
private theorem chk_kl5Tree480_t4_b1_c337 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 161 3125 kl5Tree480_t4_b1_c337 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c338 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 786 3125 kl5Tree480_t4_b1_c338 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c339 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1411 3125 kl5Tree480_t4_b1_c339 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c340 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2036 3125 kl5Tree480_t4_b1_c340 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c341 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2661 3125 kl5Tree480_t4_b1_c341 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n336 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 161 625 kl5Tree480_t4_b1_n336 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c337 chk_kl5Tree480_t4_b1_c338 chk_kl5Tree480_t4_b1_c339 chk_kl5Tree480_t4_b1_c340 chk_kl5Tree480_t4_b1_c341
private theorem chk_kl5Tree480_t4_b1_c342 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 286 625 kl5Tree480_t4_b1_c342 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c344 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 411 3125 kl5Tree480_t4_b1_c344 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c345 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1036 3125 kl5Tree480_t4_b1_c345 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c346 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1661 3125 kl5Tree480_t4_b1_c346 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c347 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2286 3125 kl5Tree480_t4_b1_c347 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c348 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2911 3125 kl5Tree480_t4_b1_c348 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n343 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 411 625 kl5Tree480_t4_b1_n343 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c344 chk_kl5Tree480_t4_b1_c345 chk_kl5Tree480_t4_b1_c346 chk_kl5Tree480_t4_b1_c347 chk_kl5Tree480_t4_b1_c348
private theorem chk_kl5Tree480_t4_b1_c350 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 536 3125 kl5Tree480_t4_b1_c350 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c351 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1161 3125 kl5Tree480_t4_b1_c351 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c352 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1786 3125 kl5Tree480_t4_b1_c352 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c353 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2411 3125 kl5Tree480_t4_b1_c353 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c354 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3036 3125 kl5Tree480_t4_b1_c354 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n349 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 536 625 kl5Tree480_t4_b1_n349 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c350 chk_kl5Tree480_t4_b1_c351 chk_kl5Tree480_t4_b1_c352 chk_kl5Tree480_t4_b1_c353 chk_kl5Tree480_t4_b1_c354
private theorem chk_kl5Tree480_t4_b1_n329 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 36 125 kl5Tree480_t4_b1_n329 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_n330 chk_kl5Tree480_t4_b1_n336 chk_kl5Tree480_t4_b1_c342 chk_kl5Tree480_t4_b1_n343 chk_kl5Tree480_t4_b1_n349
private theorem chk_kl5Tree480_t4_b1_c357 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 61 3125 kl5Tree480_t4_b1_c357 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c358 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 686 3125 kl5Tree480_t4_b1_c358 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c359 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1311 3125 kl5Tree480_t4_b1_c359 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c360 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1936 3125 kl5Tree480_t4_b1_c360 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c361 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2561 3125 kl5Tree480_t4_b1_c361 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n356 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 61 625 kl5Tree480_t4_b1_n356 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c357 chk_kl5Tree480_t4_b1_c358 chk_kl5Tree480_t4_b1_c359 chk_kl5Tree480_t4_b1_c360 chk_kl5Tree480_t4_b1_c361
private theorem chk_kl5Tree480_t4_b1_c363 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 186 3125 kl5Tree480_t4_b1_c363 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c364 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 811 3125 kl5Tree480_t4_b1_c364 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c365 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1436 3125 kl5Tree480_t4_b1_c365 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c366 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2061 3125 kl5Tree480_t4_b1_c366 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c367 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2686 3125 kl5Tree480_t4_b1_c367 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n362 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 186 625 kl5Tree480_t4_b1_n362 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c363 chk_kl5Tree480_t4_b1_c364 chk_kl5Tree480_t4_b1_c365 chk_kl5Tree480_t4_b1_c366 chk_kl5Tree480_t4_b1_c367
private theorem chk_kl5Tree480_t4_b1_c369 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 311 3125 kl5Tree480_t4_b1_c369 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c370 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 936 3125 kl5Tree480_t4_b1_c370 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c371 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1561 3125 kl5Tree480_t4_b1_c371 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c372 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2186 3125 kl5Tree480_t4_b1_c372 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c373 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2811 3125 kl5Tree480_t4_b1_c373 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n368 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 311 625 kl5Tree480_t4_b1_n368 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c369 chk_kl5Tree480_t4_b1_c370 chk_kl5Tree480_t4_b1_c371 chk_kl5Tree480_t4_b1_c372 chk_kl5Tree480_t4_b1_c373
private theorem chk_kl5Tree480_t4_b1_c375 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 436 3125 kl5Tree480_t4_b1_c375 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c376 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1061 3125 kl5Tree480_t4_b1_c376 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c377 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1686 3125 kl5Tree480_t4_b1_c377 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c378 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2311 3125 kl5Tree480_t4_b1_c378 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c379 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2936 3125 kl5Tree480_t4_b1_c379 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n374 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 436 625 kl5Tree480_t4_b1_n374 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c375 chk_kl5Tree480_t4_b1_c376 chk_kl5Tree480_t4_b1_c377 chk_kl5Tree480_t4_b1_c378 chk_kl5Tree480_t4_b1_c379
private theorem chk_kl5Tree480_t4_b1_c381 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 561 3125 kl5Tree480_t4_b1_c381 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c382 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1186 3125 kl5Tree480_t4_b1_c382 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c383 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1811 3125 kl5Tree480_t4_b1_c383 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c384 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2436 3125 kl5Tree480_t4_b1_c384 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c385 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3061 3125 kl5Tree480_t4_b1_c385 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n380 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 561 625 kl5Tree480_t4_b1_n380 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c381 chk_kl5Tree480_t4_b1_c382 chk_kl5Tree480_t4_b1_c383 chk_kl5Tree480_t4_b1_c384 chk_kl5Tree480_t4_b1_c385
private theorem chk_kl5Tree480_t4_b1_n355 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 61 125 kl5Tree480_t4_b1_n355 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_n356 chk_kl5Tree480_t4_b1_n362 chk_kl5Tree480_t4_b1_n368 chk_kl5Tree480_t4_b1_n374 chk_kl5Tree480_t4_b1_n380
private theorem chk_kl5Tree480_t4_b1_c388 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 86 3125 kl5Tree480_t4_b1_c388 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c389 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 711 3125 kl5Tree480_t4_b1_c389 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c390 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1336 3125 kl5Tree480_t4_b1_c390 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c391 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1961 3125 kl5Tree480_t4_b1_c391 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c392 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2586 3125 kl5Tree480_t4_b1_c392 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n387 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 86 625 kl5Tree480_t4_b1_n387 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c388 chk_kl5Tree480_t4_b1_c389 chk_kl5Tree480_t4_b1_c390 chk_kl5Tree480_t4_b1_c391 chk_kl5Tree480_t4_b1_c392
private theorem chk_kl5Tree480_t4_b1_c394 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 211 3125 kl5Tree480_t4_b1_c394 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c395 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 836 3125 kl5Tree480_t4_b1_c395 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c396 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1461 3125 kl5Tree480_t4_b1_c396 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c397 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2086 3125 kl5Tree480_t4_b1_c397 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c398 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2711 3125 kl5Tree480_t4_b1_c398 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n393 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 211 625 kl5Tree480_t4_b1_n393 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c394 chk_kl5Tree480_t4_b1_c395 chk_kl5Tree480_t4_b1_c396 chk_kl5Tree480_t4_b1_c397 chk_kl5Tree480_t4_b1_c398
private theorem chk_kl5Tree480_t4_b1_c400 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 336 3125 kl5Tree480_t4_b1_c400 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c401 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 961 3125 kl5Tree480_t4_b1_c401 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c402 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1586 3125 kl5Tree480_t4_b1_c402 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c403 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2211 3125 kl5Tree480_t4_b1_c403 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c404 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2836 3125 kl5Tree480_t4_b1_c404 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n399 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 336 625 kl5Tree480_t4_b1_n399 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c400 chk_kl5Tree480_t4_b1_c401 chk_kl5Tree480_t4_b1_c402 chk_kl5Tree480_t4_b1_c403 chk_kl5Tree480_t4_b1_c404
private theorem chk_kl5Tree480_t4_b1_c406 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 461 3125 kl5Tree480_t4_b1_c406 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c407 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1086 3125 kl5Tree480_t4_b1_c407 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c408 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1711 3125 kl5Tree480_t4_b1_c408 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c409 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2336 3125 kl5Tree480_t4_b1_c409 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c410 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2961 3125 kl5Tree480_t4_b1_c410 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n405 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 461 625 kl5Tree480_t4_b1_n405 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c406 chk_kl5Tree480_t4_b1_c407 chk_kl5Tree480_t4_b1_c408 chk_kl5Tree480_t4_b1_c409 chk_kl5Tree480_t4_b1_c410
private theorem chk_kl5Tree480_t4_b1_c412 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 586 3125 kl5Tree480_t4_b1_c412 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c413 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1211 3125 kl5Tree480_t4_b1_c413 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c414 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1836 3125 kl5Tree480_t4_b1_c414 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c415 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2461 3125 kl5Tree480_t4_b1_c415 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c416 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3086 3125 kl5Tree480_t4_b1_c416 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n411 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 586 625 kl5Tree480_t4_b1_n411 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c412 chk_kl5Tree480_t4_b1_c413 chk_kl5Tree480_t4_b1_c414 chk_kl5Tree480_t4_b1_c415 chk_kl5Tree480_t4_b1_c416
private theorem chk_kl5Tree480_t4_b1_n386 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 86 125 kl5Tree480_t4_b1_n386 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_n387 chk_kl5Tree480_t4_b1_n393 chk_kl5Tree480_t4_b1_n399 chk_kl5Tree480_t4_b1_n405 chk_kl5Tree480_t4_b1_n411
private theorem chk_kl5Tree480_t4_b1_c419 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 111 3125 kl5Tree480_t4_b1_c419 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c420 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 736 3125 kl5Tree480_t4_b1_c420 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c421 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1361 3125 kl5Tree480_t4_b1_c421 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c422 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1986 3125 kl5Tree480_t4_b1_c422 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c423 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2611 3125 kl5Tree480_t4_b1_c423 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n418 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 111 625 kl5Tree480_t4_b1_n418 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c419 chk_kl5Tree480_t4_b1_c420 chk_kl5Tree480_t4_b1_c421 chk_kl5Tree480_t4_b1_c422 chk_kl5Tree480_t4_b1_c423
private theorem chk_kl5Tree480_t4_b1_c425 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 236 3125 kl5Tree480_t4_b1_c425 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c426 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 861 3125 kl5Tree480_t4_b1_c426 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c427 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1486 3125 kl5Tree480_t4_b1_c427 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c428 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2111 3125 kl5Tree480_t4_b1_c428 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c429 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2736 3125 kl5Tree480_t4_b1_c429 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n424 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 236 625 kl5Tree480_t4_b1_n424 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c425 chk_kl5Tree480_t4_b1_c426 chk_kl5Tree480_t4_b1_c427 chk_kl5Tree480_t4_b1_c428 chk_kl5Tree480_t4_b1_c429
private theorem chk_kl5Tree480_t4_b1_c431 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 361 3125 kl5Tree480_t4_b1_c431 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c432 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 986 3125 kl5Tree480_t4_b1_c432 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c433 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1611 3125 kl5Tree480_t4_b1_c433 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c434 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2236 3125 kl5Tree480_t4_b1_c434 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c435 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2861 3125 kl5Tree480_t4_b1_c435 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n430 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 361 625 kl5Tree480_t4_b1_n430 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c431 chk_kl5Tree480_t4_b1_c432 chk_kl5Tree480_t4_b1_c433 chk_kl5Tree480_t4_b1_c434 chk_kl5Tree480_t4_b1_c435
private theorem chk_kl5Tree480_t4_b1_c437 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 486 3125 kl5Tree480_t4_b1_c437 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c438 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1111 3125 kl5Tree480_t4_b1_c438 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c439 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1736 3125 kl5Tree480_t4_b1_c439 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c440 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2361 3125 kl5Tree480_t4_b1_c440 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c441 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2986 3125 kl5Tree480_t4_b1_c441 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n436 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 486 625 kl5Tree480_t4_b1_n436 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c437 chk_kl5Tree480_t4_b1_c438 chk_kl5Tree480_t4_b1_c439 chk_kl5Tree480_t4_b1_c440 chk_kl5Tree480_t4_b1_c441
private theorem chk_kl5Tree480_t4_b1_c443 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 611 3125 kl5Tree480_t4_b1_c443 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c444 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1236 3125 kl5Tree480_t4_b1_c444 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c445 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1861 3125 kl5Tree480_t4_b1_c445 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c446 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2486 3125 kl5Tree480_t4_b1_c446 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c447 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3111 3125 kl5Tree480_t4_b1_c447 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n442 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 611 625 kl5Tree480_t4_b1_n442 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c443 chk_kl5Tree480_t4_b1_c444 chk_kl5Tree480_t4_b1_c445 chk_kl5Tree480_t4_b1_c446 chk_kl5Tree480_t4_b1_c447
private theorem chk_kl5Tree480_t4_b1_n417 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 111 125 kl5Tree480_t4_b1_n417 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_n418 chk_kl5Tree480_t4_b1_n424 chk_kl5Tree480_t4_b1_n430 chk_kl5Tree480_t4_b1_n436 chk_kl5Tree480_t4_b1_n442
private theorem chk_kl5Tree480_t4_b1_n297 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 2 11 25 kl5Tree480_t4_b1_n297 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_n298 chk_kl5Tree480_t4_b1_n329 chk_kl5Tree480_t4_b1_n355 chk_kl5Tree480_t4_b1_n386 chk_kl5Tree480_t4_b1_n417
private theorem chk_kl5Tree480_t4_b1_c451 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 16 3125 kl5Tree480_t4_b1_c451 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c452 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 641 3125 kl5Tree480_t4_b1_c452 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c453 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1266 3125 kl5Tree480_t4_b1_c453 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c454 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1891 3125 kl5Tree480_t4_b1_c454 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c455 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2516 3125 kl5Tree480_t4_b1_c455 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n450 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 16 625 kl5Tree480_t4_b1_n450 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c451 chk_kl5Tree480_t4_b1_c452 chk_kl5Tree480_t4_b1_c453 chk_kl5Tree480_t4_b1_c454 chk_kl5Tree480_t4_b1_c455
private theorem chk_kl5Tree480_t4_b1_c457 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 141 3125 kl5Tree480_t4_b1_c457 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c458 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 766 3125 kl5Tree480_t4_b1_c458 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c459 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1391 3125 kl5Tree480_t4_b1_c459 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c460 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2016 3125 kl5Tree480_t4_b1_c460 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c461 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2641 3125 kl5Tree480_t4_b1_c461 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n456 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 141 625 kl5Tree480_t4_b1_n456 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c457 chk_kl5Tree480_t4_b1_c458 chk_kl5Tree480_t4_b1_c459 chk_kl5Tree480_t4_b1_c460 chk_kl5Tree480_t4_b1_c461
private theorem chk_kl5Tree480_t4_b1_c463 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 266 3125 kl5Tree480_t4_b1_c463 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c464 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 891 3125 kl5Tree480_t4_b1_c464 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c465 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1516 3125 kl5Tree480_t4_b1_c465 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c466 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2141 3125 kl5Tree480_t4_b1_c466 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c467 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2766 3125 kl5Tree480_t4_b1_c467 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n462 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 266 625 kl5Tree480_t4_b1_n462 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c463 chk_kl5Tree480_t4_b1_c464 chk_kl5Tree480_t4_b1_c465 chk_kl5Tree480_t4_b1_c466 chk_kl5Tree480_t4_b1_c467
private theorem chk_kl5Tree480_t4_b1_c469 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 391 3125 kl5Tree480_t4_b1_c469 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c470 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1016 3125 kl5Tree480_t4_b1_c470 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c471 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1641 3125 kl5Tree480_t4_b1_c471 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c472 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2266 3125 kl5Tree480_t4_b1_c472 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c473 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2891 3125 kl5Tree480_t4_b1_c473 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n468 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 391 625 kl5Tree480_t4_b1_n468 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c469 chk_kl5Tree480_t4_b1_c470 chk_kl5Tree480_t4_b1_c471 chk_kl5Tree480_t4_b1_c472 chk_kl5Tree480_t4_b1_c473
private theorem chk_kl5Tree480_t4_b1_c475 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 516 3125 kl5Tree480_t4_b1_c475 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c476 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1141 3125 kl5Tree480_t4_b1_c476 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c477 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1766 3125 kl5Tree480_t4_b1_c477 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c478 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2391 3125 kl5Tree480_t4_b1_c478 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c479 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3016 3125 kl5Tree480_t4_b1_c479 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n474 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 516 625 kl5Tree480_t4_b1_n474 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c475 chk_kl5Tree480_t4_b1_c476 chk_kl5Tree480_t4_b1_c477 chk_kl5Tree480_t4_b1_c478 chk_kl5Tree480_t4_b1_c479
private theorem chk_kl5Tree480_t4_b1_n449 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 16 125 kl5Tree480_t4_b1_n449 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_n450 chk_kl5Tree480_t4_b1_n456 chk_kl5Tree480_t4_b1_n462 chk_kl5Tree480_t4_b1_n468 chk_kl5Tree480_t4_b1_n474
private theorem chk_kl5Tree480_t4_b1_c482 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 41 3125 kl5Tree480_t4_b1_c482 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c483 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 666 3125 kl5Tree480_t4_b1_c483 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c484 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1291 3125 kl5Tree480_t4_b1_c484 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c485 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1916 3125 kl5Tree480_t4_b1_c485 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c486 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2541 3125 kl5Tree480_t4_b1_c486 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n481 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 41 625 kl5Tree480_t4_b1_n481 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c482 chk_kl5Tree480_t4_b1_c483 chk_kl5Tree480_t4_b1_c484 chk_kl5Tree480_t4_b1_c485 chk_kl5Tree480_t4_b1_c486
private theorem chk_kl5Tree480_t4_b1_c488 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 166 3125 kl5Tree480_t4_b1_c488 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c489 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 791 3125 kl5Tree480_t4_b1_c489 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c490 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1416 3125 kl5Tree480_t4_b1_c490 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c491 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2041 3125 kl5Tree480_t4_b1_c491 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c492 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2666 3125 kl5Tree480_t4_b1_c492 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n487 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 166 625 kl5Tree480_t4_b1_n487 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c488 chk_kl5Tree480_t4_b1_c489 chk_kl5Tree480_t4_b1_c490 chk_kl5Tree480_t4_b1_c491 chk_kl5Tree480_t4_b1_c492
private theorem chk_kl5Tree480_t4_b1_c494 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 291 3125 kl5Tree480_t4_b1_c494 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c495 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 916 3125 kl5Tree480_t4_b1_c495 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c496 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1541 3125 kl5Tree480_t4_b1_c496 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c497 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2166 3125 kl5Tree480_t4_b1_c497 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c498 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2791 3125 kl5Tree480_t4_b1_c498 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n493 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 291 625 kl5Tree480_t4_b1_n493 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c494 chk_kl5Tree480_t4_b1_c495 chk_kl5Tree480_t4_b1_c496 chk_kl5Tree480_t4_b1_c497 chk_kl5Tree480_t4_b1_c498
private theorem chk_kl5Tree480_t4_b1_c500 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 416 3125 kl5Tree480_t4_b1_c500 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c501 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1041 3125 kl5Tree480_t4_b1_c501 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c502 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1666 3125 kl5Tree480_t4_b1_c502 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c503 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2291 3125 kl5Tree480_t4_b1_c503 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c504 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2916 3125 kl5Tree480_t4_b1_c504 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n499 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 416 625 kl5Tree480_t4_b1_n499 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c500 chk_kl5Tree480_t4_b1_c501 chk_kl5Tree480_t4_b1_c502 chk_kl5Tree480_t4_b1_c503 chk_kl5Tree480_t4_b1_c504
private theorem chk_kl5Tree480_t4_b1_c505 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 541 625 kl5Tree480_t4_b1_c505 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n480 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 41 125 kl5Tree480_t4_b1_n480 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_n481 chk_kl5Tree480_t4_b1_n487 chk_kl5Tree480_t4_b1_n493 chk_kl5Tree480_t4_b1_n499 chk_kl5Tree480_t4_b1_c505
private theorem chk_kl5Tree480_t4_b1_c508 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 66 3125 kl5Tree480_t4_b1_c508 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c509 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 691 3125 kl5Tree480_t4_b1_c509 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c510 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1316 3125 kl5Tree480_t4_b1_c510 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c511 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1941 3125 kl5Tree480_t4_b1_c511 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c512 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2566 3125 kl5Tree480_t4_b1_c512 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n507 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 66 625 kl5Tree480_t4_b1_n507 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c508 chk_kl5Tree480_t4_b1_c509 chk_kl5Tree480_t4_b1_c510 chk_kl5Tree480_t4_b1_c511 chk_kl5Tree480_t4_b1_c512
private theorem chk_kl5Tree480_t4_b1_c514 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 191 3125 kl5Tree480_t4_b1_c514 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c515 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 816 3125 kl5Tree480_t4_b1_c515 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c516 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1441 3125 kl5Tree480_t4_b1_c516 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c517 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2066 3125 kl5Tree480_t4_b1_c517 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c518 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2691 3125 kl5Tree480_t4_b1_c518 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n513 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 191 625 kl5Tree480_t4_b1_n513 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c514 chk_kl5Tree480_t4_b1_c515 chk_kl5Tree480_t4_b1_c516 chk_kl5Tree480_t4_b1_c517 chk_kl5Tree480_t4_b1_c518
private theorem chk_kl5Tree480_t4_b1_c520 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 316 3125 kl5Tree480_t4_b1_c520 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c521 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 941 3125 kl5Tree480_t4_b1_c521 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c522 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1566 3125 kl5Tree480_t4_b1_c522 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c523 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2191 3125 kl5Tree480_t4_b1_c523 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c524 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2816 3125 kl5Tree480_t4_b1_c524 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n519 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 316 625 kl5Tree480_t4_b1_n519 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c520 chk_kl5Tree480_t4_b1_c521 chk_kl5Tree480_t4_b1_c522 chk_kl5Tree480_t4_b1_c523 chk_kl5Tree480_t4_b1_c524
private theorem chk_kl5Tree480_t4_b1_c526 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 441 3125 kl5Tree480_t4_b1_c526 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c527 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1066 3125 kl5Tree480_t4_b1_c527 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c528 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1691 3125 kl5Tree480_t4_b1_c528 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c529 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2316 3125 kl5Tree480_t4_b1_c529 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c530 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2941 3125 kl5Tree480_t4_b1_c530 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n525 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 441 625 kl5Tree480_t4_b1_n525 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c526 chk_kl5Tree480_t4_b1_c527 chk_kl5Tree480_t4_b1_c528 chk_kl5Tree480_t4_b1_c529 chk_kl5Tree480_t4_b1_c530
private theorem chk_kl5Tree480_t4_b1_c532 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 566 3125 kl5Tree480_t4_b1_c532 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c533 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1191 3125 kl5Tree480_t4_b1_c533 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c534 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1816 3125 kl5Tree480_t4_b1_c534 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c535 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2441 3125 kl5Tree480_t4_b1_c535 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c536 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3066 3125 kl5Tree480_t4_b1_c536 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n531 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 566 625 kl5Tree480_t4_b1_n531 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c532 chk_kl5Tree480_t4_b1_c533 chk_kl5Tree480_t4_b1_c534 chk_kl5Tree480_t4_b1_c535 chk_kl5Tree480_t4_b1_c536
private theorem chk_kl5Tree480_t4_b1_n506 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 66 125 kl5Tree480_t4_b1_n506 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_n507 chk_kl5Tree480_t4_b1_n513 chk_kl5Tree480_t4_b1_n519 chk_kl5Tree480_t4_b1_n525 chk_kl5Tree480_t4_b1_n531
private theorem chk_kl5Tree480_t4_b1_c539 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 91 3125 kl5Tree480_t4_b1_c539 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c540 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 716 3125 kl5Tree480_t4_b1_c540 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c541 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1341 3125 kl5Tree480_t4_b1_c541 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c542 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1966 3125 kl5Tree480_t4_b1_c542 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c543 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2591 3125 kl5Tree480_t4_b1_c543 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n538 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 91 625 kl5Tree480_t4_b1_n538 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c539 chk_kl5Tree480_t4_b1_c540 chk_kl5Tree480_t4_b1_c541 chk_kl5Tree480_t4_b1_c542 chk_kl5Tree480_t4_b1_c543
private theorem chk_kl5Tree480_t4_b1_c545 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 216 3125 kl5Tree480_t4_b1_c545 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c546 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 841 3125 kl5Tree480_t4_b1_c546 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c547 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1466 3125 kl5Tree480_t4_b1_c547 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c548 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2091 3125 kl5Tree480_t4_b1_c548 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c549 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2716 3125 kl5Tree480_t4_b1_c549 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n544 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 216 625 kl5Tree480_t4_b1_n544 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c545 chk_kl5Tree480_t4_b1_c546 chk_kl5Tree480_t4_b1_c547 chk_kl5Tree480_t4_b1_c548 chk_kl5Tree480_t4_b1_c549
private theorem chk_kl5Tree480_t4_b1_c551 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 341 3125 kl5Tree480_t4_b1_c551 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c552 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 966 3125 kl5Tree480_t4_b1_c552 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c553 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1591 3125 kl5Tree480_t4_b1_c553 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c554 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2216 3125 kl5Tree480_t4_b1_c554 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c555 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2841 3125 kl5Tree480_t4_b1_c555 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n550 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 341 625 kl5Tree480_t4_b1_n550 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c551 chk_kl5Tree480_t4_b1_c552 chk_kl5Tree480_t4_b1_c553 chk_kl5Tree480_t4_b1_c554 chk_kl5Tree480_t4_b1_c555
private theorem chk_kl5Tree480_t4_b1_c557 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 466 3125 kl5Tree480_t4_b1_c557 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c558 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1091 3125 kl5Tree480_t4_b1_c558 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c559 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1716 3125 kl5Tree480_t4_b1_c559 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c560 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2341 3125 kl5Tree480_t4_b1_c560 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c561 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2966 3125 kl5Tree480_t4_b1_c561 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n556 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 466 625 kl5Tree480_t4_b1_n556 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c557 chk_kl5Tree480_t4_b1_c558 chk_kl5Tree480_t4_b1_c559 chk_kl5Tree480_t4_b1_c560 chk_kl5Tree480_t4_b1_c561
private theorem chk_kl5Tree480_t4_b1_c563 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 591 3125 kl5Tree480_t4_b1_c563 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c564 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1216 3125 kl5Tree480_t4_b1_c564 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c565 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1841 3125 kl5Tree480_t4_b1_c565 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c566 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2466 3125 kl5Tree480_t4_b1_c566 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c567 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3091 3125 kl5Tree480_t4_b1_c567 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n562 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 591 625 kl5Tree480_t4_b1_n562 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c563 chk_kl5Tree480_t4_b1_c564 chk_kl5Tree480_t4_b1_c565 chk_kl5Tree480_t4_b1_c566 chk_kl5Tree480_t4_b1_c567
private theorem chk_kl5Tree480_t4_b1_n537 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 91 125 kl5Tree480_t4_b1_n537 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_n538 chk_kl5Tree480_t4_b1_n544 chk_kl5Tree480_t4_b1_n550 chk_kl5Tree480_t4_b1_n556 chk_kl5Tree480_t4_b1_n562
private theorem chk_kl5Tree480_t4_b1_c570 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 116 3125 kl5Tree480_t4_b1_c570 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c571 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 741 3125 kl5Tree480_t4_b1_c571 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c572 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1366 3125 kl5Tree480_t4_b1_c572 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c573 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1991 3125 kl5Tree480_t4_b1_c573 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c574 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2616 3125 kl5Tree480_t4_b1_c574 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n569 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 116 625 kl5Tree480_t4_b1_n569 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c570 chk_kl5Tree480_t4_b1_c571 chk_kl5Tree480_t4_b1_c572 chk_kl5Tree480_t4_b1_c573 chk_kl5Tree480_t4_b1_c574
private theorem chk_kl5Tree480_t4_b1_c576 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 241 3125 kl5Tree480_t4_b1_c576 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c577 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 866 3125 kl5Tree480_t4_b1_c577 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c578 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1491 3125 kl5Tree480_t4_b1_c578 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c579 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2116 3125 kl5Tree480_t4_b1_c579 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c580 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2741 3125 kl5Tree480_t4_b1_c580 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n575 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 241 625 kl5Tree480_t4_b1_n575 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c576 chk_kl5Tree480_t4_b1_c577 chk_kl5Tree480_t4_b1_c578 chk_kl5Tree480_t4_b1_c579 chk_kl5Tree480_t4_b1_c580
private theorem chk_kl5Tree480_t4_b1_c582 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 366 3125 kl5Tree480_t4_b1_c582 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c583 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 991 3125 kl5Tree480_t4_b1_c583 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c584 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1616 3125 kl5Tree480_t4_b1_c584 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c585 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2241 3125 kl5Tree480_t4_b1_c585 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c586 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2866 3125 kl5Tree480_t4_b1_c586 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n581 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 366 625 kl5Tree480_t4_b1_n581 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c582 chk_kl5Tree480_t4_b1_c583 chk_kl5Tree480_t4_b1_c584 chk_kl5Tree480_t4_b1_c585 chk_kl5Tree480_t4_b1_c586
private theorem chk_kl5Tree480_t4_b1_c588 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 491 3125 kl5Tree480_t4_b1_c588 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c589 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1116 3125 kl5Tree480_t4_b1_c589 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c590 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1741 3125 kl5Tree480_t4_b1_c590 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c591 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2366 3125 kl5Tree480_t4_b1_c591 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c592 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2991 3125 kl5Tree480_t4_b1_c592 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n587 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 491 625 kl5Tree480_t4_b1_n587 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c588 chk_kl5Tree480_t4_b1_c589 chk_kl5Tree480_t4_b1_c590 chk_kl5Tree480_t4_b1_c591 chk_kl5Tree480_t4_b1_c592
private theorem chk_kl5Tree480_t4_b1_c594 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 616 3125 kl5Tree480_t4_b1_c594 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c595 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1241 3125 kl5Tree480_t4_b1_c595 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c596 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1866 3125 kl5Tree480_t4_b1_c596 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c597 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2491 3125 kl5Tree480_t4_b1_c597 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c598 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3116 3125 kl5Tree480_t4_b1_c598 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n593 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 616 625 kl5Tree480_t4_b1_n593 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c594 chk_kl5Tree480_t4_b1_c595 chk_kl5Tree480_t4_b1_c596 chk_kl5Tree480_t4_b1_c597 chk_kl5Tree480_t4_b1_c598
private theorem chk_kl5Tree480_t4_b1_n568 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 116 125 kl5Tree480_t4_b1_n568 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_n569 chk_kl5Tree480_t4_b1_n575 chk_kl5Tree480_t4_b1_n581 chk_kl5Tree480_t4_b1_n587 chk_kl5Tree480_t4_b1_n593
private theorem chk_kl5Tree480_t4_b1_n448 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 2 16 25 kl5Tree480_t4_b1_n448 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_n449 chk_kl5Tree480_t4_b1_n480 chk_kl5Tree480_t4_b1_n506 chk_kl5Tree480_t4_b1_n537 chk_kl5Tree480_t4_b1_n568
private theorem chk_kl5Tree480_t4_b1_c602 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 21 3125 kl5Tree480_t4_b1_c602 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c603 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 646 3125 kl5Tree480_t4_b1_c603 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c604 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1271 3125 kl5Tree480_t4_b1_c604 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c605 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1896 3125 kl5Tree480_t4_b1_c605 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c606 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2521 3125 kl5Tree480_t4_b1_c606 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n601 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 21 625 kl5Tree480_t4_b1_n601 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c602 chk_kl5Tree480_t4_b1_c603 chk_kl5Tree480_t4_b1_c604 chk_kl5Tree480_t4_b1_c605 chk_kl5Tree480_t4_b1_c606
private theorem chk_kl5Tree480_t4_b1_c608 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 146 3125 kl5Tree480_t4_b1_c608 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c609 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 771 3125 kl5Tree480_t4_b1_c609 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c610 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1396 3125 kl5Tree480_t4_b1_c610 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c611 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2021 3125 kl5Tree480_t4_b1_c611 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c612 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2646 3125 kl5Tree480_t4_b1_c612 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n607 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 146 625 kl5Tree480_t4_b1_n607 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c608 chk_kl5Tree480_t4_b1_c609 chk_kl5Tree480_t4_b1_c610 chk_kl5Tree480_t4_b1_c611 chk_kl5Tree480_t4_b1_c612
private theorem chk_kl5Tree480_t4_b1_c614 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 271 3125 kl5Tree480_t4_b1_c614 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c615 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 896 3125 kl5Tree480_t4_b1_c615 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c616 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1521 3125 kl5Tree480_t4_b1_c616 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c617 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2146 3125 kl5Tree480_t4_b1_c617 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c618 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2771 3125 kl5Tree480_t4_b1_c618 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n613 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 271 625 kl5Tree480_t4_b1_n613 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c614 chk_kl5Tree480_t4_b1_c615 chk_kl5Tree480_t4_b1_c616 chk_kl5Tree480_t4_b1_c617 chk_kl5Tree480_t4_b1_c618
private theorem chk_kl5Tree480_t4_b1_c620 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 396 3125 kl5Tree480_t4_b1_c620 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c621 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1021 3125 kl5Tree480_t4_b1_c621 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c622 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1646 3125 kl5Tree480_t4_b1_c622 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c623 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2271 3125 kl5Tree480_t4_b1_c623 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c624 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2896 3125 kl5Tree480_t4_b1_c624 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n619 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 396 625 kl5Tree480_t4_b1_n619 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c620 chk_kl5Tree480_t4_b1_c621 chk_kl5Tree480_t4_b1_c622 chk_kl5Tree480_t4_b1_c623 chk_kl5Tree480_t4_b1_c624
private theorem chk_kl5Tree480_t4_b1_c626 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 521 3125 kl5Tree480_t4_b1_c626 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c627 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1146 3125 kl5Tree480_t4_b1_c627 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c628 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1771 3125 kl5Tree480_t4_b1_c628 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c629 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2396 3125 kl5Tree480_t4_b1_c629 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c630 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3021 3125 kl5Tree480_t4_b1_c630 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n625 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 521 625 kl5Tree480_t4_b1_n625 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c626 chk_kl5Tree480_t4_b1_c627 chk_kl5Tree480_t4_b1_c628 chk_kl5Tree480_t4_b1_c629 chk_kl5Tree480_t4_b1_c630
private theorem chk_kl5Tree480_t4_b1_n600 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 21 125 kl5Tree480_t4_b1_n600 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_n601 chk_kl5Tree480_t4_b1_n607 chk_kl5Tree480_t4_b1_n613 chk_kl5Tree480_t4_b1_n619 chk_kl5Tree480_t4_b1_n625
private theorem chk_kl5Tree480_t4_b1_c633 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 46 3125 kl5Tree480_t4_b1_c633 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c634 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 671 3125 kl5Tree480_t4_b1_c634 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c635 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1296 3125 kl5Tree480_t4_b1_c635 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c636 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1921 3125 kl5Tree480_t4_b1_c636 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c637 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2546 3125 kl5Tree480_t4_b1_c637 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n632 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 46 625 kl5Tree480_t4_b1_n632 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c633 chk_kl5Tree480_t4_b1_c634 chk_kl5Tree480_t4_b1_c635 chk_kl5Tree480_t4_b1_c636 chk_kl5Tree480_t4_b1_c637
private theorem chk_kl5Tree480_t4_b1_c639 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 171 3125 kl5Tree480_t4_b1_c639 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c640 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 796 3125 kl5Tree480_t4_b1_c640 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c641 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1421 3125 kl5Tree480_t4_b1_c641 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c642 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2046 3125 kl5Tree480_t4_b1_c642 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c643 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2671 3125 kl5Tree480_t4_b1_c643 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n638 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 171 625 kl5Tree480_t4_b1_n638 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c639 chk_kl5Tree480_t4_b1_c640 chk_kl5Tree480_t4_b1_c641 chk_kl5Tree480_t4_b1_c642 chk_kl5Tree480_t4_b1_c643
private theorem chk_kl5Tree480_t4_b1_c645 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 296 3125 kl5Tree480_t4_b1_c645 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c646 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 921 3125 kl5Tree480_t4_b1_c646 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c647 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1546 3125 kl5Tree480_t4_b1_c647 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c648 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2171 3125 kl5Tree480_t4_b1_c648 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c649 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2796 3125 kl5Tree480_t4_b1_c649 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n644 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 296 625 kl5Tree480_t4_b1_n644 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c645 chk_kl5Tree480_t4_b1_c646 chk_kl5Tree480_t4_b1_c647 chk_kl5Tree480_t4_b1_c648 chk_kl5Tree480_t4_b1_c649
private theorem chk_kl5Tree480_t4_b1_c651 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 421 3125 kl5Tree480_t4_b1_c651 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c652 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1046 3125 kl5Tree480_t4_b1_c652 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c653 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1671 3125 kl5Tree480_t4_b1_c653 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c654 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2296 3125 kl5Tree480_t4_b1_c654 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c655 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2921 3125 kl5Tree480_t4_b1_c655 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n650 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 421 625 kl5Tree480_t4_b1_n650 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c651 chk_kl5Tree480_t4_b1_c652 chk_kl5Tree480_t4_b1_c653 chk_kl5Tree480_t4_b1_c654 chk_kl5Tree480_t4_b1_c655
private theorem chk_kl5Tree480_t4_b1_c657 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 546 3125 kl5Tree480_t4_b1_c657 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c658 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1171 3125 kl5Tree480_t4_b1_c658 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c659 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1796 3125 kl5Tree480_t4_b1_c659 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c660 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2421 3125 kl5Tree480_t4_b1_c660 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c661 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3046 3125 kl5Tree480_t4_b1_c661 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n656 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 546 625 kl5Tree480_t4_b1_n656 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c657 chk_kl5Tree480_t4_b1_c658 chk_kl5Tree480_t4_b1_c659 chk_kl5Tree480_t4_b1_c660 chk_kl5Tree480_t4_b1_c661
private theorem chk_kl5Tree480_t4_b1_n631 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 46 125 kl5Tree480_t4_b1_n631 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_n632 chk_kl5Tree480_t4_b1_n638 chk_kl5Tree480_t4_b1_n644 chk_kl5Tree480_t4_b1_n650 chk_kl5Tree480_t4_b1_n656
private theorem chk_kl5Tree480_t4_b1_c664 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 71 3125 kl5Tree480_t4_b1_c664 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c665 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 696 3125 kl5Tree480_t4_b1_c665 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c666 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1321 3125 kl5Tree480_t4_b1_c666 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c667 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1946 3125 kl5Tree480_t4_b1_c667 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c668 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2571 3125 kl5Tree480_t4_b1_c668 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n663 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 71 625 kl5Tree480_t4_b1_n663 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c664 chk_kl5Tree480_t4_b1_c665 chk_kl5Tree480_t4_b1_c666 chk_kl5Tree480_t4_b1_c667 chk_kl5Tree480_t4_b1_c668
private theorem chk_kl5Tree480_t4_b1_c670 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 196 3125 kl5Tree480_t4_b1_c670 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c671 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 821 3125 kl5Tree480_t4_b1_c671 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c672 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1446 3125 kl5Tree480_t4_b1_c672 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c673 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2071 3125 kl5Tree480_t4_b1_c673 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c674 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2696 3125 kl5Tree480_t4_b1_c674 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n669 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 196 625 kl5Tree480_t4_b1_n669 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c670 chk_kl5Tree480_t4_b1_c671 chk_kl5Tree480_t4_b1_c672 chk_kl5Tree480_t4_b1_c673 chk_kl5Tree480_t4_b1_c674
private theorem chk_kl5Tree480_t4_b1_c676 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 321 3125 kl5Tree480_t4_b1_c676 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c677 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 946 3125 kl5Tree480_t4_b1_c677 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c678 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1571 3125 kl5Tree480_t4_b1_c678 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c679 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2196 3125 kl5Tree480_t4_b1_c679 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c680 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2821 3125 kl5Tree480_t4_b1_c680 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n675 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 321 625 kl5Tree480_t4_b1_n675 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c676 chk_kl5Tree480_t4_b1_c677 chk_kl5Tree480_t4_b1_c678 chk_kl5Tree480_t4_b1_c679 chk_kl5Tree480_t4_b1_c680
private theorem chk_kl5Tree480_t4_b1_c682 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 446 3125 kl5Tree480_t4_b1_c682 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c683 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1071 3125 kl5Tree480_t4_b1_c683 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c684 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1696 3125 kl5Tree480_t4_b1_c684 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c685 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2321 3125 kl5Tree480_t4_b1_c685 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c686 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2946 3125 kl5Tree480_t4_b1_c686 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n681 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 446 625 kl5Tree480_t4_b1_n681 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c682 chk_kl5Tree480_t4_b1_c683 chk_kl5Tree480_t4_b1_c684 chk_kl5Tree480_t4_b1_c685 chk_kl5Tree480_t4_b1_c686
private theorem chk_kl5Tree480_t4_b1_c688 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 571 3125 kl5Tree480_t4_b1_c688 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c689 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1196 3125 kl5Tree480_t4_b1_c689 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c690 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1821 3125 kl5Tree480_t4_b1_c690 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c691 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2446 3125 kl5Tree480_t4_b1_c691 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c692 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3071 3125 kl5Tree480_t4_b1_c692 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n687 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 571 625 kl5Tree480_t4_b1_n687 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c688 chk_kl5Tree480_t4_b1_c689 chk_kl5Tree480_t4_b1_c690 chk_kl5Tree480_t4_b1_c691 chk_kl5Tree480_t4_b1_c692
private theorem chk_kl5Tree480_t4_b1_n662 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 71 125 kl5Tree480_t4_b1_n662 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_n663 chk_kl5Tree480_t4_b1_n669 chk_kl5Tree480_t4_b1_n675 chk_kl5Tree480_t4_b1_n681 chk_kl5Tree480_t4_b1_n687
private theorem chk_kl5Tree480_t4_b1_c695 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 96 3125 kl5Tree480_t4_b1_c695 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c696 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 721 3125 kl5Tree480_t4_b1_c696 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c697 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1346 3125 kl5Tree480_t4_b1_c697 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c698 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1971 3125 kl5Tree480_t4_b1_c698 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c699 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2596 3125 kl5Tree480_t4_b1_c699 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n694 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 96 625 kl5Tree480_t4_b1_n694 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c695 chk_kl5Tree480_t4_b1_c696 chk_kl5Tree480_t4_b1_c697 chk_kl5Tree480_t4_b1_c698 chk_kl5Tree480_t4_b1_c699
private theorem chk_kl5Tree480_t4_b1_c700 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 221 625 kl5Tree480_t4_b1_c700 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c702 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 346 3125 kl5Tree480_t4_b1_c702 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c703 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 971 3125 kl5Tree480_t4_b1_c703 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c704 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1596 3125 kl5Tree480_t4_b1_c704 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c705 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2221 3125 kl5Tree480_t4_b1_c705 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c706 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2846 3125 kl5Tree480_t4_b1_c706 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n701 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 346 625 kl5Tree480_t4_b1_n701 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c702 chk_kl5Tree480_t4_b1_c703 chk_kl5Tree480_t4_b1_c704 chk_kl5Tree480_t4_b1_c705 chk_kl5Tree480_t4_b1_c706
private theorem chk_kl5Tree480_t4_b1_c708 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 471 3125 kl5Tree480_t4_b1_c708 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c709 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1096 3125 kl5Tree480_t4_b1_c709 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c710 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1721 3125 kl5Tree480_t4_b1_c710 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c711 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2346 3125 kl5Tree480_t4_b1_c711 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c712 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2971 3125 kl5Tree480_t4_b1_c712 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n707 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 471 625 kl5Tree480_t4_b1_n707 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c708 chk_kl5Tree480_t4_b1_c709 chk_kl5Tree480_t4_b1_c710 chk_kl5Tree480_t4_b1_c711 chk_kl5Tree480_t4_b1_c712
private theorem chk_kl5Tree480_t4_b1_c714 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 596 3125 kl5Tree480_t4_b1_c714 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c715 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1221 3125 kl5Tree480_t4_b1_c715 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c716 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1846 3125 kl5Tree480_t4_b1_c716 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c717 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2471 3125 kl5Tree480_t4_b1_c717 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c718 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3096 3125 kl5Tree480_t4_b1_c718 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n713 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 596 625 kl5Tree480_t4_b1_n713 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c714 chk_kl5Tree480_t4_b1_c715 chk_kl5Tree480_t4_b1_c716 chk_kl5Tree480_t4_b1_c717 chk_kl5Tree480_t4_b1_c718
private theorem chk_kl5Tree480_t4_b1_n693 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 96 125 kl5Tree480_t4_b1_n693 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_n694 chk_kl5Tree480_t4_b1_c700 chk_kl5Tree480_t4_b1_n701 chk_kl5Tree480_t4_b1_n707 chk_kl5Tree480_t4_b1_n713
private theorem chk_kl5Tree480_t4_b1_c721 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 121 3125 kl5Tree480_t4_b1_c721 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c722 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 746 3125 kl5Tree480_t4_b1_c722 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c723 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1371 3125 kl5Tree480_t4_b1_c723 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c724 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1996 3125 kl5Tree480_t4_b1_c724 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c725 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2621 3125 kl5Tree480_t4_b1_c725 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n720 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 121 625 kl5Tree480_t4_b1_n720 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c721 chk_kl5Tree480_t4_b1_c722 chk_kl5Tree480_t4_b1_c723 chk_kl5Tree480_t4_b1_c724 chk_kl5Tree480_t4_b1_c725
private theorem chk_kl5Tree480_t4_b1_c727 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 246 3125 kl5Tree480_t4_b1_c727 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c728 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 871 3125 kl5Tree480_t4_b1_c728 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c729 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1496 3125 kl5Tree480_t4_b1_c729 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c730 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2121 3125 kl5Tree480_t4_b1_c730 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c731 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2746 3125 kl5Tree480_t4_b1_c731 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n726 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 246 625 kl5Tree480_t4_b1_n726 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c727 chk_kl5Tree480_t4_b1_c728 chk_kl5Tree480_t4_b1_c729 chk_kl5Tree480_t4_b1_c730 chk_kl5Tree480_t4_b1_c731
private theorem chk_kl5Tree480_t4_b1_c733 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 371 3125 kl5Tree480_t4_b1_c733 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c734 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 996 3125 kl5Tree480_t4_b1_c734 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c735 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1621 3125 kl5Tree480_t4_b1_c735 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c736 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2246 3125 kl5Tree480_t4_b1_c736 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c737 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2871 3125 kl5Tree480_t4_b1_c737 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n732 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 371 625 kl5Tree480_t4_b1_n732 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c733 chk_kl5Tree480_t4_b1_c734 chk_kl5Tree480_t4_b1_c735 chk_kl5Tree480_t4_b1_c736 chk_kl5Tree480_t4_b1_c737
private theorem chk_kl5Tree480_t4_b1_c739 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 496 3125 kl5Tree480_t4_b1_c739 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c740 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1121 3125 kl5Tree480_t4_b1_c740 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c741 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1746 3125 kl5Tree480_t4_b1_c741 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c742 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2371 3125 kl5Tree480_t4_b1_c742 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c743 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2996 3125 kl5Tree480_t4_b1_c743 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n738 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 496 625 kl5Tree480_t4_b1_n738 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c739 chk_kl5Tree480_t4_b1_c740 chk_kl5Tree480_t4_b1_c741 chk_kl5Tree480_t4_b1_c742 chk_kl5Tree480_t4_b1_c743
private theorem chk_kl5Tree480_t4_b1_c745 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 621 3125 kl5Tree480_t4_b1_c745 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c746 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1246 3125 kl5Tree480_t4_b1_c746 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c747 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 1871 3125 kl5Tree480_t4_b1_c747 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c748 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 2496 3125 kl5Tree480_t4_b1_c748 = true := rfl
private theorem chk_kl5Tree480_t4_b1_c749 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 5 3121 3125 kl5Tree480_t4_b1_c749 = true := rfl
private theorem chk_kl5Tree480_t4_b1_n744 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 4 621 625 kl5Tree480_t4_b1_n744 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_c745 chk_kl5Tree480_t4_b1_c746 chk_kl5Tree480_t4_b1_c747 chk_kl5Tree480_t4_b1_c748 chk_kl5Tree480_t4_b1_c749
private theorem chk_kl5Tree480_t4_b1_n719 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 3 121 125 kl5Tree480_t4_b1_n719 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_n720 chk_kl5Tree480_t4_b1_n726 chk_kl5Tree480_t4_b1_n732 chk_kl5Tree480_t4_b1_n738 chk_kl5Tree480_t4_b1_n744
private theorem chk_kl5Tree480_t4_b1_n599 : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 111307 2 21 25 kl5Tree480_t4_b1_n599 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_n600 chk_kl5Tree480_t4_b1_n631 chk_kl5Tree480_t4_b1_n662 chk_kl5Tree480_t4_b1_n693 chk_kl5Tree480_t4_b1_n719

/-- Verified check shard for `kl5Tree480_t4_c1` (61,905 leaves). -/
theorem kl5Tree480_t4_c1_check : klMin5CheckSub4 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 kl5Params480.wl kl5Params480.w16 kl5Params480.w5_4 1 1 5 kl5Tree480_t4_c1 = true :=
  klMin5CheckSub4_node chk_kl5Tree480_t4_b1_n0 chk_kl5Tree480_t4_b1_n146 chk_kl5Tree480_t4_b1_n297 chk_kl5Tree480_t4_b1_n448 chk_kl5Tree480_t4_b1_n599

end
