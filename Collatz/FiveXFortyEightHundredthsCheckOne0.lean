module

public import Collatz.FiveXFortyEightHundredthsTreeZero
public import Collatz.FiveXFortyEightHundredthsTreeOne
public import Collatz.FiveXFortyEightHundredthsTreeThree
public import Collatz.FiveXFortyEightHundredthsTreeFour

/-! # `5x + 1` `0.480` Check Shard `t1_c0` (70,985 leaves) -/

@[expose] public section

private theorem chk_kl5Tree480_t1_b0_c3 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 0 3125 kl5Tree480_t1_b0_c3 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c4 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 625 3125 kl5Tree480_t1_b0_c4 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c5 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1250 3125 kl5Tree480_t1_b0_c5 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c6 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1875 3125 kl5Tree480_t1_b0_c6 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c7 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2500 3125 kl5Tree480_t1_b0_c7 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n2 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 0 625 kl5Tree480_t1_b0_n2 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c3 chk_kl5Tree480_t1_b0_c4 chk_kl5Tree480_t1_b0_c5 chk_kl5Tree480_t1_b0_c6 chk_kl5Tree480_t1_b0_c7
private theorem chk_kl5Tree480_t1_b0_c9 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 125 3125 kl5Tree480_t1_b0_c9 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c10 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 750 3125 kl5Tree480_t1_b0_c10 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c11 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1375 3125 kl5Tree480_t1_b0_c11 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c12 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2000 3125 kl5Tree480_t1_b0_c12 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c13 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2625 3125 kl5Tree480_t1_b0_c13 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n8 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 125 625 kl5Tree480_t1_b0_n8 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c9 chk_kl5Tree480_t1_b0_c10 chk_kl5Tree480_t1_b0_c11 chk_kl5Tree480_t1_b0_c12 chk_kl5Tree480_t1_b0_c13
private theorem chk_kl5Tree480_t1_b0_c15 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 250 3125 kl5Tree480_t1_b0_c15 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c16 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 875 3125 kl5Tree480_t1_b0_c16 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c17 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1500 3125 kl5Tree480_t1_b0_c17 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c18 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2125 3125 kl5Tree480_t1_b0_c18 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c19 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2750 3125 kl5Tree480_t1_b0_c19 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n14 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 250 625 kl5Tree480_t1_b0_n14 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c15 chk_kl5Tree480_t1_b0_c16 chk_kl5Tree480_t1_b0_c17 chk_kl5Tree480_t1_b0_c18 chk_kl5Tree480_t1_b0_c19
private theorem chk_kl5Tree480_t1_b0_c21 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 375 3125 kl5Tree480_t1_b0_c21 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c22 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1000 3125 kl5Tree480_t1_b0_c22 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c23 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1625 3125 kl5Tree480_t1_b0_c23 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c24 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2250 3125 kl5Tree480_t1_b0_c24 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c25 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2875 3125 kl5Tree480_t1_b0_c25 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n20 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 375 625 kl5Tree480_t1_b0_n20 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c21 chk_kl5Tree480_t1_b0_c22 chk_kl5Tree480_t1_b0_c23 chk_kl5Tree480_t1_b0_c24 chk_kl5Tree480_t1_b0_c25
private theorem chk_kl5Tree480_t1_b0_c27 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 500 3125 kl5Tree480_t1_b0_c27 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c28 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1125 3125 kl5Tree480_t1_b0_c28 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c29 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1750 3125 kl5Tree480_t1_b0_c29 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c30 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2375 3125 kl5Tree480_t1_b0_c30 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c31 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 3000 3125 kl5Tree480_t1_b0_c31 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n26 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 500 625 kl5Tree480_t1_b0_n26 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c27 chk_kl5Tree480_t1_b0_c28 chk_kl5Tree480_t1_b0_c29 chk_kl5Tree480_t1_b0_c30 chk_kl5Tree480_t1_b0_c31
private theorem chk_kl5Tree480_t1_b0_n1 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 3 0 125 kl5Tree480_t1_b0_n1 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_n2 chk_kl5Tree480_t1_b0_n8 chk_kl5Tree480_t1_b0_n14 chk_kl5Tree480_t1_b0_n20 chk_kl5Tree480_t1_b0_n26
private theorem chk_kl5Tree480_t1_b0_c34 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 25 3125 kl5Tree480_t1_b0_c34 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c35 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 650 3125 kl5Tree480_t1_b0_c35 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c36 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1275 3125 kl5Tree480_t1_b0_c36 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c37 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1900 3125 kl5Tree480_t1_b0_c37 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c38 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2525 3125 kl5Tree480_t1_b0_c38 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n33 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 25 625 kl5Tree480_t1_b0_n33 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c34 chk_kl5Tree480_t1_b0_c35 chk_kl5Tree480_t1_b0_c36 chk_kl5Tree480_t1_b0_c37 chk_kl5Tree480_t1_b0_c38
private theorem chk_kl5Tree480_t1_b0_c40 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 150 3125 kl5Tree480_t1_b0_c40 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c41 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 775 3125 kl5Tree480_t1_b0_c41 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c42 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1400 3125 kl5Tree480_t1_b0_c42 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c43 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2025 3125 kl5Tree480_t1_b0_c43 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c44 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2650 3125 kl5Tree480_t1_b0_c44 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n39 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 150 625 kl5Tree480_t1_b0_n39 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c40 chk_kl5Tree480_t1_b0_c41 chk_kl5Tree480_t1_b0_c42 chk_kl5Tree480_t1_b0_c43 chk_kl5Tree480_t1_b0_c44
private theorem chk_kl5Tree480_t1_b0_c46 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 275 3125 kl5Tree480_t1_b0_c46 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c47 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 900 3125 kl5Tree480_t1_b0_c47 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c48 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1525 3125 kl5Tree480_t1_b0_c48 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c49 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2150 3125 kl5Tree480_t1_b0_c49 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c50 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2775 3125 kl5Tree480_t1_b0_c50 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n45 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 275 625 kl5Tree480_t1_b0_n45 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c46 chk_kl5Tree480_t1_b0_c47 chk_kl5Tree480_t1_b0_c48 chk_kl5Tree480_t1_b0_c49 chk_kl5Tree480_t1_b0_c50
private theorem chk_kl5Tree480_t1_b0_c52 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 400 3125 kl5Tree480_t1_b0_c52 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c53 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1025 3125 kl5Tree480_t1_b0_c53 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c54 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1650 3125 kl5Tree480_t1_b0_c54 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c55 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2275 3125 kl5Tree480_t1_b0_c55 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c56 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2900 3125 kl5Tree480_t1_b0_c56 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n51 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 400 625 kl5Tree480_t1_b0_n51 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c52 chk_kl5Tree480_t1_b0_c53 chk_kl5Tree480_t1_b0_c54 chk_kl5Tree480_t1_b0_c55 chk_kl5Tree480_t1_b0_c56
private theorem chk_kl5Tree480_t1_b0_c58 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 525 3125 kl5Tree480_t1_b0_c58 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c59 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1150 3125 kl5Tree480_t1_b0_c59 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c60 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1775 3125 kl5Tree480_t1_b0_c60 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c61 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2400 3125 kl5Tree480_t1_b0_c61 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c62 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 3025 3125 kl5Tree480_t1_b0_c62 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n57 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 525 625 kl5Tree480_t1_b0_n57 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c58 chk_kl5Tree480_t1_b0_c59 chk_kl5Tree480_t1_b0_c60 chk_kl5Tree480_t1_b0_c61 chk_kl5Tree480_t1_b0_c62
private theorem chk_kl5Tree480_t1_b0_n32 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 3 25 125 kl5Tree480_t1_b0_n32 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_n33 chk_kl5Tree480_t1_b0_n39 chk_kl5Tree480_t1_b0_n45 chk_kl5Tree480_t1_b0_n51 chk_kl5Tree480_t1_b0_n57
private theorem chk_kl5Tree480_t1_b0_c65 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 50 3125 kl5Tree480_t1_b0_c65 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c66 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 675 3125 kl5Tree480_t1_b0_c66 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c67 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1300 3125 kl5Tree480_t1_b0_c67 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c68 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1925 3125 kl5Tree480_t1_b0_c68 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c69 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2550 3125 kl5Tree480_t1_b0_c69 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n64 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 50 625 kl5Tree480_t1_b0_n64 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c65 chk_kl5Tree480_t1_b0_c66 chk_kl5Tree480_t1_b0_c67 chk_kl5Tree480_t1_b0_c68 chk_kl5Tree480_t1_b0_c69
private theorem chk_kl5Tree480_t1_b0_c71 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 175 3125 kl5Tree480_t1_b0_c71 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c72 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 800 3125 kl5Tree480_t1_b0_c72 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c73 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1425 3125 kl5Tree480_t1_b0_c73 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c74 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2050 3125 kl5Tree480_t1_b0_c74 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c75 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2675 3125 kl5Tree480_t1_b0_c75 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n70 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 175 625 kl5Tree480_t1_b0_n70 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c71 chk_kl5Tree480_t1_b0_c72 chk_kl5Tree480_t1_b0_c73 chk_kl5Tree480_t1_b0_c74 chk_kl5Tree480_t1_b0_c75
private theorem chk_kl5Tree480_t1_b0_c77 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 300 3125 kl5Tree480_t1_b0_c77 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c78 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 925 3125 kl5Tree480_t1_b0_c78 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c79 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1550 3125 kl5Tree480_t1_b0_c79 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c80 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2175 3125 kl5Tree480_t1_b0_c80 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c81 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2800 3125 kl5Tree480_t1_b0_c81 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n76 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 300 625 kl5Tree480_t1_b0_n76 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c77 chk_kl5Tree480_t1_b0_c78 chk_kl5Tree480_t1_b0_c79 chk_kl5Tree480_t1_b0_c80 chk_kl5Tree480_t1_b0_c81
private theorem chk_kl5Tree480_t1_b0_c83 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 425 3125 kl5Tree480_t1_b0_c83 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c84 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1050 3125 kl5Tree480_t1_b0_c84 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c85 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1675 3125 kl5Tree480_t1_b0_c85 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c86 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2300 3125 kl5Tree480_t1_b0_c86 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c87 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2925 3125 kl5Tree480_t1_b0_c87 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n82 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 425 625 kl5Tree480_t1_b0_n82 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c83 chk_kl5Tree480_t1_b0_c84 chk_kl5Tree480_t1_b0_c85 chk_kl5Tree480_t1_b0_c86 chk_kl5Tree480_t1_b0_c87
private theorem chk_kl5Tree480_t1_b0_c89 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 550 3125 kl5Tree480_t1_b0_c89 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c90 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1175 3125 kl5Tree480_t1_b0_c90 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c91 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1800 3125 kl5Tree480_t1_b0_c91 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c92 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2425 3125 kl5Tree480_t1_b0_c92 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c93 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 3050 3125 kl5Tree480_t1_b0_c93 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n88 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 550 625 kl5Tree480_t1_b0_n88 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c89 chk_kl5Tree480_t1_b0_c90 chk_kl5Tree480_t1_b0_c91 chk_kl5Tree480_t1_b0_c92 chk_kl5Tree480_t1_b0_c93
private theorem chk_kl5Tree480_t1_b0_n63 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 3 50 125 kl5Tree480_t1_b0_n63 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_n64 chk_kl5Tree480_t1_b0_n70 chk_kl5Tree480_t1_b0_n76 chk_kl5Tree480_t1_b0_n82 chk_kl5Tree480_t1_b0_n88
private theorem chk_kl5Tree480_t1_b0_c96 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 75 3125 kl5Tree480_t1_b0_c96 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c97 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 700 3125 kl5Tree480_t1_b0_c97 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c98 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1325 3125 kl5Tree480_t1_b0_c98 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c99 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1950 3125 kl5Tree480_t1_b0_c99 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c100 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2575 3125 kl5Tree480_t1_b0_c100 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n95 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 75 625 kl5Tree480_t1_b0_n95 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c96 chk_kl5Tree480_t1_b0_c97 chk_kl5Tree480_t1_b0_c98 chk_kl5Tree480_t1_b0_c99 chk_kl5Tree480_t1_b0_c100
private theorem chk_kl5Tree480_t1_b0_c102 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 200 3125 kl5Tree480_t1_b0_c102 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c103 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 825 3125 kl5Tree480_t1_b0_c103 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c104 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1450 3125 kl5Tree480_t1_b0_c104 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c105 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2075 3125 kl5Tree480_t1_b0_c105 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c106 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2700 3125 kl5Tree480_t1_b0_c106 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n101 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 200 625 kl5Tree480_t1_b0_n101 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c102 chk_kl5Tree480_t1_b0_c103 chk_kl5Tree480_t1_b0_c104 chk_kl5Tree480_t1_b0_c105 chk_kl5Tree480_t1_b0_c106
private theorem chk_kl5Tree480_t1_b0_c108 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 325 3125 kl5Tree480_t1_b0_c108 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c109 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 950 3125 kl5Tree480_t1_b0_c109 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c110 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1575 3125 kl5Tree480_t1_b0_c110 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c111 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2200 3125 kl5Tree480_t1_b0_c111 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c112 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2825 3125 kl5Tree480_t1_b0_c112 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n107 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 325 625 kl5Tree480_t1_b0_n107 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c108 chk_kl5Tree480_t1_b0_c109 chk_kl5Tree480_t1_b0_c110 chk_kl5Tree480_t1_b0_c111 chk_kl5Tree480_t1_b0_c112
private theorem chk_kl5Tree480_t1_b0_c114 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 450 3125 kl5Tree480_t1_b0_c114 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c115 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1075 3125 kl5Tree480_t1_b0_c115 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c116 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1700 3125 kl5Tree480_t1_b0_c116 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c117 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2325 3125 kl5Tree480_t1_b0_c117 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c118 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2950 3125 kl5Tree480_t1_b0_c118 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n113 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 450 625 kl5Tree480_t1_b0_n113 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c114 chk_kl5Tree480_t1_b0_c115 chk_kl5Tree480_t1_b0_c116 chk_kl5Tree480_t1_b0_c117 chk_kl5Tree480_t1_b0_c118
private theorem chk_kl5Tree480_t1_b0_c120 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 575 3125 kl5Tree480_t1_b0_c120 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c121 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1200 3125 kl5Tree480_t1_b0_c121 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c122 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1825 3125 kl5Tree480_t1_b0_c122 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c123 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2450 3125 kl5Tree480_t1_b0_c123 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c124 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 3075 3125 kl5Tree480_t1_b0_c124 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n119 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 575 625 kl5Tree480_t1_b0_n119 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c120 chk_kl5Tree480_t1_b0_c121 chk_kl5Tree480_t1_b0_c122 chk_kl5Tree480_t1_b0_c123 chk_kl5Tree480_t1_b0_c124
private theorem chk_kl5Tree480_t1_b0_n94 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 3 75 125 kl5Tree480_t1_b0_n94 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_n95 chk_kl5Tree480_t1_b0_n101 chk_kl5Tree480_t1_b0_n107 chk_kl5Tree480_t1_b0_n113 chk_kl5Tree480_t1_b0_n119
private theorem chk_kl5Tree480_t1_b0_c127 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 100 3125 kl5Tree480_t1_b0_c127 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c128 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 725 3125 kl5Tree480_t1_b0_c128 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c129 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1350 3125 kl5Tree480_t1_b0_c129 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c130 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1975 3125 kl5Tree480_t1_b0_c130 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c131 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2600 3125 kl5Tree480_t1_b0_c131 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n126 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 100 625 kl5Tree480_t1_b0_n126 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c127 chk_kl5Tree480_t1_b0_c128 chk_kl5Tree480_t1_b0_c129 chk_kl5Tree480_t1_b0_c130 chk_kl5Tree480_t1_b0_c131
private theorem chk_kl5Tree480_t1_b0_c133 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 225 3125 kl5Tree480_t1_b0_c133 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c134 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 850 3125 kl5Tree480_t1_b0_c134 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c135 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1475 3125 kl5Tree480_t1_b0_c135 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c136 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2100 3125 kl5Tree480_t1_b0_c136 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c137 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2725 3125 kl5Tree480_t1_b0_c137 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n132 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 225 625 kl5Tree480_t1_b0_n132 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c133 chk_kl5Tree480_t1_b0_c134 chk_kl5Tree480_t1_b0_c135 chk_kl5Tree480_t1_b0_c136 chk_kl5Tree480_t1_b0_c137
private theorem chk_kl5Tree480_t1_b0_c139 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 350 3125 kl5Tree480_t1_b0_c139 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c140 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 975 3125 kl5Tree480_t1_b0_c140 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c141 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1600 3125 kl5Tree480_t1_b0_c141 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c142 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2225 3125 kl5Tree480_t1_b0_c142 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c143 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2850 3125 kl5Tree480_t1_b0_c143 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n138 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 350 625 kl5Tree480_t1_b0_n138 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c139 chk_kl5Tree480_t1_b0_c140 chk_kl5Tree480_t1_b0_c141 chk_kl5Tree480_t1_b0_c142 chk_kl5Tree480_t1_b0_c143
private theorem chk_kl5Tree480_t1_b0_c145 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 475 3125 kl5Tree480_t1_b0_c145 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c146 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1100 3125 kl5Tree480_t1_b0_c146 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c147 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1725 3125 kl5Tree480_t1_b0_c147 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c148 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2350 3125 kl5Tree480_t1_b0_c148 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c149 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2975 3125 kl5Tree480_t1_b0_c149 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n144 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 475 625 kl5Tree480_t1_b0_n144 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c145 chk_kl5Tree480_t1_b0_c146 chk_kl5Tree480_t1_b0_c147 chk_kl5Tree480_t1_b0_c148 chk_kl5Tree480_t1_b0_c149
private theorem chk_kl5Tree480_t1_b0_c151 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 600 3125 kl5Tree480_t1_b0_c151 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c152 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1225 3125 kl5Tree480_t1_b0_c152 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c153 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1850 3125 kl5Tree480_t1_b0_c153 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c154 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2475 3125 kl5Tree480_t1_b0_c154 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c155 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 3100 3125 kl5Tree480_t1_b0_c155 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n150 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 600 625 kl5Tree480_t1_b0_n150 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c151 chk_kl5Tree480_t1_b0_c152 chk_kl5Tree480_t1_b0_c153 chk_kl5Tree480_t1_b0_c154 chk_kl5Tree480_t1_b0_c155
private theorem chk_kl5Tree480_t1_b0_n125 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 3 100 125 kl5Tree480_t1_b0_n125 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_n126 chk_kl5Tree480_t1_b0_n132 chk_kl5Tree480_t1_b0_n138 chk_kl5Tree480_t1_b0_n144 chk_kl5Tree480_t1_b0_n150
private theorem chk_kl5Tree480_t1_b0_n0 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 2 0 25 kl5Tree480_t1_b0_n0 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_n1 chk_kl5Tree480_t1_b0_n32 chk_kl5Tree480_t1_b0_n63 chk_kl5Tree480_t1_b0_n94 chk_kl5Tree480_t1_b0_n125
private theorem chk_kl5Tree480_t1_b0_c159 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 5 3125 kl5Tree480_t1_b0_c159 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c160 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 630 3125 kl5Tree480_t1_b0_c160 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c161 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1255 3125 kl5Tree480_t1_b0_c161 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c162 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1880 3125 kl5Tree480_t1_b0_c162 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c163 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2505 3125 kl5Tree480_t1_b0_c163 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n158 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 5 625 kl5Tree480_t1_b0_n158 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c159 chk_kl5Tree480_t1_b0_c160 chk_kl5Tree480_t1_b0_c161 chk_kl5Tree480_t1_b0_c162 chk_kl5Tree480_t1_b0_c163
private theorem chk_kl5Tree480_t1_b0_c165 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 130 3125 kl5Tree480_t1_b0_c165 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c166 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 755 3125 kl5Tree480_t1_b0_c166 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c167 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1380 3125 kl5Tree480_t1_b0_c167 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c168 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2005 3125 kl5Tree480_t1_b0_c168 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c169 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2630 3125 kl5Tree480_t1_b0_c169 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n164 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 130 625 kl5Tree480_t1_b0_n164 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c165 chk_kl5Tree480_t1_b0_c166 chk_kl5Tree480_t1_b0_c167 chk_kl5Tree480_t1_b0_c168 chk_kl5Tree480_t1_b0_c169
private theorem chk_kl5Tree480_t1_b0_c171 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 255 3125 kl5Tree480_t1_b0_c171 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c172 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 880 3125 kl5Tree480_t1_b0_c172 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c173 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1505 3125 kl5Tree480_t1_b0_c173 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c174 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2130 3125 kl5Tree480_t1_b0_c174 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c175 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2755 3125 kl5Tree480_t1_b0_c175 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n170 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 255 625 kl5Tree480_t1_b0_n170 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c171 chk_kl5Tree480_t1_b0_c172 chk_kl5Tree480_t1_b0_c173 chk_kl5Tree480_t1_b0_c174 chk_kl5Tree480_t1_b0_c175
private theorem chk_kl5Tree480_t1_b0_c177 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 380 3125 kl5Tree480_t1_b0_c177 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c178 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1005 3125 kl5Tree480_t1_b0_c178 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c179 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1630 3125 kl5Tree480_t1_b0_c179 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c180 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2255 3125 kl5Tree480_t1_b0_c180 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c181 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2880 3125 kl5Tree480_t1_b0_c181 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n176 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 380 625 kl5Tree480_t1_b0_n176 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c177 chk_kl5Tree480_t1_b0_c178 chk_kl5Tree480_t1_b0_c179 chk_kl5Tree480_t1_b0_c180 chk_kl5Tree480_t1_b0_c181
private theorem chk_kl5Tree480_t1_b0_c183 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 505 3125 kl5Tree480_t1_b0_c183 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c184 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1130 3125 kl5Tree480_t1_b0_c184 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c185 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1755 3125 kl5Tree480_t1_b0_c185 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c186 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2380 3125 kl5Tree480_t1_b0_c186 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c187 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 3005 3125 kl5Tree480_t1_b0_c187 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n182 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 505 625 kl5Tree480_t1_b0_n182 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c183 chk_kl5Tree480_t1_b0_c184 chk_kl5Tree480_t1_b0_c185 chk_kl5Tree480_t1_b0_c186 chk_kl5Tree480_t1_b0_c187
private theorem chk_kl5Tree480_t1_b0_n157 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 3 5 125 kl5Tree480_t1_b0_n157 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_n158 chk_kl5Tree480_t1_b0_n164 chk_kl5Tree480_t1_b0_n170 chk_kl5Tree480_t1_b0_n176 chk_kl5Tree480_t1_b0_n182
private theorem chk_kl5Tree480_t1_b0_c190 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 30 3125 kl5Tree480_t1_b0_c190 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c191 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 655 3125 kl5Tree480_t1_b0_c191 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c192 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1280 3125 kl5Tree480_t1_b0_c192 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c193 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1905 3125 kl5Tree480_t1_b0_c193 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c194 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2530 3125 kl5Tree480_t1_b0_c194 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n189 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 30 625 kl5Tree480_t1_b0_n189 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c190 chk_kl5Tree480_t1_b0_c191 chk_kl5Tree480_t1_b0_c192 chk_kl5Tree480_t1_b0_c193 chk_kl5Tree480_t1_b0_c194
private theorem chk_kl5Tree480_t1_b0_c196 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 155 3125 kl5Tree480_t1_b0_c196 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c197 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 780 3125 kl5Tree480_t1_b0_c197 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c198 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1405 3125 kl5Tree480_t1_b0_c198 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c199 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2030 3125 kl5Tree480_t1_b0_c199 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c200 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2655 3125 kl5Tree480_t1_b0_c200 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n195 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 155 625 kl5Tree480_t1_b0_n195 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c196 chk_kl5Tree480_t1_b0_c197 chk_kl5Tree480_t1_b0_c198 chk_kl5Tree480_t1_b0_c199 chk_kl5Tree480_t1_b0_c200
private theorem chk_kl5Tree480_t1_b0_c202 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 280 3125 kl5Tree480_t1_b0_c202 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c203 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 905 3125 kl5Tree480_t1_b0_c203 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c204 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1530 3125 kl5Tree480_t1_b0_c204 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c205 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2155 3125 kl5Tree480_t1_b0_c205 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c206 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2780 3125 kl5Tree480_t1_b0_c206 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n201 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 280 625 kl5Tree480_t1_b0_n201 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c202 chk_kl5Tree480_t1_b0_c203 chk_kl5Tree480_t1_b0_c204 chk_kl5Tree480_t1_b0_c205 chk_kl5Tree480_t1_b0_c206
private theorem chk_kl5Tree480_t1_b0_c208 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 405 3125 kl5Tree480_t1_b0_c208 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c209 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1030 3125 kl5Tree480_t1_b0_c209 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c210 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1655 3125 kl5Tree480_t1_b0_c210 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c211 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2280 3125 kl5Tree480_t1_b0_c211 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c212 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2905 3125 kl5Tree480_t1_b0_c212 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n207 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 405 625 kl5Tree480_t1_b0_n207 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c208 chk_kl5Tree480_t1_b0_c209 chk_kl5Tree480_t1_b0_c210 chk_kl5Tree480_t1_b0_c211 chk_kl5Tree480_t1_b0_c212
private theorem chk_kl5Tree480_t1_b0_c214 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 530 3125 kl5Tree480_t1_b0_c214 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c215 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1155 3125 kl5Tree480_t1_b0_c215 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c216 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1780 3125 kl5Tree480_t1_b0_c216 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c217 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2405 3125 kl5Tree480_t1_b0_c217 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c218 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 3030 3125 kl5Tree480_t1_b0_c218 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n213 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 530 625 kl5Tree480_t1_b0_n213 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c214 chk_kl5Tree480_t1_b0_c215 chk_kl5Tree480_t1_b0_c216 chk_kl5Tree480_t1_b0_c217 chk_kl5Tree480_t1_b0_c218
private theorem chk_kl5Tree480_t1_b0_n188 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 3 30 125 kl5Tree480_t1_b0_n188 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_n189 chk_kl5Tree480_t1_b0_n195 chk_kl5Tree480_t1_b0_n201 chk_kl5Tree480_t1_b0_n207 chk_kl5Tree480_t1_b0_n213
private theorem chk_kl5Tree480_t1_b0_c221 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 55 3125 kl5Tree480_t1_b0_c221 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c222 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 680 3125 kl5Tree480_t1_b0_c222 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c223 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1305 3125 kl5Tree480_t1_b0_c223 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c224 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1930 3125 kl5Tree480_t1_b0_c224 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c225 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2555 3125 kl5Tree480_t1_b0_c225 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n220 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 55 625 kl5Tree480_t1_b0_n220 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c221 chk_kl5Tree480_t1_b0_c222 chk_kl5Tree480_t1_b0_c223 chk_kl5Tree480_t1_b0_c224 chk_kl5Tree480_t1_b0_c225
private theorem chk_kl5Tree480_t1_b0_c227 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 180 3125 kl5Tree480_t1_b0_c227 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c228 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 805 3125 kl5Tree480_t1_b0_c228 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c229 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1430 3125 kl5Tree480_t1_b0_c229 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c230 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2055 3125 kl5Tree480_t1_b0_c230 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c231 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2680 3125 kl5Tree480_t1_b0_c231 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n226 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 180 625 kl5Tree480_t1_b0_n226 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c227 chk_kl5Tree480_t1_b0_c228 chk_kl5Tree480_t1_b0_c229 chk_kl5Tree480_t1_b0_c230 chk_kl5Tree480_t1_b0_c231
private theorem chk_kl5Tree480_t1_b0_c233 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 305 3125 kl5Tree480_t1_b0_c233 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c234 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 930 3125 kl5Tree480_t1_b0_c234 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c235 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1555 3125 kl5Tree480_t1_b0_c235 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c236 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2180 3125 kl5Tree480_t1_b0_c236 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c237 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2805 3125 kl5Tree480_t1_b0_c237 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n232 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 305 625 kl5Tree480_t1_b0_n232 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c233 chk_kl5Tree480_t1_b0_c234 chk_kl5Tree480_t1_b0_c235 chk_kl5Tree480_t1_b0_c236 chk_kl5Tree480_t1_b0_c237
private theorem chk_kl5Tree480_t1_b0_c239 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 430 3125 kl5Tree480_t1_b0_c239 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c240 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1055 3125 kl5Tree480_t1_b0_c240 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c241 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1680 3125 kl5Tree480_t1_b0_c241 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c242 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2305 3125 kl5Tree480_t1_b0_c242 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c243 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2930 3125 kl5Tree480_t1_b0_c243 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n238 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 430 625 kl5Tree480_t1_b0_n238 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c239 chk_kl5Tree480_t1_b0_c240 chk_kl5Tree480_t1_b0_c241 chk_kl5Tree480_t1_b0_c242 chk_kl5Tree480_t1_b0_c243
private theorem chk_kl5Tree480_t1_b0_c245 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 555 3125 kl5Tree480_t1_b0_c245 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c246 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1180 3125 kl5Tree480_t1_b0_c246 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c247 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1805 3125 kl5Tree480_t1_b0_c247 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c248 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2430 3125 kl5Tree480_t1_b0_c248 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c249 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 3055 3125 kl5Tree480_t1_b0_c249 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n244 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 555 625 kl5Tree480_t1_b0_n244 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c245 chk_kl5Tree480_t1_b0_c246 chk_kl5Tree480_t1_b0_c247 chk_kl5Tree480_t1_b0_c248 chk_kl5Tree480_t1_b0_c249
private theorem chk_kl5Tree480_t1_b0_n219 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 3 55 125 kl5Tree480_t1_b0_n219 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_n220 chk_kl5Tree480_t1_b0_n226 chk_kl5Tree480_t1_b0_n232 chk_kl5Tree480_t1_b0_n238 chk_kl5Tree480_t1_b0_n244
private theorem chk_kl5Tree480_t1_b0_c252 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 80 3125 kl5Tree480_t1_b0_c252 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c253 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 705 3125 kl5Tree480_t1_b0_c253 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c254 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1330 3125 kl5Tree480_t1_b0_c254 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c255 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1955 3125 kl5Tree480_t1_b0_c255 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c256 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2580 3125 kl5Tree480_t1_b0_c256 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n251 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 80 625 kl5Tree480_t1_b0_n251 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c252 chk_kl5Tree480_t1_b0_c253 chk_kl5Tree480_t1_b0_c254 chk_kl5Tree480_t1_b0_c255 chk_kl5Tree480_t1_b0_c256
private theorem chk_kl5Tree480_t1_b0_c258 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 205 3125 kl5Tree480_t1_b0_c258 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c259 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 830 3125 kl5Tree480_t1_b0_c259 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c260 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1455 3125 kl5Tree480_t1_b0_c260 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c261 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2080 3125 kl5Tree480_t1_b0_c261 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c262 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2705 3125 kl5Tree480_t1_b0_c262 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n257 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 205 625 kl5Tree480_t1_b0_n257 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c258 chk_kl5Tree480_t1_b0_c259 chk_kl5Tree480_t1_b0_c260 chk_kl5Tree480_t1_b0_c261 chk_kl5Tree480_t1_b0_c262
private theorem chk_kl5Tree480_t1_b0_c264 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 330 3125 kl5Tree480_t1_b0_c264 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c265 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 955 3125 kl5Tree480_t1_b0_c265 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c266 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1580 3125 kl5Tree480_t1_b0_c266 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c267 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2205 3125 kl5Tree480_t1_b0_c267 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c268 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2830 3125 kl5Tree480_t1_b0_c268 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n263 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 330 625 kl5Tree480_t1_b0_n263 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c264 chk_kl5Tree480_t1_b0_c265 chk_kl5Tree480_t1_b0_c266 chk_kl5Tree480_t1_b0_c267 chk_kl5Tree480_t1_b0_c268
private theorem chk_kl5Tree480_t1_b0_c270 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 455 3125 kl5Tree480_t1_b0_c270 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c271 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1080 3125 kl5Tree480_t1_b0_c271 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c272 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1705 3125 kl5Tree480_t1_b0_c272 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c273 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2330 3125 kl5Tree480_t1_b0_c273 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c274 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2955 3125 kl5Tree480_t1_b0_c274 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n269 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 455 625 kl5Tree480_t1_b0_n269 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c270 chk_kl5Tree480_t1_b0_c271 chk_kl5Tree480_t1_b0_c272 chk_kl5Tree480_t1_b0_c273 chk_kl5Tree480_t1_b0_c274
private theorem chk_kl5Tree480_t1_b0_c276 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 580 3125 kl5Tree480_t1_b0_c276 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c277 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1205 3125 kl5Tree480_t1_b0_c277 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c278 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1830 3125 kl5Tree480_t1_b0_c278 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c279 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2455 3125 kl5Tree480_t1_b0_c279 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c280 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 3080 3125 kl5Tree480_t1_b0_c280 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n275 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 580 625 kl5Tree480_t1_b0_n275 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c276 chk_kl5Tree480_t1_b0_c277 chk_kl5Tree480_t1_b0_c278 chk_kl5Tree480_t1_b0_c279 chk_kl5Tree480_t1_b0_c280
private theorem chk_kl5Tree480_t1_b0_n250 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 3 80 125 kl5Tree480_t1_b0_n250 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_n251 chk_kl5Tree480_t1_b0_n257 chk_kl5Tree480_t1_b0_n263 chk_kl5Tree480_t1_b0_n269 chk_kl5Tree480_t1_b0_n275
private theorem chk_kl5Tree480_t1_b0_c283 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 105 3125 kl5Tree480_t1_b0_c283 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c284 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 730 3125 kl5Tree480_t1_b0_c284 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c285 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1355 3125 kl5Tree480_t1_b0_c285 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c286 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1980 3125 kl5Tree480_t1_b0_c286 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c287 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2605 3125 kl5Tree480_t1_b0_c287 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n282 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 105 625 kl5Tree480_t1_b0_n282 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c283 chk_kl5Tree480_t1_b0_c284 chk_kl5Tree480_t1_b0_c285 chk_kl5Tree480_t1_b0_c286 chk_kl5Tree480_t1_b0_c287
private theorem chk_kl5Tree480_t1_b0_c289 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 230 3125 kl5Tree480_t1_b0_c289 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c290 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 855 3125 kl5Tree480_t1_b0_c290 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c291 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1480 3125 kl5Tree480_t1_b0_c291 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c292 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2105 3125 kl5Tree480_t1_b0_c292 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c293 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2730 3125 kl5Tree480_t1_b0_c293 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n288 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 230 625 kl5Tree480_t1_b0_n288 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c289 chk_kl5Tree480_t1_b0_c290 chk_kl5Tree480_t1_b0_c291 chk_kl5Tree480_t1_b0_c292 chk_kl5Tree480_t1_b0_c293
private theorem chk_kl5Tree480_t1_b0_c295 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 355 3125 kl5Tree480_t1_b0_c295 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c296 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 980 3125 kl5Tree480_t1_b0_c296 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c297 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1605 3125 kl5Tree480_t1_b0_c297 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c298 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2230 3125 kl5Tree480_t1_b0_c298 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c299 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2855 3125 kl5Tree480_t1_b0_c299 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n294 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 355 625 kl5Tree480_t1_b0_n294 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c295 chk_kl5Tree480_t1_b0_c296 chk_kl5Tree480_t1_b0_c297 chk_kl5Tree480_t1_b0_c298 chk_kl5Tree480_t1_b0_c299
private theorem chk_kl5Tree480_t1_b0_c301 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 480 3125 kl5Tree480_t1_b0_c301 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c302 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1105 3125 kl5Tree480_t1_b0_c302 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c303 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1730 3125 kl5Tree480_t1_b0_c303 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c304 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2355 3125 kl5Tree480_t1_b0_c304 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c305 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2980 3125 kl5Tree480_t1_b0_c305 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n300 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 480 625 kl5Tree480_t1_b0_n300 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c301 chk_kl5Tree480_t1_b0_c302 chk_kl5Tree480_t1_b0_c303 chk_kl5Tree480_t1_b0_c304 chk_kl5Tree480_t1_b0_c305
private theorem chk_kl5Tree480_t1_b0_c307 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 605 3125 kl5Tree480_t1_b0_c307 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c308 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1230 3125 kl5Tree480_t1_b0_c308 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c309 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1855 3125 kl5Tree480_t1_b0_c309 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c310 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2480 3125 kl5Tree480_t1_b0_c310 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c311 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 3105 3125 kl5Tree480_t1_b0_c311 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n306 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 605 625 kl5Tree480_t1_b0_n306 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c307 chk_kl5Tree480_t1_b0_c308 chk_kl5Tree480_t1_b0_c309 chk_kl5Tree480_t1_b0_c310 chk_kl5Tree480_t1_b0_c311
private theorem chk_kl5Tree480_t1_b0_n281 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 3 105 125 kl5Tree480_t1_b0_n281 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_n282 chk_kl5Tree480_t1_b0_n288 chk_kl5Tree480_t1_b0_n294 chk_kl5Tree480_t1_b0_n300 chk_kl5Tree480_t1_b0_n306
private theorem chk_kl5Tree480_t1_b0_n156 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 2 5 25 kl5Tree480_t1_b0_n156 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_n157 chk_kl5Tree480_t1_b0_n188 chk_kl5Tree480_t1_b0_n219 chk_kl5Tree480_t1_b0_n250 chk_kl5Tree480_t1_b0_n281
private theorem chk_kl5Tree480_t1_b0_c315 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 10 3125 kl5Tree480_t1_b0_c315 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c316 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 635 3125 kl5Tree480_t1_b0_c316 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c317 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1260 3125 kl5Tree480_t1_b0_c317 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c318 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1885 3125 kl5Tree480_t1_b0_c318 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c319 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2510 3125 kl5Tree480_t1_b0_c319 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n314 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 10 625 kl5Tree480_t1_b0_n314 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c315 chk_kl5Tree480_t1_b0_c316 chk_kl5Tree480_t1_b0_c317 chk_kl5Tree480_t1_b0_c318 chk_kl5Tree480_t1_b0_c319
private theorem chk_kl5Tree480_t1_b0_c321 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 135 3125 kl5Tree480_t1_b0_c321 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c322 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 760 3125 kl5Tree480_t1_b0_c322 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c323 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1385 3125 kl5Tree480_t1_b0_c323 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c324 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2010 3125 kl5Tree480_t1_b0_c324 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c325 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2635 3125 kl5Tree480_t1_b0_c325 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n320 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 135 625 kl5Tree480_t1_b0_n320 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c321 chk_kl5Tree480_t1_b0_c322 chk_kl5Tree480_t1_b0_c323 chk_kl5Tree480_t1_b0_c324 chk_kl5Tree480_t1_b0_c325
private theorem chk_kl5Tree480_t1_b0_c327 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 260 3125 kl5Tree480_t1_b0_c327 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c328 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 885 3125 kl5Tree480_t1_b0_c328 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c329 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1510 3125 kl5Tree480_t1_b0_c329 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c330 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2135 3125 kl5Tree480_t1_b0_c330 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c331 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2760 3125 kl5Tree480_t1_b0_c331 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n326 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 260 625 kl5Tree480_t1_b0_n326 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c327 chk_kl5Tree480_t1_b0_c328 chk_kl5Tree480_t1_b0_c329 chk_kl5Tree480_t1_b0_c330 chk_kl5Tree480_t1_b0_c331
private theorem chk_kl5Tree480_t1_b0_c333 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 385 3125 kl5Tree480_t1_b0_c333 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c334 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1010 3125 kl5Tree480_t1_b0_c334 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c335 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1635 3125 kl5Tree480_t1_b0_c335 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c336 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2260 3125 kl5Tree480_t1_b0_c336 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c337 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2885 3125 kl5Tree480_t1_b0_c337 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n332 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 385 625 kl5Tree480_t1_b0_n332 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c333 chk_kl5Tree480_t1_b0_c334 chk_kl5Tree480_t1_b0_c335 chk_kl5Tree480_t1_b0_c336 chk_kl5Tree480_t1_b0_c337
private theorem chk_kl5Tree480_t1_b0_c339 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 510 3125 kl5Tree480_t1_b0_c339 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c340 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1135 3125 kl5Tree480_t1_b0_c340 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c341 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1760 3125 kl5Tree480_t1_b0_c341 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c342 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2385 3125 kl5Tree480_t1_b0_c342 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c343 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 3010 3125 kl5Tree480_t1_b0_c343 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n338 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 510 625 kl5Tree480_t1_b0_n338 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c339 chk_kl5Tree480_t1_b0_c340 chk_kl5Tree480_t1_b0_c341 chk_kl5Tree480_t1_b0_c342 chk_kl5Tree480_t1_b0_c343
private theorem chk_kl5Tree480_t1_b0_n313 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 3 10 125 kl5Tree480_t1_b0_n313 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_n314 chk_kl5Tree480_t1_b0_n320 chk_kl5Tree480_t1_b0_n326 chk_kl5Tree480_t1_b0_n332 chk_kl5Tree480_t1_b0_n338
private theorem chk_kl5Tree480_t1_b0_c346 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 35 3125 kl5Tree480_t1_b0_c346 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c347 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 660 3125 kl5Tree480_t1_b0_c347 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c348 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1285 3125 kl5Tree480_t1_b0_c348 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c349 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1910 3125 kl5Tree480_t1_b0_c349 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c350 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2535 3125 kl5Tree480_t1_b0_c350 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n345 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 35 625 kl5Tree480_t1_b0_n345 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c346 chk_kl5Tree480_t1_b0_c347 chk_kl5Tree480_t1_b0_c348 chk_kl5Tree480_t1_b0_c349 chk_kl5Tree480_t1_b0_c350
private theorem chk_kl5Tree480_t1_b0_c352 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 160 3125 kl5Tree480_t1_b0_c352 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c353 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 785 3125 kl5Tree480_t1_b0_c353 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c354 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1410 3125 kl5Tree480_t1_b0_c354 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c355 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2035 3125 kl5Tree480_t1_b0_c355 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c356 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2660 3125 kl5Tree480_t1_b0_c356 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n351 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 160 625 kl5Tree480_t1_b0_n351 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c352 chk_kl5Tree480_t1_b0_c353 chk_kl5Tree480_t1_b0_c354 chk_kl5Tree480_t1_b0_c355 chk_kl5Tree480_t1_b0_c356
private theorem chk_kl5Tree480_t1_b0_c358 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 285 3125 kl5Tree480_t1_b0_c358 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c359 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 910 3125 kl5Tree480_t1_b0_c359 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c360 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1535 3125 kl5Tree480_t1_b0_c360 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c361 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2160 3125 kl5Tree480_t1_b0_c361 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c362 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2785 3125 kl5Tree480_t1_b0_c362 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n357 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 285 625 kl5Tree480_t1_b0_n357 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c358 chk_kl5Tree480_t1_b0_c359 chk_kl5Tree480_t1_b0_c360 chk_kl5Tree480_t1_b0_c361 chk_kl5Tree480_t1_b0_c362
private theorem chk_kl5Tree480_t1_b0_c364 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 410 3125 kl5Tree480_t1_b0_c364 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c365 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1035 3125 kl5Tree480_t1_b0_c365 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c366 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1660 3125 kl5Tree480_t1_b0_c366 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c367 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2285 3125 kl5Tree480_t1_b0_c367 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c368 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2910 3125 kl5Tree480_t1_b0_c368 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n363 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 410 625 kl5Tree480_t1_b0_n363 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c364 chk_kl5Tree480_t1_b0_c365 chk_kl5Tree480_t1_b0_c366 chk_kl5Tree480_t1_b0_c367 chk_kl5Tree480_t1_b0_c368
private theorem chk_kl5Tree480_t1_b0_c370 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 535 3125 kl5Tree480_t1_b0_c370 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c371 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1160 3125 kl5Tree480_t1_b0_c371 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c372 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1785 3125 kl5Tree480_t1_b0_c372 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c373 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2410 3125 kl5Tree480_t1_b0_c373 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c374 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 3035 3125 kl5Tree480_t1_b0_c374 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n369 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 535 625 kl5Tree480_t1_b0_n369 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c370 chk_kl5Tree480_t1_b0_c371 chk_kl5Tree480_t1_b0_c372 chk_kl5Tree480_t1_b0_c373 chk_kl5Tree480_t1_b0_c374
private theorem chk_kl5Tree480_t1_b0_n344 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 3 35 125 kl5Tree480_t1_b0_n344 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_n345 chk_kl5Tree480_t1_b0_n351 chk_kl5Tree480_t1_b0_n357 chk_kl5Tree480_t1_b0_n363 chk_kl5Tree480_t1_b0_n369
private theorem chk_kl5Tree480_t1_b0_c377 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 60 3125 kl5Tree480_t1_b0_c377 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c378 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 685 3125 kl5Tree480_t1_b0_c378 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c379 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1310 3125 kl5Tree480_t1_b0_c379 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c380 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1935 3125 kl5Tree480_t1_b0_c380 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c381 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2560 3125 kl5Tree480_t1_b0_c381 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n376 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 60 625 kl5Tree480_t1_b0_n376 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c377 chk_kl5Tree480_t1_b0_c378 chk_kl5Tree480_t1_b0_c379 chk_kl5Tree480_t1_b0_c380 chk_kl5Tree480_t1_b0_c381
private theorem chk_kl5Tree480_t1_b0_c383 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 185 3125 kl5Tree480_t1_b0_c383 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c384 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 810 3125 kl5Tree480_t1_b0_c384 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c385 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1435 3125 kl5Tree480_t1_b0_c385 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c386 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2060 3125 kl5Tree480_t1_b0_c386 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c387 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2685 3125 kl5Tree480_t1_b0_c387 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n382 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 185 625 kl5Tree480_t1_b0_n382 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c383 chk_kl5Tree480_t1_b0_c384 chk_kl5Tree480_t1_b0_c385 chk_kl5Tree480_t1_b0_c386 chk_kl5Tree480_t1_b0_c387
private theorem chk_kl5Tree480_t1_b0_c389 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 310 3125 kl5Tree480_t1_b0_c389 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c390 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 935 3125 kl5Tree480_t1_b0_c390 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c391 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1560 3125 kl5Tree480_t1_b0_c391 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c392 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2185 3125 kl5Tree480_t1_b0_c392 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c393 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2810 3125 kl5Tree480_t1_b0_c393 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n388 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 310 625 kl5Tree480_t1_b0_n388 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c389 chk_kl5Tree480_t1_b0_c390 chk_kl5Tree480_t1_b0_c391 chk_kl5Tree480_t1_b0_c392 chk_kl5Tree480_t1_b0_c393
private theorem chk_kl5Tree480_t1_b0_c395 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 435 3125 kl5Tree480_t1_b0_c395 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c396 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1060 3125 kl5Tree480_t1_b0_c396 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c397 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1685 3125 kl5Tree480_t1_b0_c397 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c398 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2310 3125 kl5Tree480_t1_b0_c398 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c399 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2935 3125 kl5Tree480_t1_b0_c399 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n394 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 435 625 kl5Tree480_t1_b0_n394 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c395 chk_kl5Tree480_t1_b0_c396 chk_kl5Tree480_t1_b0_c397 chk_kl5Tree480_t1_b0_c398 chk_kl5Tree480_t1_b0_c399
private theorem chk_kl5Tree480_t1_b0_c401 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 560 3125 kl5Tree480_t1_b0_c401 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c402 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1185 3125 kl5Tree480_t1_b0_c402 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c403 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1810 3125 kl5Tree480_t1_b0_c403 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c404 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2435 3125 kl5Tree480_t1_b0_c404 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c405 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 3060 3125 kl5Tree480_t1_b0_c405 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n400 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 560 625 kl5Tree480_t1_b0_n400 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c401 chk_kl5Tree480_t1_b0_c402 chk_kl5Tree480_t1_b0_c403 chk_kl5Tree480_t1_b0_c404 chk_kl5Tree480_t1_b0_c405
private theorem chk_kl5Tree480_t1_b0_n375 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 3 60 125 kl5Tree480_t1_b0_n375 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_n376 chk_kl5Tree480_t1_b0_n382 chk_kl5Tree480_t1_b0_n388 chk_kl5Tree480_t1_b0_n394 chk_kl5Tree480_t1_b0_n400
private theorem chk_kl5Tree480_t1_b0_c408 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 85 3125 kl5Tree480_t1_b0_c408 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c409 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 710 3125 kl5Tree480_t1_b0_c409 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c410 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1335 3125 kl5Tree480_t1_b0_c410 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c411 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1960 3125 kl5Tree480_t1_b0_c411 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c412 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2585 3125 kl5Tree480_t1_b0_c412 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n407 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 85 625 kl5Tree480_t1_b0_n407 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c408 chk_kl5Tree480_t1_b0_c409 chk_kl5Tree480_t1_b0_c410 chk_kl5Tree480_t1_b0_c411 chk_kl5Tree480_t1_b0_c412
private theorem chk_kl5Tree480_t1_b0_c414 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 210 3125 kl5Tree480_t1_b0_c414 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c415 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 835 3125 kl5Tree480_t1_b0_c415 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c416 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1460 3125 kl5Tree480_t1_b0_c416 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c417 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2085 3125 kl5Tree480_t1_b0_c417 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c418 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2710 3125 kl5Tree480_t1_b0_c418 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n413 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 210 625 kl5Tree480_t1_b0_n413 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c414 chk_kl5Tree480_t1_b0_c415 chk_kl5Tree480_t1_b0_c416 chk_kl5Tree480_t1_b0_c417 chk_kl5Tree480_t1_b0_c418
private theorem chk_kl5Tree480_t1_b0_c420 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 335 3125 kl5Tree480_t1_b0_c420 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c421 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 960 3125 kl5Tree480_t1_b0_c421 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c422 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1585 3125 kl5Tree480_t1_b0_c422 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c423 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2210 3125 kl5Tree480_t1_b0_c423 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c424 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2835 3125 kl5Tree480_t1_b0_c424 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n419 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 335 625 kl5Tree480_t1_b0_n419 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c420 chk_kl5Tree480_t1_b0_c421 chk_kl5Tree480_t1_b0_c422 chk_kl5Tree480_t1_b0_c423 chk_kl5Tree480_t1_b0_c424
private theorem chk_kl5Tree480_t1_b0_c426 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 460 3125 kl5Tree480_t1_b0_c426 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c427 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1085 3125 kl5Tree480_t1_b0_c427 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c428 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1710 3125 kl5Tree480_t1_b0_c428 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c429 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2335 3125 kl5Tree480_t1_b0_c429 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c430 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2960 3125 kl5Tree480_t1_b0_c430 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n425 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 460 625 kl5Tree480_t1_b0_n425 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c426 chk_kl5Tree480_t1_b0_c427 chk_kl5Tree480_t1_b0_c428 chk_kl5Tree480_t1_b0_c429 chk_kl5Tree480_t1_b0_c430
private theorem chk_kl5Tree480_t1_b0_c432 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 585 3125 kl5Tree480_t1_b0_c432 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c433 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1210 3125 kl5Tree480_t1_b0_c433 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c434 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1835 3125 kl5Tree480_t1_b0_c434 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c435 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2460 3125 kl5Tree480_t1_b0_c435 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c436 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 3085 3125 kl5Tree480_t1_b0_c436 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n431 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 585 625 kl5Tree480_t1_b0_n431 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c432 chk_kl5Tree480_t1_b0_c433 chk_kl5Tree480_t1_b0_c434 chk_kl5Tree480_t1_b0_c435 chk_kl5Tree480_t1_b0_c436
private theorem chk_kl5Tree480_t1_b0_n406 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 3 85 125 kl5Tree480_t1_b0_n406 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_n407 chk_kl5Tree480_t1_b0_n413 chk_kl5Tree480_t1_b0_n419 chk_kl5Tree480_t1_b0_n425 chk_kl5Tree480_t1_b0_n431
private theorem chk_kl5Tree480_t1_b0_c439 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 110 3125 kl5Tree480_t1_b0_c439 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c440 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 735 3125 kl5Tree480_t1_b0_c440 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c441 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1360 3125 kl5Tree480_t1_b0_c441 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c442 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1985 3125 kl5Tree480_t1_b0_c442 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c443 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2610 3125 kl5Tree480_t1_b0_c443 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n438 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 110 625 kl5Tree480_t1_b0_n438 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c439 chk_kl5Tree480_t1_b0_c440 chk_kl5Tree480_t1_b0_c441 chk_kl5Tree480_t1_b0_c442 chk_kl5Tree480_t1_b0_c443
private theorem chk_kl5Tree480_t1_b0_c445 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 235 3125 kl5Tree480_t1_b0_c445 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c446 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 860 3125 kl5Tree480_t1_b0_c446 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c447 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1485 3125 kl5Tree480_t1_b0_c447 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c448 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2110 3125 kl5Tree480_t1_b0_c448 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c449 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2735 3125 kl5Tree480_t1_b0_c449 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n444 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 235 625 kl5Tree480_t1_b0_n444 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c445 chk_kl5Tree480_t1_b0_c446 chk_kl5Tree480_t1_b0_c447 chk_kl5Tree480_t1_b0_c448 chk_kl5Tree480_t1_b0_c449
private theorem chk_kl5Tree480_t1_b0_c451 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 360 3125 kl5Tree480_t1_b0_c451 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c452 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 985 3125 kl5Tree480_t1_b0_c452 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c453 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1610 3125 kl5Tree480_t1_b0_c453 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c454 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2235 3125 kl5Tree480_t1_b0_c454 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c455 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2860 3125 kl5Tree480_t1_b0_c455 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n450 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 360 625 kl5Tree480_t1_b0_n450 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c451 chk_kl5Tree480_t1_b0_c452 chk_kl5Tree480_t1_b0_c453 chk_kl5Tree480_t1_b0_c454 chk_kl5Tree480_t1_b0_c455
private theorem chk_kl5Tree480_t1_b0_c457 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 485 3125 kl5Tree480_t1_b0_c457 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c458 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1110 3125 kl5Tree480_t1_b0_c458 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c459 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1735 3125 kl5Tree480_t1_b0_c459 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c460 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2360 3125 kl5Tree480_t1_b0_c460 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c461 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2985 3125 kl5Tree480_t1_b0_c461 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n456 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 485 625 kl5Tree480_t1_b0_n456 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c457 chk_kl5Tree480_t1_b0_c458 chk_kl5Tree480_t1_b0_c459 chk_kl5Tree480_t1_b0_c460 chk_kl5Tree480_t1_b0_c461
private theorem chk_kl5Tree480_t1_b0_c463 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 610 3125 kl5Tree480_t1_b0_c463 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c464 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1235 3125 kl5Tree480_t1_b0_c464 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c465 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1860 3125 kl5Tree480_t1_b0_c465 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c466 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2485 3125 kl5Tree480_t1_b0_c466 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c467 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 3110 3125 kl5Tree480_t1_b0_c467 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n462 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 610 625 kl5Tree480_t1_b0_n462 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c463 chk_kl5Tree480_t1_b0_c464 chk_kl5Tree480_t1_b0_c465 chk_kl5Tree480_t1_b0_c466 chk_kl5Tree480_t1_b0_c467
private theorem chk_kl5Tree480_t1_b0_n437 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 3 110 125 kl5Tree480_t1_b0_n437 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_n438 chk_kl5Tree480_t1_b0_n444 chk_kl5Tree480_t1_b0_n450 chk_kl5Tree480_t1_b0_n456 chk_kl5Tree480_t1_b0_n462
private theorem chk_kl5Tree480_t1_b0_n312 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 2 10 25 kl5Tree480_t1_b0_n312 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_n313 chk_kl5Tree480_t1_b0_n344 chk_kl5Tree480_t1_b0_n375 chk_kl5Tree480_t1_b0_n406 chk_kl5Tree480_t1_b0_n437
private theorem chk_kl5Tree480_t1_b0_c471 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 15 3125 kl5Tree480_t1_b0_c471 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c472 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 640 3125 kl5Tree480_t1_b0_c472 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c473 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1265 3125 kl5Tree480_t1_b0_c473 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c474 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1890 3125 kl5Tree480_t1_b0_c474 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c475 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2515 3125 kl5Tree480_t1_b0_c475 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n470 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 15 625 kl5Tree480_t1_b0_n470 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c471 chk_kl5Tree480_t1_b0_c472 chk_kl5Tree480_t1_b0_c473 chk_kl5Tree480_t1_b0_c474 chk_kl5Tree480_t1_b0_c475
private theorem chk_kl5Tree480_t1_b0_c477 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 140 3125 kl5Tree480_t1_b0_c477 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c478 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 765 3125 kl5Tree480_t1_b0_c478 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c479 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1390 3125 kl5Tree480_t1_b0_c479 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c480 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2015 3125 kl5Tree480_t1_b0_c480 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c481 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2640 3125 kl5Tree480_t1_b0_c481 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n476 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 140 625 kl5Tree480_t1_b0_n476 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c477 chk_kl5Tree480_t1_b0_c478 chk_kl5Tree480_t1_b0_c479 chk_kl5Tree480_t1_b0_c480 chk_kl5Tree480_t1_b0_c481
private theorem chk_kl5Tree480_t1_b0_c483 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 265 3125 kl5Tree480_t1_b0_c483 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c484 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 890 3125 kl5Tree480_t1_b0_c484 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c485 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1515 3125 kl5Tree480_t1_b0_c485 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c486 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2140 3125 kl5Tree480_t1_b0_c486 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c487 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2765 3125 kl5Tree480_t1_b0_c487 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n482 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 265 625 kl5Tree480_t1_b0_n482 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c483 chk_kl5Tree480_t1_b0_c484 chk_kl5Tree480_t1_b0_c485 chk_kl5Tree480_t1_b0_c486 chk_kl5Tree480_t1_b0_c487
private theorem chk_kl5Tree480_t1_b0_c489 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 390 3125 kl5Tree480_t1_b0_c489 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c490 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1015 3125 kl5Tree480_t1_b0_c490 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c491 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1640 3125 kl5Tree480_t1_b0_c491 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c492 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2265 3125 kl5Tree480_t1_b0_c492 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c493 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2890 3125 kl5Tree480_t1_b0_c493 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n488 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 390 625 kl5Tree480_t1_b0_n488 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c489 chk_kl5Tree480_t1_b0_c490 chk_kl5Tree480_t1_b0_c491 chk_kl5Tree480_t1_b0_c492 chk_kl5Tree480_t1_b0_c493
private theorem chk_kl5Tree480_t1_b0_c495 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 515 3125 kl5Tree480_t1_b0_c495 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c496 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1140 3125 kl5Tree480_t1_b0_c496 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c497 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1765 3125 kl5Tree480_t1_b0_c497 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c498 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2390 3125 kl5Tree480_t1_b0_c498 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c499 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 3015 3125 kl5Tree480_t1_b0_c499 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n494 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 515 625 kl5Tree480_t1_b0_n494 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c495 chk_kl5Tree480_t1_b0_c496 chk_kl5Tree480_t1_b0_c497 chk_kl5Tree480_t1_b0_c498 chk_kl5Tree480_t1_b0_c499
private theorem chk_kl5Tree480_t1_b0_n469 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 3 15 125 kl5Tree480_t1_b0_n469 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_n470 chk_kl5Tree480_t1_b0_n476 chk_kl5Tree480_t1_b0_n482 chk_kl5Tree480_t1_b0_n488 chk_kl5Tree480_t1_b0_n494
private theorem chk_kl5Tree480_t1_b0_c502 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 40 3125 kl5Tree480_t1_b0_c502 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c503 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 665 3125 kl5Tree480_t1_b0_c503 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c504 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1290 3125 kl5Tree480_t1_b0_c504 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c505 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1915 3125 kl5Tree480_t1_b0_c505 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c506 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2540 3125 kl5Tree480_t1_b0_c506 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n501 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 40 625 kl5Tree480_t1_b0_n501 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c502 chk_kl5Tree480_t1_b0_c503 chk_kl5Tree480_t1_b0_c504 chk_kl5Tree480_t1_b0_c505 chk_kl5Tree480_t1_b0_c506
private theorem chk_kl5Tree480_t1_b0_c508 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 165 3125 kl5Tree480_t1_b0_c508 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c509 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 790 3125 kl5Tree480_t1_b0_c509 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c510 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1415 3125 kl5Tree480_t1_b0_c510 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c511 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2040 3125 kl5Tree480_t1_b0_c511 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c512 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2665 3125 kl5Tree480_t1_b0_c512 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n507 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 165 625 kl5Tree480_t1_b0_n507 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c508 chk_kl5Tree480_t1_b0_c509 chk_kl5Tree480_t1_b0_c510 chk_kl5Tree480_t1_b0_c511 chk_kl5Tree480_t1_b0_c512
private theorem chk_kl5Tree480_t1_b0_c514 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 290 3125 kl5Tree480_t1_b0_c514 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c515 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 915 3125 kl5Tree480_t1_b0_c515 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c516 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1540 3125 kl5Tree480_t1_b0_c516 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c517 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2165 3125 kl5Tree480_t1_b0_c517 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c518 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2790 3125 kl5Tree480_t1_b0_c518 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n513 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 290 625 kl5Tree480_t1_b0_n513 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c514 chk_kl5Tree480_t1_b0_c515 chk_kl5Tree480_t1_b0_c516 chk_kl5Tree480_t1_b0_c517 chk_kl5Tree480_t1_b0_c518
private theorem chk_kl5Tree480_t1_b0_c520 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 415 3125 kl5Tree480_t1_b0_c520 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c521 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1040 3125 kl5Tree480_t1_b0_c521 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c522 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1665 3125 kl5Tree480_t1_b0_c522 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c523 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2290 3125 kl5Tree480_t1_b0_c523 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c524 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2915 3125 kl5Tree480_t1_b0_c524 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n519 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 415 625 kl5Tree480_t1_b0_n519 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c520 chk_kl5Tree480_t1_b0_c521 chk_kl5Tree480_t1_b0_c522 chk_kl5Tree480_t1_b0_c523 chk_kl5Tree480_t1_b0_c524
private theorem chk_kl5Tree480_t1_b0_c526 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 540 3125 kl5Tree480_t1_b0_c526 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c527 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1165 3125 kl5Tree480_t1_b0_c527 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c528 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1790 3125 kl5Tree480_t1_b0_c528 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c529 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2415 3125 kl5Tree480_t1_b0_c529 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c530 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 3040 3125 kl5Tree480_t1_b0_c530 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n525 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 540 625 kl5Tree480_t1_b0_n525 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c526 chk_kl5Tree480_t1_b0_c527 chk_kl5Tree480_t1_b0_c528 chk_kl5Tree480_t1_b0_c529 chk_kl5Tree480_t1_b0_c530
private theorem chk_kl5Tree480_t1_b0_n500 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 3 40 125 kl5Tree480_t1_b0_n500 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_n501 chk_kl5Tree480_t1_b0_n507 chk_kl5Tree480_t1_b0_n513 chk_kl5Tree480_t1_b0_n519 chk_kl5Tree480_t1_b0_n525
private theorem chk_kl5Tree480_t1_b0_c533 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 65 3125 kl5Tree480_t1_b0_c533 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c534 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 690 3125 kl5Tree480_t1_b0_c534 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c535 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1315 3125 kl5Tree480_t1_b0_c535 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c536 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1940 3125 kl5Tree480_t1_b0_c536 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c537 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2565 3125 kl5Tree480_t1_b0_c537 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n532 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 65 625 kl5Tree480_t1_b0_n532 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c533 chk_kl5Tree480_t1_b0_c534 chk_kl5Tree480_t1_b0_c535 chk_kl5Tree480_t1_b0_c536 chk_kl5Tree480_t1_b0_c537
private theorem chk_kl5Tree480_t1_b0_c539 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 190 3125 kl5Tree480_t1_b0_c539 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c540 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 815 3125 kl5Tree480_t1_b0_c540 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c541 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1440 3125 kl5Tree480_t1_b0_c541 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c542 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2065 3125 kl5Tree480_t1_b0_c542 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c543 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2690 3125 kl5Tree480_t1_b0_c543 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n538 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 190 625 kl5Tree480_t1_b0_n538 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c539 chk_kl5Tree480_t1_b0_c540 chk_kl5Tree480_t1_b0_c541 chk_kl5Tree480_t1_b0_c542 chk_kl5Tree480_t1_b0_c543
private theorem chk_kl5Tree480_t1_b0_c545 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 315 3125 kl5Tree480_t1_b0_c545 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c546 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 940 3125 kl5Tree480_t1_b0_c546 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c547 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1565 3125 kl5Tree480_t1_b0_c547 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c548 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2190 3125 kl5Tree480_t1_b0_c548 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c549 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2815 3125 kl5Tree480_t1_b0_c549 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n544 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 315 625 kl5Tree480_t1_b0_n544 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c545 chk_kl5Tree480_t1_b0_c546 chk_kl5Tree480_t1_b0_c547 chk_kl5Tree480_t1_b0_c548 chk_kl5Tree480_t1_b0_c549
private theorem chk_kl5Tree480_t1_b0_c551 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 440 3125 kl5Tree480_t1_b0_c551 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c552 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1065 3125 kl5Tree480_t1_b0_c552 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c553 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1690 3125 kl5Tree480_t1_b0_c553 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c554 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2315 3125 kl5Tree480_t1_b0_c554 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c555 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2940 3125 kl5Tree480_t1_b0_c555 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n550 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 440 625 kl5Tree480_t1_b0_n550 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c551 chk_kl5Tree480_t1_b0_c552 chk_kl5Tree480_t1_b0_c553 chk_kl5Tree480_t1_b0_c554 chk_kl5Tree480_t1_b0_c555
private theorem chk_kl5Tree480_t1_b0_c557 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 565 3125 kl5Tree480_t1_b0_c557 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c558 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1190 3125 kl5Tree480_t1_b0_c558 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c559 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1815 3125 kl5Tree480_t1_b0_c559 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c560 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2440 3125 kl5Tree480_t1_b0_c560 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c561 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 3065 3125 kl5Tree480_t1_b0_c561 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n556 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 565 625 kl5Tree480_t1_b0_n556 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c557 chk_kl5Tree480_t1_b0_c558 chk_kl5Tree480_t1_b0_c559 chk_kl5Tree480_t1_b0_c560 chk_kl5Tree480_t1_b0_c561
private theorem chk_kl5Tree480_t1_b0_n531 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 3 65 125 kl5Tree480_t1_b0_n531 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_n532 chk_kl5Tree480_t1_b0_n538 chk_kl5Tree480_t1_b0_n544 chk_kl5Tree480_t1_b0_n550 chk_kl5Tree480_t1_b0_n556
private theorem chk_kl5Tree480_t1_b0_c564 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 90 3125 kl5Tree480_t1_b0_c564 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c565 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 715 3125 kl5Tree480_t1_b0_c565 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c566 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1340 3125 kl5Tree480_t1_b0_c566 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c567 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1965 3125 kl5Tree480_t1_b0_c567 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c568 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2590 3125 kl5Tree480_t1_b0_c568 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n563 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 90 625 kl5Tree480_t1_b0_n563 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c564 chk_kl5Tree480_t1_b0_c565 chk_kl5Tree480_t1_b0_c566 chk_kl5Tree480_t1_b0_c567 chk_kl5Tree480_t1_b0_c568
private theorem chk_kl5Tree480_t1_b0_c570 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 215 3125 kl5Tree480_t1_b0_c570 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c571 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 840 3125 kl5Tree480_t1_b0_c571 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c572 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1465 3125 kl5Tree480_t1_b0_c572 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c573 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2090 3125 kl5Tree480_t1_b0_c573 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c574 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2715 3125 kl5Tree480_t1_b0_c574 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n569 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 215 625 kl5Tree480_t1_b0_n569 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c570 chk_kl5Tree480_t1_b0_c571 chk_kl5Tree480_t1_b0_c572 chk_kl5Tree480_t1_b0_c573 chk_kl5Tree480_t1_b0_c574
private theorem chk_kl5Tree480_t1_b0_c576 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 340 3125 kl5Tree480_t1_b0_c576 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c577 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 965 3125 kl5Tree480_t1_b0_c577 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c578 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1590 3125 kl5Tree480_t1_b0_c578 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c579 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2215 3125 kl5Tree480_t1_b0_c579 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c580 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2840 3125 kl5Tree480_t1_b0_c580 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n575 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 340 625 kl5Tree480_t1_b0_n575 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c576 chk_kl5Tree480_t1_b0_c577 chk_kl5Tree480_t1_b0_c578 chk_kl5Tree480_t1_b0_c579 chk_kl5Tree480_t1_b0_c580
private theorem chk_kl5Tree480_t1_b0_c582 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 465 3125 kl5Tree480_t1_b0_c582 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c583 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1090 3125 kl5Tree480_t1_b0_c583 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c584 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1715 3125 kl5Tree480_t1_b0_c584 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c585 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2340 3125 kl5Tree480_t1_b0_c585 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c586 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2965 3125 kl5Tree480_t1_b0_c586 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n581 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 465 625 kl5Tree480_t1_b0_n581 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c582 chk_kl5Tree480_t1_b0_c583 chk_kl5Tree480_t1_b0_c584 chk_kl5Tree480_t1_b0_c585 chk_kl5Tree480_t1_b0_c586
private theorem chk_kl5Tree480_t1_b0_c588 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 590 3125 kl5Tree480_t1_b0_c588 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c589 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1215 3125 kl5Tree480_t1_b0_c589 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c590 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1840 3125 kl5Tree480_t1_b0_c590 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c591 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2465 3125 kl5Tree480_t1_b0_c591 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c592 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 3090 3125 kl5Tree480_t1_b0_c592 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n587 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 590 625 kl5Tree480_t1_b0_n587 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c588 chk_kl5Tree480_t1_b0_c589 chk_kl5Tree480_t1_b0_c590 chk_kl5Tree480_t1_b0_c591 chk_kl5Tree480_t1_b0_c592
private theorem chk_kl5Tree480_t1_b0_n562 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 3 90 125 kl5Tree480_t1_b0_n562 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_n563 chk_kl5Tree480_t1_b0_n569 chk_kl5Tree480_t1_b0_n575 chk_kl5Tree480_t1_b0_n581 chk_kl5Tree480_t1_b0_n587
private theorem chk_kl5Tree480_t1_b0_c595 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 115 3125 kl5Tree480_t1_b0_c595 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c596 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 740 3125 kl5Tree480_t1_b0_c596 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c597 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1365 3125 kl5Tree480_t1_b0_c597 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c598 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1990 3125 kl5Tree480_t1_b0_c598 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c599 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2615 3125 kl5Tree480_t1_b0_c599 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n594 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 115 625 kl5Tree480_t1_b0_n594 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c595 chk_kl5Tree480_t1_b0_c596 chk_kl5Tree480_t1_b0_c597 chk_kl5Tree480_t1_b0_c598 chk_kl5Tree480_t1_b0_c599
private theorem chk_kl5Tree480_t1_b0_c601 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 240 3125 kl5Tree480_t1_b0_c601 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c602 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 865 3125 kl5Tree480_t1_b0_c602 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c603 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1490 3125 kl5Tree480_t1_b0_c603 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c604 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2115 3125 kl5Tree480_t1_b0_c604 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c605 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2740 3125 kl5Tree480_t1_b0_c605 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n600 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 240 625 kl5Tree480_t1_b0_n600 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c601 chk_kl5Tree480_t1_b0_c602 chk_kl5Tree480_t1_b0_c603 chk_kl5Tree480_t1_b0_c604 chk_kl5Tree480_t1_b0_c605
private theorem chk_kl5Tree480_t1_b0_c607 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 365 3125 kl5Tree480_t1_b0_c607 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c608 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 990 3125 kl5Tree480_t1_b0_c608 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c609 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1615 3125 kl5Tree480_t1_b0_c609 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c610 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2240 3125 kl5Tree480_t1_b0_c610 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c611 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2865 3125 kl5Tree480_t1_b0_c611 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n606 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 365 625 kl5Tree480_t1_b0_n606 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c607 chk_kl5Tree480_t1_b0_c608 chk_kl5Tree480_t1_b0_c609 chk_kl5Tree480_t1_b0_c610 chk_kl5Tree480_t1_b0_c611
private theorem chk_kl5Tree480_t1_b0_c613 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 490 3125 kl5Tree480_t1_b0_c613 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c614 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1115 3125 kl5Tree480_t1_b0_c614 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c615 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1740 3125 kl5Tree480_t1_b0_c615 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c616 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2365 3125 kl5Tree480_t1_b0_c616 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c617 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2990 3125 kl5Tree480_t1_b0_c617 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n612 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 490 625 kl5Tree480_t1_b0_n612 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c613 chk_kl5Tree480_t1_b0_c614 chk_kl5Tree480_t1_b0_c615 chk_kl5Tree480_t1_b0_c616 chk_kl5Tree480_t1_b0_c617
private theorem chk_kl5Tree480_t1_b0_c619 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 615 3125 kl5Tree480_t1_b0_c619 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c620 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1240 3125 kl5Tree480_t1_b0_c620 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c621 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1865 3125 kl5Tree480_t1_b0_c621 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c622 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2490 3125 kl5Tree480_t1_b0_c622 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c623 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 3115 3125 kl5Tree480_t1_b0_c623 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n618 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 615 625 kl5Tree480_t1_b0_n618 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c619 chk_kl5Tree480_t1_b0_c620 chk_kl5Tree480_t1_b0_c621 chk_kl5Tree480_t1_b0_c622 chk_kl5Tree480_t1_b0_c623
private theorem chk_kl5Tree480_t1_b0_n593 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 3 115 125 kl5Tree480_t1_b0_n593 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_n594 chk_kl5Tree480_t1_b0_n600 chk_kl5Tree480_t1_b0_n606 chk_kl5Tree480_t1_b0_n612 chk_kl5Tree480_t1_b0_n618
private theorem chk_kl5Tree480_t1_b0_n468 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 2 15 25 kl5Tree480_t1_b0_n468 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_n469 chk_kl5Tree480_t1_b0_n500 chk_kl5Tree480_t1_b0_n531 chk_kl5Tree480_t1_b0_n562 chk_kl5Tree480_t1_b0_n593
private theorem chk_kl5Tree480_t1_b0_c627 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 20 3125 kl5Tree480_t1_b0_c627 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c628 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 645 3125 kl5Tree480_t1_b0_c628 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c629 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1270 3125 kl5Tree480_t1_b0_c629 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c630 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1895 3125 kl5Tree480_t1_b0_c630 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c631 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2520 3125 kl5Tree480_t1_b0_c631 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n626 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 20 625 kl5Tree480_t1_b0_n626 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c627 chk_kl5Tree480_t1_b0_c628 chk_kl5Tree480_t1_b0_c629 chk_kl5Tree480_t1_b0_c630 chk_kl5Tree480_t1_b0_c631
private theorem chk_kl5Tree480_t1_b0_c633 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 145 3125 kl5Tree480_t1_b0_c633 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c634 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 770 3125 kl5Tree480_t1_b0_c634 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c635 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1395 3125 kl5Tree480_t1_b0_c635 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c636 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2020 3125 kl5Tree480_t1_b0_c636 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c637 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2645 3125 kl5Tree480_t1_b0_c637 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n632 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 145 625 kl5Tree480_t1_b0_n632 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c633 chk_kl5Tree480_t1_b0_c634 chk_kl5Tree480_t1_b0_c635 chk_kl5Tree480_t1_b0_c636 chk_kl5Tree480_t1_b0_c637
private theorem chk_kl5Tree480_t1_b0_c639 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 270 3125 kl5Tree480_t1_b0_c639 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c640 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 895 3125 kl5Tree480_t1_b0_c640 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c641 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1520 3125 kl5Tree480_t1_b0_c641 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c642 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2145 3125 kl5Tree480_t1_b0_c642 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c643 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2770 3125 kl5Tree480_t1_b0_c643 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n638 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 270 625 kl5Tree480_t1_b0_n638 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c639 chk_kl5Tree480_t1_b0_c640 chk_kl5Tree480_t1_b0_c641 chk_kl5Tree480_t1_b0_c642 chk_kl5Tree480_t1_b0_c643
private theorem chk_kl5Tree480_t1_b0_c645 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 395 3125 kl5Tree480_t1_b0_c645 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c646 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1020 3125 kl5Tree480_t1_b0_c646 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c647 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1645 3125 kl5Tree480_t1_b0_c647 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c648 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2270 3125 kl5Tree480_t1_b0_c648 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c649 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2895 3125 kl5Tree480_t1_b0_c649 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n644 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 395 625 kl5Tree480_t1_b0_n644 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c645 chk_kl5Tree480_t1_b0_c646 chk_kl5Tree480_t1_b0_c647 chk_kl5Tree480_t1_b0_c648 chk_kl5Tree480_t1_b0_c649
private theorem chk_kl5Tree480_t1_b0_c651 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 520 3125 kl5Tree480_t1_b0_c651 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c652 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1145 3125 kl5Tree480_t1_b0_c652 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c653 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1770 3125 kl5Tree480_t1_b0_c653 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c654 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2395 3125 kl5Tree480_t1_b0_c654 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c655 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 3020 3125 kl5Tree480_t1_b0_c655 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n650 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 520 625 kl5Tree480_t1_b0_n650 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c651 chk_kl5Tree480_t1_b0_c652 chk_kl5Tree480_t1_b0_c653 chk_kl5Tree480_t1_b0_c654 chk_kl5Tree480_t1_b0_c655
private theorem chk_kl5Tree480_t1_b0_n625 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 3 20 125 kl5Tree480_t1_b0_n625 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_n626 chk_kl5Tree480_t1_b0_n632 chk_kl5Tree480_t1_b0_n638 chk_kl5Tree480_t1_b0_n644 chk_kl5Tree480_t1_b0_n650
private theorem chk_kl5Tree480_t1_b0_c658 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 45 3125 kl5Tree480_t1_b0_c658 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c659 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 670 3125 kl5Tree480_t1_b0_c659 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c660 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1295 3125 kl5Tree480_t1_b0_c660 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c661 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1920 3125 kl5Tree480_t1_b0_c661 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c662 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2545 3125 kl5Tree480_t1_b0_c662 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n657 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 45 625 kl5Tree480_t1_b0_n657 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c658 chk_kl5Tree480_t1_b0_c659 chk_kl5Tree480_t1_b0_c660 chk_kl5Tree480_t1_b0_c661 chk_kl5Tree480_t1_b0_c662
private theorem chk_kl5Tree480_t1_b0_c664 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 170 3125 kl5Tree480_t1_b0_c664 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c665 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 795 3125 kl5Tree480_t1_b0_c665 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c666 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1420 3125 kl5Tree480_t1_b0_c666 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c667 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2045 3125 kl5Tree480_t1_b0_c667 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c668 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2670 3125 kl5Tree480_t1_b0_c668 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n663 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 170 625 kl5Tree480_t1_b0_n663 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c664 chk_kl5Tree480_t1_b0_c665 chk_kl5Tree480_t1_b0_c666 chk_kl5Tree480_t1_b0_c667 chk_kl5Tree480_t1_b0_c668
private theorem chk_kl5Tree480_t1_b0_c670 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 295 3125 kl5Tree480_t1_b0_c670 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c671 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 920 3125 kl5Tree480_t1_b0_c671 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c672 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1545 3125 kl5Tree480_t1_b0_c672 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c673 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2170 3125 kl5Tree480_t1_b0_c673 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c674 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2795 3125 kl5Tree480_t1_b0_c674 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n669 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 295 625 kl5Tree480_t1_b0_n669 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c670 chk_kl5Tree480_t1_b0_c671 chk_kl5Tree480_t1_b0_c672 chk_kl5Tree480_t1_b0_c673 chk_kl5Tree480_t1_b0_c674
private theorem chk_kl5Tree480_t1_b0_c676 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 420 3125 kl5Tree480_t1_b0_c676 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c677 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1045 3125 kl5Tree480_t1_b0_c677 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c678 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1670 3125 kl5Tree480_t1_b0_c678 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c679 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2295 3125 kl5Tree480_t1_b0_c679 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c680 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2920 3125 kl5Tree480_t1_b0_c680 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n675 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 420 625 kl5Tree480_t1_b0_n675 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c676 chk_kl5Tree480_t1_b0_c677 chk_kl5Tree480_t1_b0_c678 chk_kl5Tree480_t1_b0_c679 chk_kl5Tree480_t1_b0_c680
private theorem chk_kl5Tree480_t1_b0_c682 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 545 3125 kl5Tree480_t1_b0_c682 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c683 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1170 3125 kl5Tree480_t1_b0_c683 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c684 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1795 3125 kl5Tree480_t1_b0_c684 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c685 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2420 3125 kl5Tree480_t1_b0_c685 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c686 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 3045 3125 kl5Tree480_t1_b0_c686 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n681 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 545 625 kl5Tree480_t1_b0_n681 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c682 chk_kl5Tree480_t1_b0_c683 chk_kl5Tree480_t1_b0_c684 chk_kl5Tree480_t1_b0_c685 chk_kl5Tree480_t1_b0_c686
private theorem chk_kl5Tree480_t1_b0_n656 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 3 45 125 kl5Tree480_t1_b0_n656 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_n657 chk_kl5Tree480_t1_b0_n663 chk_kl5Tree480_t1_b0_n669 chk_kl5Tree480_t1_b0_n675 chk_kl5Tree480_t1_b0_n681
private theorem chk_kl5Tree480_t1_b0_c689 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 70 3125 kl5Tree480_t1_b0_c689 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c690 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 695 3125 kl5Tree480_t1_b0_c690 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c691 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1320 3125 kl5Tree480_t1_b0_c691 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c692 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1945 3125 kl5Tree480_t1_b0_c692 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c693 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2570 3125 kl5Tree480_t1_b0_c693 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n688 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 70 625 kl5Tree480_t1_b0_n688 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c689 chk_kl5Tree480_t1_b0_c690 chk_kl5Tree480_t1_b0_c691 chk_kl5Tree480_t1_b0_c692 chk_kl5Tree480_t1_b0_c693
private theorem chk_kl5Tree480_t1_b0_c695 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 195 3125 kl5Tree480_t1_b0_c695 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c696 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 820 3125 kl5Tree480_t1_b0_c696 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c697 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1445 3125 kl5Tree480_t1_b0_c697 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c698 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2070 3125 kl5Tree480_t1_b0_c698 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c699 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2695 3125 kl5Tree480_t1_b0_c699 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n694 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 195 625 kl5Tree480_t1_b0_n694 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c695 chk_kl5Tree480_t1_b0_c696 chk_kl5Tree480_t1_b0_c697 chk_kl5Tree480_t1_b0_c698 chk_kl5Tree480_t1_b0_c699
private theorem chk_kl5Tree480_t1_b0_c701 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 320 3125 kl5Tree480_t1_b0_c701 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c702 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 945 3125 kl5Tree480_t1_b0_c702 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c703 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1570 3125 kl5Tree480_t1_b0_c703 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c704 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2195 3125 kl5Tree480_t1_b0_c704 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c705 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2820 3125 kl5Tree480_t1_b0_c705 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n700 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 320 625 kl5Tree480_t1_b0_n700 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c701 chk_kl5Tree480_t1_b0_c702 chk_kl5Tree480_t1_b0_c703 chk_kl5Tree480_t1_b0_c704 chk_kl5Tree480_t1_b0_c705
private theorem chk_kl5Tree480_t1_b0_c707 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 445 3125 kl5Tree480_t1_b0_c707 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c708 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1070 3125 kl5Tree480_t1_b0_c708 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c709 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1695 3125 kl5Tree480_t1_b0_c709 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c710 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2320 3125 kl5Tree480_t1_b0_c710 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c711 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2945 3125 kl5Tree480_t1_b0_c711 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n706 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 445 625 kl5Tree480_t1_b0_n706 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c707 chk_kl5Tree480_t1_b0_c708 chk_kl5Tree480_t1_b0_c709 chk_kl5Tree480_t1_b0_c710 chk_kl5Tree480_t1_b0_c711
private theorem chk_kl5Tree480_t1_b0_c713 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 570 3125 kl5Tree480_t1_b0_c713 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c714 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1195 3125 kl5Tree480_t1_b0_c714 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c715 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1820 3125 kl5Tree480_t1_b0_c715 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c716 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2445 3125 kl5Tree480_t1_b0_c716 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c717 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 3070 3125 kl5Tree480_t1_b0_c717 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n712 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 570 625 kl5Tree480_t1_b0_n712 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c713 chk_kl5Tree480_t1_b0_c714 chk_kl5Tree480_t1_b0_c715 chk_kl5Tree480_t1_b0_c716 chk_kl5Tree480_t1_b0_c717
private theorem chk_kl5Tree480_t1_b0_n687 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 3 70 125 kl5Tree480_t1_b0_n687 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_n688 chk_kl5Tree480_t1_b0_n694 chk_kl5Tree480_t1_b0_n700 chk_kl5Tree480_t1_b0_n706 chk_kl5Tree480_t1_b0_n712
private theorem chk_kl5Tree480_t1_b0_c720 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 95 3125 kl5Tree480_t1_b0_c720 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c721 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 720 3125 kl5Tree480_t1_b0_c721 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c722 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1345 3125 kl5Tree480_t1_b0_c722 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c723 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1970 3125 kl5Tree480_t1_b0_c723 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c724 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2595 3125 kl5Tree480_t1_b0_c724 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n719 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 95 625 kl5Tree480_t1_b0_n719 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c720 chk_kl5Tree480_t1_b0_c721 chk_kl5Tree480_t1_b0_c722 chk_kl5Tree480_t1_b0_c723 chk_kl5Tree480_t1_b0_c724
private theorem chk_kl5Tree480_t1_b0_c726 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 220 3125 kl5Tree480_t1_b0_c726 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c727 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 845 3125 kl5Tree480_t1_b0_c727 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c728 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1470 3125 kl5Tree480_t1_b0_c728 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c729 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2095 3125 kl5Tree480_t1_b0_c729 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c730 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2720 3125 kl5Tree480_t1_b0_c730 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n725 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 220 625 kl5Tree480_t1_b0_n725 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c726 chk_kl5Tree480_t1_b0_c727 chk_kl5Tree480_t1_b0_c728 chk_kl5Tree480_t1_b0_c729 chk_kl5Tree480_t1_b0_c730
private theorem chk_kl5Tree480_t1_b0_c732 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 345 3125 kl5Tree480_t1_b0_c732 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c733 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 970 3125 kl5Tree480_t1_b0_c733 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c734 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1595 3125 kl5Tree480_t1_b0_c734 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c735 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2220 3125 kl5Tree480_t1_b0_c735 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c736 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2845 3125 kl5Tree480_t1_b0_c736 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n731 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 345 625 kl5Tree480_t1_b0_n731 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c732 chk_kl5Tree480_t1_b0_c733 chk_kl5Tree480_t1_b0_c734 chk_kl5Tree480_t1_b0_c735 chk_kl5Tree480_t1_b0_c736
private theorem chk_kl5Tree480_t1_b0_c738 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 470 3125 kl5Tree480_t1_b0_c738 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c739 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1095 3125 kl5Tree480_t1_b0_c739 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c740 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1720 3125 kl5Tree480_t1_b0_c740 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c741 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2345 3125 kl5Tree480_t1_b0_c741 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c742 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2970 3125 kl5Tree480_t1_b0_c742 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n737 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 470 625 kl5Tree480_t1_b0_n737 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c738 chk_kl5Tree480_t1_b0_c739 chk_kl5Tree480_t1_b0_c740 chk_kl5Tree480_t1_b0_c741 chk_kl5Tree480_t1_b0_c742
private theorem chk_kl5Tree480_t1_b0_c744 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 595 3125 kl5Tree480_t1_b0_c744 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c745 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1220 3125 kl5Tree480_t1_b0_c745 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c746 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1845 3125 kl5Tree480_t1_b0_c746 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c747 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2470 3125 kl5Tree480_t1_b0_c747 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c748 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 3095 3125 kl5Tree480_t1_b0_c748 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n743 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 595 625 kl5Tree480_t1_b0_n743 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c744 chk_kl5Tree480_t1_b0_c745 chk_kl5Tree480_t1_b0_c746 chk_kl5Tree480_t1_b0_c747 chk_kl5Tree480_t1_b0_c748
private theorem chk_kl5Tree480_t1_b0_n718 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 3 95 125 kl5Tree480_t1_b0_n718 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_n719 chk_kl5Tree480_t1_b0_n725 chk_kl5Tree480_t1_b0_n731 chk_kl5Tree480_t1_b0_n737 chk_kl5Tree480_t1_b0_n743
private theorem chk_kl5Tree480_t1_b0_c751 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 120 3125 kl5Tree480_t1_b0_c751 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c752 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 745 3125 kl5Tree480_t1_b0_c752 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c753 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1370 3125 kl5Tree480_t1_b0_c753 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c754 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1995 3125 kl5Tree480_t1_b0_c754 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c755 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2620 3125 kl5Tree480_t1_b0_c755 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n750 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 120 625 kl5Tree480_t1_b0_n750 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c751 chk_kl5Tree480_t1_b0_c752 chk_kl5Tree480_t1_b0_c753 chk_kl5Tree480_t1_b0_c754 chk_kl5Tree480_t1_b0_c755
private theorem chk_kl5Tree480_t1_b0_c757 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 245 3125 kl5Tree480_t1_b0_c757 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c758 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 870 3125 kl5Tree480_t1_b0_c758 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c759 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1495 3125 kl5Tree480_t1_b0_c759 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c760 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2120 3125 kl5Tree480_t1_b0_c760 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c761 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2745 3125 kl5Tree480_t1_b0_c761 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n756 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 245 625 kl5Tree480_t1_b0_n756 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c757 chk_kl5Tree480_t1_b0_c758 chk_kl5Tree480_t1_b0_c759 chk_kl5Tree480_t1_b0_c760 chk_kl5Tree480_t1_b0_c761
private theorem chk_kl5Tree480_t1_b0_c763 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 370 3125 kl5Tree480_t1_b0_c763 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c764 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 995 3125 kl5Tree480_t1_b0_c764 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c765 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1620 3125 kl5Tree480_t1_b0_c765 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c766 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2245 3125 kl5Tree480_t1_b0_c766 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c767 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2870 3125 kl5Tree480_t1_b0_c767 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n762 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 370 625 kl5Tree480_t1_b0_n762 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c763 chk_kl5Tree480_t1_b0_c764 chk_kl5Tree480_t1_b0_c765 chk_kl5Tree480_t1_b0_c766 chk_kl5Tree480_t1_b0_c767
private theorem chk_kl5Tree480_t1_b0_c769 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 495 3125 kl5Tree480_t1_b0_c769 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c770 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1120 3125 kl5Tree480_t1_b0_c770 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c771 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1745 3125 kl5Tree480_t1_b0_c771 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c772 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2370 3125 kl5Tree480_t1_b0_c772 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c773 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2995 3125 kl5Tree480_t1_b0_c773 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n768 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 495 625 kl5Tree480_t1_b0_n768 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c769 chk_kl5Tree480_t1_b0_c770 chk_kl5Tree480_t1_b0_c771 chk_kl5Tree480_t1_b0_c772 chk_kl5Tree480_t1_b0_c773
private theorem chk_kl5Tree480_t1_b0_c775 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 620 3125 kl5Tree480_t1_b0_c775 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c776 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1245 3125 kl5Tree480_t1_b0_c776 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c777 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 1870 3125 kl5Tree480_t1_b0_c777 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c778 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 2495 3125 kl5Tree480_t1_b0_c778 = true := rfl
private theorem chk_kl5Tree480_t1_b0_c779 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 5 3120 3125 kl5Tree480_t1_b0_c779 = true := rfl
private theorem chk_kl5Tree480_t1_b0_n774 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 4 620 625 kl5Tree480_t1_b0_n774 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_c775 chk_kl5Tree480_t1_b0_c776 chk_kl5Tree480_t1_b0_c777 chk_kl5Tree480_t1_b0_c778 chk_kl5Tree480_t1_b0_c779
private theorem chk_kl5Tree480_t1_b0_n749 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 3 120 125 kl5Tree480_t1_b0_n749 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_n750 chk_kl5Tree480_t1_b0_n756 chk_kl5Tree480_t1_b0_n762 chk_kl5Tree480_t1_b0_n768 chk_kl5Tree480_t1_b0_n774
private theorem chk_kl5Tree480_t1_b0_n624 : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 100000 26399 155283 2 20 25 kl5Tree480_t1_b0_n624 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_n625 chk_kl5Tree480_t1_b0_n656 chk_kl5Tree480_t1_b0_n687 chk_kl5Tree480_t1_b0_n718 chk_kl5Tree480_t1_b0_n749

/-- Verified check shard for `kl5Tree480_t1_c0` (70,985 leaves). -/
theorem kl5Tree480_t1_c0_check : klMin5CheckSub1 kl5Tree480_t0 kl5Tree480_t1 kl5Tree480_t3 kl5Tree480_t4 kl5Params480.wl kl5Params480.w16 kl5Params480.w5_2 1 0 5 kl5Tree480_t1_c0 = true :=
  klMin5CheckSub1_node chk_kl5Tree480_t1_b0_n0 chk_kl5Tree480_t1_b0_n156 chk_kl5Tree480_t1_b0_n312 chk_kl5Tree480_t1_b0_n468 chk_kl5Tree480_t1_b0_n624

end
