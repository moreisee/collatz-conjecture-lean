module

public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeZero
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeTwo

/-!
# Krasikov–Lagarias `γ = 22/25 = 0.880` Check Shard `TwoG`

Kernel-verified `klMinCheckSub2` leaf-inequality shard covering `2` depth-3 subtrees
(`p111`, `p112`; `64,264` leaves) of `klMinTree880_t2`.
-/

@[expose] public section

private theorem chk_klMinTree880_t2_b1_c498 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 13 klMinTree880_t2_b1_c498 = true := rfl

private theorem chk_klMinTree880_t2_b1_c499 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 742 klMinTree880_t2_b1_c499 = true := rfl

private theorem chk_klMinTree880_t2_b1_c500 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1471 klMinTree880_t2_b1_c500 = true := rfl

private theorem chk_klMinTree880_t2_b1_n501 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 13 klMinTree880_t2_b1_n501 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c498 chk_klMinTree880_t2_b1_c499 chk_klMinTree880_t2_b1_c500

private theorem chk_klMinTree880_t2_b1_c502 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 256 klMinTree880_t2_b1_c502 = true := rfl

private theorem chk_klMinTree880_t2_b1_c503 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 985 klMinTree880_t2_b1_c503 = true := rfl

private theorem chk_klMinTree880_t2_b1_c504 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1714 klMinTree880_t2_b1_c504 = true := rfl

private theorem chk_klMinTree880_t2_b1_n505 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 256 klMinTree880_t2_b1_n505 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c502 chk_klMinTree880_t2_b1_c503 chk_klMinTree880_t2_b1_c504

private theorem chk_klMinTree880_t2_b1_c506 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 499 klMinTree880_t2_b1_c506 = true := rfl

private theorem chk_klMinTree880_t2_b1_c507 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1228 klMinTree880_t2_b1_c507 = true := rfl

private theorem chk_klMinTree880_t2_b1_c508 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1957 klMinTree880_t2_b1_c508 = true := rfl

private theorem chk_klMinTree880_t2_b1_n509 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 499 klMinTree880_t2_b1_n509 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c506 chk_klMinTree880_t2_b1_c507 chk_klMinTree880_t2_b1_c508

private theorem chk_klMinTree880_t2_b1_n510 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 13 klMinTree880_t2_b1_n510 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n501 chk_klMinTree880_t2_b1_n505 chk_klMinTree880_t2_b1_n509

private theorem chk_klMinTree880_t2_b1_c511 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 94 klMinTree880_t2_b1_c511 = true := rfl

private theorem chk_klMinTree880_t2_b1_c512 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 823 klMinTree880_t2_b1_c512 = true := rfl

private theorem chk_klMinTree880_t2_b1_c513 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1552 klMinTree880_t2_b1_c513 = true := rfl

private theorem chk_klMinTree880_t2_b1_n514 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 94 klMinTree880_t2_b1_n514 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c511 chk_klMinTree880_t2_b1_c512 chk_klMinTree880_t2_b1_c513

private theorem chk_klMinTree880_t2_b1_c515 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 337 klMinTree880_t2_b1_c515 = true := rfl

private theorem chk_klMinTree880_t2_b1_c516 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1066 klMinTree880_t2_b1_c516 = true := rfl

private theorem chk_klMinTree880_t2_b1_c517 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1795 klMinTree880_t2_b1_c517 = true := rfl

private theorem chk_klMinTree880_t2_b1_n518 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 337 klMinTree880_t2_b1_n518 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c515 chk_klMinTree880_t2_b1_c516 chk_klMinTree880_t2_b1_c517

private theorem chk_klMinTree880_t2_b1_c519 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 580 klMinTree880_t2_b1_c519 = true := rfl

private theorem chk_klMinTree880_t2_b1_c520 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1309 klMinTree880_t2_b1_c520 = true := rfl

private theorem chk_klMinTree880_t2_b1_c521 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3496 klMinTree880_t2_b1_c521 = true := rfl

private theorem chk_klMinTree880_t2_b1_c522 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5683 klMinTree880_t2_b1_c522 = true := rfl

private theorem chk_klMinTree880_t2_b1_n523 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1309 klMinTree880_t2_b1_n523 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c520 chk_klMinTree880_t2_b1_c521 chk_klMinTree880_t2_b1_c522

private theorem chk_klMinTree880_t2_b1_c524 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2038 klMinTree880_t2_b1_c524 = true := rfl

private theorem chk_klMinTree880_t2_b1_n525 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 580 klMinTree880_t2_b1_n525 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c519 chk_klMinTree880_t2_b1_n523 chk_klMinTree880_t2_b1_c524

private theorem chk_klMinTree880_t2_b1_n526 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 94 klMinTree880_t2_b1_n526 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n514 chk_klMinTree880_t2_b1_n518 chk_klMinTree880_t2_b1_n525

private theorem chk_klMinTree880_t2_b1_c527 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 175 klMinTree880_t2_b1_c527 = true := rfl

private theorem chk_klMinTree880_t2_b1_c528 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2362 klMinTree880_t2_b1_c528 = true := rfl

private theorem chk_klMinTree880_t2_b1_c529 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4549 klMinTree880_t2_b1_c529 = true := rfl

private theorem chk_klMinTree880_t2_b1_n530 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 175 klMinTree880_t2_b1_n530 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c527 chk_klMinTree880_t2_b1_c528 chk_klMinTree880_t2_b1_c529

private theorem chk_klMinTree880_t2_b1_c531 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 904 klMinTree880_t2_b1_c531 = true := rfl

private theorem chk_klMinTree880_t2_b1_c532 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3091 klMinTree880_t2_b1_c532 = true := rfl

private theorem chk_klMinTree880_t2_b1_c533 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5278 klMinTree880_t2_b1_c533 = true := rfl

private theorem chk_klMinTree880_t2_b1_n534 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 904 klMinTree880_t2_b1_n534 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c531 chk_klMinTree880_t2_b1_c532 chk_klMinTree880_t2_b1_c533

private theorem chk_klMinTree880_t2_b1_c535 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1633 klMinTree880_t2_b1_c535 = true := rfl

private theorem chk_klMinTree880_t2_b1_n536 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 175 klMinTree880_t2_b1_n536 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n530 chk_klMinTree880_t2_b1_n534 chk_klMinTree880_t2_b1_c535

private theorem chk_klMinTree880_t2_b1_c537 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 418 klMinTree880_t2_b1_c537 = true := rfl

private theorem chk_klMinTree880_t2_b1_c538 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1147 klMinTree880_t2_b1_c538 = true := rfl

private theorem chk_klMinTree880_t2_b1_c539 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1876 klMinTree880_t2_b1_c539 = true := rfl

private theorem chk_klMinTree880_t2_b1_n540 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 418 klMinTree880_t2_b1_n540 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c537 chk_klMinTree880_t2_b1_c538 chk_klMinTree880_t2_b1_c539

private theorem chk_klMinTree880_t2_b1_c541 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 661 klMinTree880_t2_b1_c541 = true := rfl

private theorem chk_klMinTree880_t2_b1_c542 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1390 klMinTree880_t2_b1_c542 = true := rfl

private theorem chk_klMinTree880_t2_b1_c543 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2119 klMinTree880_t2_b1_c543 = true := rfl

private theorem chk_klMinTree880_t2_b1_n544 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 661 klMinTree880_t2_b1_n544 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c541 chk_klMinTree880_t2_b1_c542 chk_klMinTree880_t2_b1_c543

private theorem chk_klMinTree880_t2_b1_n545 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 175 klMinTree880_t2_b1_n545 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n536 chk_klMinTree880_t2_b1_n540 chk_klMinTree880_t2_b1_n544

private theorem chk_klMinTree880_t2_b1_n546 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 13 klMinTree880_t2_b1_n546 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n510 chk_klMinTree880_t2_b1_n526 chk_klMinTree880_t2_b1_n545

private theorem chk_klMinTree880_t2_b1_c547 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 40 klMinTree880_t2_b1_c547 = true := rfl

private theorem chk_klMinTree880_t2_b1_c548 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 769 klMinTree880_t2_b1_c548 = true := rfl

private theorem chk_klMinTree880_t2_b1_c549 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1498 klMinTree880_t2_b1_c549 = true := rfl

private theorem chk_klMinTree880_t2_b1_n550 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 40 klMinTree880_t2_b1_n550 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c547 chk_klMinTree880_t2_b1_c548 chk_klMinTree880_t2_b1_c549

private theorem chk_klMinTree880_t2_b1_c551 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 283 klMinTree880_t2_b1_c551 = true := rfl

private theorem chk_klMinTree880_t2_b1_c552 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1012 klMinTree880_t2_b1_c552 = true := rfl

private theorem chk_klMinTree880_t2_b1_c553 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1741 klMinTree880_t2_b1_c553 = true := rfl

private theorem chk_klMinTree880_t2_b1_n554 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 283 klMinTree880_t2_b1_n554 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c551 chk_klMinTree880_t2_b1_c552 chk_klMinTree880_t2_b1_c553

private theorem chk_klMinTree880_t2_b1_c555 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 526 klMinTree880_t2_b1_c555 = true := rfl

private theorem chk_klMinTree880_t2_b1_c556 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1255 klMinTree880_t2_b1_c556 = true := rfl

private theorem chk_klMinTree880_t2_b1_c557 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1984 klMinTree880_t2_b1_c557 = true := rfl

private theorem chk_klMinTree880_t2_b1_n558 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 526 klMinTree880_t2_b1_n558 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c555 chk_klMinTree880_t2_b1_c556 chk_klMinTree880_t2_b1_c557

private theorem chk_klMinTree880_t2_b1_n559 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 40 klMinTree880_t2_b1_n559 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n550 chk_klMinTree880_t2_b1_n554 chk_klMinTree880_t2_b1_n558

private theorem chk_klMinTree880_t2_b1_c560 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 121 klMinTree880_t2_b1_c560 = true := rfl

private theorem chk_klMinTree880_t2_b1_c561 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 850 klMinTree880_t2_b1_c561 = true := rfl

private theorem chk_klMinTree880_t2_b1_c562 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1579 klMinTree880_t2_b1_c562 = true := rfl

private theorem chk_klMinTree880_t2_b1_n563 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 121 klMinTree880_t2_b1_n563 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c560 chk_klMinTree880_t2_b1_c561 chk_klMinTree880_t2_b1_c562

private theorem chk_klMinTree880_t2_b1_c564 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 364 klMinTree880_t2_b1_c564 = true := rfl

private theorem chk_klMinTree880_t2_b1_c565 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1093 klMinTree880_t2_b1_c565 = true := rfl

private theorem chk_klMinTree880_t2_b1_c566 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1822 klMinTree880_t2_b1_c566 = true := rfl

private theorem chk_klMinTree880_t2_b1_n567 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 364 klMinTree880_t2_b1_n567 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c564 chk_klMinTree880_t2_b1_c565 chk_klMinTree880_t2_b1_c566

private theorem chk_klMinTree880_t2_b1_c568 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 607 klMinTree880_t2_b1_c568 = true := rfl

private theorem chk_klMinTree880_t2_b1_c569 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1336 klMinTree880_t2_b1_c569 = true := rfl

private theorem chk_klMinTree880_t2_b1_c570 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2065 klMinTree880_t2_b1_c570 = true := rfl

private theorem chk_klMinTree880_t2_b1_n571 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 607 klMinTree880_t2_b1_n571 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c568 chk_klMinTree880_t2_b1_c569 chk_klMinTree880_t2_b1_c570

private theorem chk_klMinTree880_t2_b1_n572 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 121 klMinTree880_t2_b1_n572 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n563 chk_klMinTree880_t2_b1_n567 chk_klMinTree880_t2_b1_n571

private theorem chk_klMinTree880_t2_b1_c573 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 202 klMinTree880_t2_b1_c573 = true := rfl

private theorem chk_klMinTree880_t2_b1_c574 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 931 klMinTree880_t2_b1_c574 = true := rfl

private theorem chk_klMinTree880_t2_b1_c575 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1660 klMinTree880_t2_b1_c575 = true := rfl

private theorem chk_klMinTree880_t2_b1_n576 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 202 klMinTree880_t2_b1_n576 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c573 chk_klMinTree880_t2_b1_c574 chk_klMinTree880_t2_b1_c575

private theorem chk_klMinTree880_t2_b1_c577 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 445 klMinTree880_t2_b1_c577 = true := rfl

private theorem chk_klMinTree880_t2_b1_c578 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1174 klMinTree880_t2_b1_c578 = true := rfl

private theorem chk_klMinTree880_t2_b1_c579 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1903 klMinTree880_t2_b1_c579 = true := rfl

private theorem chk_klMinTree880_t2_b1_n580 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 445 klMinTree880_t2_b1_n580 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c577 chk_klMinTree880_t2_b1_c578 chk_klMinTree880_t2_b1_c579

private theorem chk_klMinTree880_t2_b1_c581 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 688 klMinTree880_t2_b1_c581 = true := rfl

private theorem chk_klMinTree880_t2_b1_c582 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1417 klMinTree880_t2_b1_c582 = true := rfl

private theorem chk_klMinTree880_t2_b1_c583 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2146 klMinTree880_t2_b1_c583 = true := rfl

private theorem chk_klMinTree880_t2_b1_n584 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 688 klMinTree880_t2_b1_n584 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c581 chk_klMinTree880_t2_b1_c582 chk_klMinTree880_t2_b1_c583

private theorem chk_klMinTree880_t2_b1_n585 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 202 klMinTree880_t2_b1_n585 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n576 chk_klMinTree880_t2_b1_n580 chk_klMinTree880_t2_b1_n584

private theorem chk_klMinTree880_t2_b1_n586 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 40 klMinTree880_t2_b1_n586 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n559 chk_klMinTree880_t2_b1_n572 chk_klMinTree880_t2_b1_n585

private theorem chk_klMinTree880_t2_b1_c587 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 67 klMinTree880_t2_b1_c587 = true := rfl

private theorem chk_klMinTree880_t2_b1_c588 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 796 klMinTree880_t2_b1_c588 = true := rfl

private theorem chk_klMinTree880_t2_b1_c589 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1525 klMinTree880_t2_b1_c589 = true := rfl

private theorem chk_klMinTree880_t2_b1_n590 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 67 klMinTree880_t2_b1_n590 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c587 chk_klMinTree880_t2_b1_c588 chk_klMinTree880_t2_b1_c589

private theorem chk_klMinTree880_t2_b1_c591 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 310 klMinTree880_t2_b1_c591 = true := rfl

private theorem chk_klMinTree880_t2_b1_c592 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1039 klMinTree880_t2_b1_c592 = true := rfl

private theorem chk_klMinTree880_t2_b1_c593 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1768 klMinTree880_t2_b1_c593 = true := rfl

private theorem chk_klMinTree880_t2_b1_n594 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 310 klMinTree880_t2_b1_n594 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c591 chk_klMinTree880_t2_b1_c592 chk_klMinTree880_t2_b1_c593

private theorem chk_klMinTree880_t2_b1_c595 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 553 klMinTree880_t2_b1_c595 = true := rfl

private theorem chk_klMinTree880_t2_b1_c596 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1282 klMinTree880_t2_b1_c596 = true := rfl

private theorem chk_klMinTree880_t2_b1_c597 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2011 klMinTree880_t2_b1_c597 = true := rfl

private theorem chk_klMinTree880_t2_b1_n598 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 553 klMinTree880_t2_b1_n598 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c595 chk_klMinTree880_t2_b1_c596 chk_klMinTree880_t2_b1_c597

private theorem chk_klMinTree880_t2_b1_n599 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 67 klMinTree880_t2_b1_n599 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n590 chk_klMinTree880_t2_b1_n594 chk_klMinTree880_t2_b1_n598

private theorem chk_klMinTree880_t2_b1_c600 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 148 klMinTree880_t2_b1_c600 = true := rfl

private theorem chk_klMinTree880_t2_b1_c601 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 877 klMinTree880_t2_b1_c601 = true := rfl

private theorem chk_klMinTree880_t2_b1_c602 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1606 klMinTree880_t2_b1_c602 = true := rfl

private theorem chk_klMinTree880_t2_b1_n603 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 148 klMinTree880_t2_b1_n603 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c600 chk_klMinTree880_t2_b1_c601 chk_klMinTree880_t2_b1_c602

private theorem chk_klMinTree880_t2_b1_c604 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 391 klMinTree880_t2_b1_c604 = true := rfl

private theorem chk_klMinTree880_t2_b1_c605 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2578 klMinTree880_t2_b1_c605 = true := rfl

private theorem chk_klMinTree880_t2_b1_c606 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4765 klMinTree880_t2_b1_c606 = true := rfl

private theorem chk_klMinTree880_t2_b1_n607 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 391 klMinTree880_t2_b1_n607 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c604 chk_klMinTree880_t2_b1_c605 chk_klMinTree880_t2_b1_c606

private theorem chk_klMinTree880_t2_b1_c608 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1120 klMinTree880_t2_b1_c608 = true := rfl

private theorem chk_klMinTree880_t2_b1_c609 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1849 klMinTree880_t2_b1_c609 = true := rfl

private theorem chk_klMinTree880_t2_b1_c610 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4036 klMinTree880_t2_b1_c610 = true := rfl

private theorem chk_klMinTree880_t2_b1_c611 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 6223 klMinTree880_t2_b1_c611 = true := rfl

private theorem chk_klMinTree880_t2_b1_n612 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1849 klMinTree880_t2_b1_n612 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c609 chk_klMinTree880_t2_b1_c610 chk_klMinTree880_t2_b1_c611

private theorem chk_klMinTree880_t2_b1_n613 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 391 klMinTree880_t2_b1_n613 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n607 chk_klMinTree880_t2_b1_c608 chk_klMinTree880_t2_b1_n612

private theorem chk_klMinTree880_t2_b1_c614 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 634 klMinTree880_t2_b1_c614 = true := rfl

private theorem chk_klMinTree880_t2_b1_c615 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1363 klMinTree880_t2_b1_c615 = true := rfl

private theorem chk_klMinTree880_t2_b1_c616 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2092 klMinTree880_t2_b1_c616 = true := rfl

private theorem chk_klMinTree880_t2_b1_n617 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 634 klMinTree880_t2_b1_n617 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c614 chk_klMinTree880_t2_b1_c615 chk_klMinTree880_t2_b1_c616

private theorem chk_klMinTree880_t2_b1_n618 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 148 klMinTree880_t2_b1_n618 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n603 chk_klMinTree880_t2_b1_n613 chk_klMinTree880_t2_b1_n617

private theorem chk_klMinTree880_t2_b1_c619 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 229 klMinTree880_t2_b1_c619 = true := rfl

private theorem chk_klMinTree880_t2_b1_c620 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2416 klMinTree880_t2_b1_c620 = true := rfl

private theorem chk_klMinTree880_t2_b1_c621 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4603 klMinTree880_t2_b1_c621 = true := rfl

private theorem chk_klMinTree880_t2_b1_n622 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 229 klMinTree880_t2_b1_n622 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c619 chk_klMinTree880_t2_b1_c620 chk_klMinTree880_t2_b1_c621

private theorem chk_klMinTree880_t2_b1_c623 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 958 klMinTree880_t2_b1_c623 = true := rfl

private theorem chk_klMinTree880_t2_b1_c624 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1687 klMinTree880_t2_b1_c624 = true := rfl

private theorem chk_klMinTree880_t2_b1_n625 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 229 klMinTree880_t2_b1_n625 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n622 chk_klMinTree880_t2_b1_c623 chk_klMinTree880_t2_b1_c624

private theorem chk_klMinTree880_t2_b1_c626 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 472 klMinTree880_t2_b1_c626 = true := rfl

private theorem chk_klMinTree880_t2_b1_c627 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1201 klMinTree880_t2_b1_c627 = true := rfl

private theorem chk_klMinTree880_t2_b1_c628 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1930 klMinTree880_t2_b1_c628 = true := rfl

private theorem chk_klMinTree880_t2_b1_n629 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 472 klMinTree880_t2_b1_n629 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c626 chk_klMinTree880_t2_b1_c627 chk_klMinTree880_t2_b1_c628

private theorem chk_klMinTree880_t2_b1_c630 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 715 klMinTree880_t2_b1_c630 = true := rfl

private theorem chk_klMinTree880_t2_b1_c631 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1444 klMinTree880_t2_b1_c631 = true := rfl

private theorem chk_klMinTree880_t2_b1_c632 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2173 klMinTree880_t2_b1_c632 = true := rfl

private theorem chk_klMinTree880_t2_b1_n633 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 715 klMinTree880_t2_b1_n633 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c630 chk_klMinTree880_t2_b1_c631 chk_klMinTree880_t2_b1_c632

private theorem chk_klMinTree880_t2_b1_n634 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 229 klMinTree880_t2_b1_n634 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n625 chk_klMinTree880_t2_b1_n629 chk_klMinTree880_t2_b1_n633

private theorem chk_klMinTree880_t2_b1_n635 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 67 klMinTree880_t2_b1_n635 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n599 chk_klMinTree880_t2_b1_n618 chk_klMinTree880_t2_b1_n634

private theorem chk_klMinTree880_t2_p111 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 13 klMinTree880_t2_p111 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n546 chk_klMinTree880_t2_b1_n586 chk_klMinTree880_t2_b1_n635

private theorem chk_klMinTree880_t2_b1_c636 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 22 klMinTree880_t2_b1_c636 = true := rfl

private theorem chk_klMinTree880_t2_b1_c637 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 751 klMinTree880_t2_b1_c637 = true := rfl

private theorem chk_klMinTree880_t2_b1_c638 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1480 klMinTree880_t2_b1_c638 = true := rfl

private theorem chk_klMinTree880_t2_b1_n639 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 22 klMinTree880_t2_b1_n639 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c636 chk_klMinTree880_t2_b1_c637 chk_klMinTree880_t2_b1_c638

private theorem chk_klMinTree880_t2_b1_c640 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 265 klMinTree880_t2_b1_c640 = true := rfl

private theorem chk_klMinTree880_t2_b1_c641 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 994 klMinTree880_t2_b1_c641 = true := rfl

private theorem chk_klMinTree880_t2_b1_c642 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1723 klMinTree880_t2_b1_c642 = true := rfl

private theorem chk_klMinTree880_t2_b1_n643 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 265 klMinTree880_t2_b1_n643 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c640 chk_klMinTree880_t2_b1_c641 chk_klMinTree880_t2_b1_c642

private theorem chk_klMinTree880_t2_b1_c644 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 508 klMinTree880_t2_b1_c644 = true := rfl

private theorem chk_klMinTree880_t2_b1_c645 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1237 klMinTree880_t2_b1_c645 = true := rfl

private theorem chk_klMinTree880_t2_b1_c646 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1966 klMinTree880_t2_b1_c646 = true := rfl

private theorem chk_klMinTree880_t2_b1_n647 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 508 klMinTree880_t2_b1_n647 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c644 chk_klMinTree880_t2_b1_c645 chk_klMinTree880_t2_b1_c646

private theorem chk_klMinTree880_t2_b1_n648 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 22 klMinTree880_t2_b1_n648 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n639 chk_klMinTree880_t2_b1_n643 chk_klMinTree880_t2_b1_n647

private theorem chk_klMinTree880_t2_b1_c649 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 103 klMinTree880_t2_b1_c649 = true := rfl

private theorem chk_klMinTree880_t2_b1_c650 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 832 klMinTree880_t2_b1_c650 = true := rfl

private theorem chk_klMinTree880_t2_b1_c651 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1561 klMinTree880_t2_b1_c651 = true := rfl

private theorem chk_klMinTree880_t2_b1_c652 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3748 klMinTree880_t2_b1_c652 = true := rfl

private theorem chk_klMinTree880_t2_b1_c653 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5935 klMinTree880_t2_b1_c653 = true := rfl

private theorem chk_klMinTree880_t2_b1_n654 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1561 klMinTree880_t2_b1_n654 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c651 chk_klMinTree880_t2_b1_c652 chk_klMinTree880_t2_b1_c653

private theorem chk_klMinTree880_t2_b1_n655 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 103 klMinTree880_t2_b1_n655 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c649 chk_klMinTree880_t2_b1_c650 chk_klMinTree880_t2_b1_n654

private theorem chk_klMinTree880_t2_b1_c656 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 346 klMinTree880_t2_b1_c656 = true := rfl

private theorem chk_klMinTree880_t2_b1_c657 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2533 klMinTree880_t2_b1_c657 = true := rfl

private theorem chk_klMinTree880_t2_b1_c658 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4720 klMinTree880_t2_b1_c658 = true := rfl

private theorem chk_klMinTree880_t2_b1_n659 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 346 klMinTree880_t2_b1_n659 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c656 chk_klMinTree880_t2_b1_c657 chk_klMinTree880_t2_b1_c658

private theorem chk_klMinTree880_t2_b1_c660 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1075 klMinTree880_t2_b1_c660 = true := rfl

private theorem chk_klMinTree880_t2_b1_c661 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1804 klMinTree880_t2_b1_c661 = true := rfl

private theorem chk_klMinTree880_t2_b1_n662 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 346 klMinTree880_t2_b1_n662 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n659 chk_klMinTree880_t2_b1_c660 chk_klMinTree880_t2_b1_c661

private theorem chk_klMinTree880_t2_b1_c663 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 589 klMinTree880_t2_b1_c663 = true := rfl

private theorem chk_klMinTree880_t2_b1_c664 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1318 klMinTree880_t2_b1_c664 = true := rfl

private theorem chk_klMinTree880_t2_b1_c665 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2047 klMinTree880_t2_b1_c665 = true := rfl

private theorem chk_klMinTree880_t2_b1_n666 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 589 klMinTree880_t2_b1_n666 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c663 chk_klMinTree880_t2_b1_c664 chk_klMinTree880_t2_b1_c665

private theorem chk_klMinTree880_t2_b1_n667 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 103 klMinTree880_t2_b1_n667 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n655 chk_klMinTree880_t2_b1_n662 chk_klMinTree880_t2_b1_n666

private theorem chk_klMinTree880_t2_b1_c668 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 184 klMinTree880_t2_b1_c668 = true := rfl

private theorem chk_klMinTree880_t2_b1_c669 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 913 klMinTree880_t2_b1_c669 = true := rfl

private theorem chk_klMinTree880_t2_b1_c670 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1642 klMinTree880_t2_b1_c670 = true := rfl

private theorem chk_klMinTree880_t2_b1_n671 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 184 klMinTree880_t2_b1_n671 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c668 chk_klMinTree880_t2_b1_c669 chk_klMinTree880_t2_b1_c670

private theorem chk_klMinTree880_t2_b1_c672 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 427 klMinTree880_t2_b1_c672 = true := rfl

private theorem chk_klMinTree880_t2_b1_c673 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1156 klMinTree880_t2_b1_c673 = true := rfl

private theorem chk_klMinTree880_t2_b1_c674 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1885 klMinTree880_t2_b1_c674 = true := rfl

private theorem chk_klMinTree880_t2_b1_n675 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 427 klMinTree880_t2_b1_n675 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c672 chk_klMinTree880_t2_b1_c673 chk_klMinTree880_t2_b1_c674

private theorem chk_klMinTree880_t2_b1_c676 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 670 klMinTree880_t2_b1_c676 = true := rfl

private theorem chk_klMinTree880_t2_b1_c677 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1399 klMinTree880_t2_b1_c677 = true := rfl

private theorem chk_klMinTree880_t2_b1_c678 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2128 klMinTree880_t2_b1_c678 = true := rfl

private theorem chk_klMinTree880_t2_b1_n679 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 670 klMinTree880_t2_b1_n679 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c676 chk_klMinTree880_t2_b1_c677 chk_klMinTree880_t2_b1_c678

private theorem chk_klMinTree880_t2_b1_n680 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 184 klMinTree880_t2_b1_n680 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n671 chk_klMinTree880_t2_b1_n675 chk_klMinTree880_t2_b1_n679

private theorem chk_klMinTree880_t2_b1_n681 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 22 klMinTree880_t2_b1_n681 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n648 chk_klMinTree880_t2_b1_n667 chk_klMinTree880_t2_b1_n680

private theorem chk_klMinTree880_t2_b1_c682 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 49 klMinTree880_t2_b1_c682 = true := rfl

private theorem chk_klMinTree880_t2_b1_c683 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 778 klMinTree880_t2_b1_c683 = true := rfl

private theorem chk_klMinTree880_t2_b1_c684 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2965 klMinTree880_t2_b1_c684 = true := rfl

private theorem chk_klMinTree880_t2_b1_c685 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5152 klMinTree880_t2_b1_c685 = true := rfl

private theorem chk_klMinTree880_t2_b1_n686 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 778 klMinTree880_t2_b1_n686 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c683 chk_klMinTree880_t2_b1_c684 chk_klMinTree880_t2_b1_c685

private theorem chk_klMinTree880_t2_b1_c687 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1507 klMinTree880_t2_b1_c687 = true := rfl

private theorem chk_klMinTree880_t2_b1_n688 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 49 klMinTree880_t2_b1_n688 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c682 chk_klMinTree880_t2_b1_n686 chk_klMinTree880_t2_b1_c687

private theorem chk_klMinTree880_t2_b1_c689 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 292 klMinTree880_t2_b1_c689 = true := rfl

private theorem chk_klMinTree880_t2_b1_c690 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1021 klMinTree880_t2_b1_c690 = true := rfl

private theorem chk_klMinTree880_t2_b1_c691 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1750 klMinTree880_t2_b1_c691 = true := rfl

private theorem chk_klMinTree880_t2_b1_n692 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 292 klMinTree880_t2_b1_n692 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c689 chk_klMinTree880_t2_b1_c690 chk_klMinTree880_t2_b1_c691

private theorem chk_klMinTree880_t2_b1_c693 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 535 klMinTree880_t2_b1_c693 = true := rfl

private theorem chk_klMinTree880_t2_b1_c694 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1264 klMinTree880_t2_b1_c694 = true := rfl

private theorem chk_klMinTree880_t2_b1_c695 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1993 klMinTree880_t2_b1_c695 = true := rfl

private theorem chk_klMinTree880_t2_b1_n696 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 535 klMinTree880_t2_b1_n696 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c693 chk_klMinTree880_t2_b1_c694 chk_klMinTree880_t2_b1_c695

private theorem chk_klMinTree880_t2_b1_n697 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 49 klMinTree880_t2_b1_n697 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n688 chk_klMinTree880_t2_b1_n692 chk_klMinTree880_t2_b1_n696

private theorem chk_klMinTree880_t2_b1_c698 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 130 klMinTree880_t2_b1_c698 = true := rfl

private theorem chk_klMinTree880_t2_b1_c699 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 859 klMinTree880_t2_b1_c699 = true := rfl

private theorem chk_klMinTree880_t2_b1_c700 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1588 klMinTree880_t2_b1_c700 = true := rfl

private theorem chk_klMinTree880_t2_b1_n701 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 130 klMinTree880_t2_b1_n701 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c698 chk_klMinTree880_t2_b1_c699 chk_klMinTree880_t2_b1_c700

private theorem chk_klMinTree880_t2_b1_c702 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 373 klMinTree880_t2_b1_c702 = true := rfl

private theorem chk_klMinTree880_t2_b1_c703 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1102 klMinTree880_t2_b1_c703 = true := rfl

private theorem chk_klMinTree880_t2_b1_c704 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1831 klMinTree880_t2_b1_c704 = true := rfl

private theorem chk_klMinTree880_t2_b1_n705 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 373 klMinTree880_t2_b1_n705 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c702 chk_klMinTree880_t2_b1_c703 chk_klMinTree880_t2_b1_c704

private theorem chk_klMinTree880_t2_b1_c706 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 616 klMinTree880_t2_b1_c706 = true := rfl

private theorem chk_klMinTree880_t2_b1_c707 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1345 klMinTree880_t2_b1_c707 = true := rfl

private theorem chk_klMinTree880_t2_b1_c708 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2074 klMinTree880_t2_b1_c708 = true := rfl

private theorem chk_klMinTree880_t2_b1_n709 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 616 klMinTree880_t2_b1_n709 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c706 chk_klMinTree880_t2_b1_c707 chk_klMinTree880_t2_b1_c708

private theorem chk_klMinTree880_t2_b1_n710 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 130 klMinTree880_t2_b1_n710 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n701 chk_klMinTree880_t2_b1_n705 chk_klMinTree880_t2_b1_n709

private theorem chk_klMinTree880_t2_b1_c711 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 211 klMinTree880_t2_b1_c711 = true := rfl

private theorem chk_klMinTree880_t2_b1_c712 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 940 klMinTree880_t2_b1_c712 = true := rfl

private theorem chk_klMinTree880_t2_b1_c713 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1669 klMinTree880_t2_b1_c713 = true := rfl

private theorem chk_klMinTree880_t2_b1_n714 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 211 klMinTree880_t2_b1_n714 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c711 chk_klMinTree880_t2_b1_c712 chk_klMinTree880_t2_b1_c713

private theorem chk_klMinTree880_t2_b1_c715 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 454 klMinTree880_t2_b1_c715 = true := rfl

private theorem chk_klMinTree880_t2_b1_c716 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1183 klMinTree880_t2_b1_c716 = true := rfl

private theorem chk_klMinTree880_t2_b1_c717 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3370 klMinTree880_t2_b1_c717 = true := rfl

private theorem chk_klMinTree880_t2_b1_c718 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5557 klMinTree880_t2_b1_c718 = true := rfl

private theorem chk_klMinTree880_t2_b1_n719 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1183 klMinTree880_t2_b1_n719 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c716 chk_klMinTree880_t2_b1_c717 chk_klMinTree880_t2_b1_c718

private theorem chk_klMinTree880_t2_b1_c720 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1912 klMinTree880_t2_b1_c720 = true := rfl

private theorem chk_klMinTree880_t2_b1_n721 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 454 klMinTree880_t2_b1_n721 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c715 chk_klMinTree880_t2_b1_n719 chk_klMinTree880_t2_b1_c720

private theorem chk_klMinTree880_t2_b1_c722 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 697 klMinTree880_t2_b1_c722 = true := rfl

private theorem chk_klMinTree880_t2_b1_c723 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1426 klMinTree880_t2_b1_c723 = true := rfl

private theorem chk_klMinTree880_t2_b1_c724 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2155 klMinTree880_t2_b1_c724 = true := rfl

private theorem chk_klMinTree880_t2_b1_n725 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 697 klMinTree880_t2_b1_n725 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c722 chk_klMinTree880_t2_b1_c723 chk_klMinTree880_t2_b1_c724

private theorem chk_klMinTree880_t2_b1_n726 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 211 klMinTree880_t2_b1_n726 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n714 chk_klMinTree880_t2_b1_n721 chk_klMinTree880_t2_b1_n725

private theorem chk_klMinTree880_t2_b1_n727 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 49 klMinTree880_t2_b1_n727 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n697 chk_klMinTree880_t2_b1_n710 chk_klMinTree880_t2_b1_n726

private theorem chk_klMinTree880_t2_b1_c728 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 76 klMinTree880_t2_b1_c728 = true := rfl

private theorem chk_klMinTree880_t2_b1_c729 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 805 klMinTree880_t2_b1_c729 = true := rfl

private theorem chk_klMinTree880_t2_b1_c730 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1534 klMinTree880_t2_b1_c730 = true := rfl

private theorem chk_klMinTree880_t2_b1_n731 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 76 klMinTree880_t2_b1_n731 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c728 chk_klMinTree880_t2_b1_c729 chk_klMinTree880_t2_b1_c730

private theorem chk_klMinTree880_t2_b1_c732 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 319 klMinTree880_t2_b1_c732 = true := rfl

private theorem chk_klMinTree880_t2_b1_c733 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1048 klMinTree880_t2_b1_c733 = true := rfl

private theorem chk_klMinTree880_t2_b1_c734 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1777 klMinTree880_t2_b1_c734 = true := rfl

private theorem chk_klMinTree880_t2_b1_n735 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 319 klMinTree880_t2_b1_n735 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c732 chk_klMinTree880_t2_b1_c733 chk_klMinTree880_t2_b1_c734

private theorem chk_klMinTree880_t2_b1_c736 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 562 klMinTree880_t2_b1_c736 = true := rfl

private theorem chk_klMinTree880_t2_b1_c737 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1291 klMinTree880_t2_b1_c737 = true := rfl

private theorem chk_klMinTree880_t2_b1_c738 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2020 klMinTree880_t2_b1_c738 = true := rfl

private theorem chk_klMinTree880_t2_b1_n739 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 562 klMinTree880_t2_b1_n739 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c736 chk_klMinTree880_t2_b1_c737 chk_klMinTree880_t2_b1_c738

private theorem chk_klMinTree880_t2_b1_n740 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 76 klMinTree880_t2_b1_n740 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n731 chk_klMinTree880_t2_b1_n735 chk_klMinTree880_t2_b1_n739

private theorem chk_klMinTree880_t2_b1_c741 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 157 klMinTree880_t2_b1_c741 = true := rfl

private theorem chk_klMinTree880_t2_b1_c742 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 886 klMinTree880_t2_b1_c742 = true := rfl

private theorem chk_klMinTree880_t2_b1_c743 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1615 klMinTree880_t2_b1_c743 = true := rfl

private theorem chk_klMinTree880_t2_b1_n744 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 157 klMinTree880_t2_b1_n744 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c741 chk_klMinTree880_t2_b1_c742 chk_klMinTree880_t2_b1_c743

private theorem chk_klMinTree880_t2_b1_c745 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 400 klMinTree880_t2_b1_c745 = true := rfl

private theorem chk_klMinTree880_t2_b1_c746 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1129 klMinTree880_t2_b1_c746 = true := rfl

private theorem chk_klMinTree880_t2_b1_c747 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1858 klMinTree880_t2_b1_c747 = true := rfl

private theorem chk_klMinTree880_t2_b1_n748 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 400 klMinTree880_t2_b1_n748 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c745 chk_klMinTree880_t2_b1_c746 chk_klMinTree880_t2_b1_c747

private theorem chk_klMinTree880_t2_b1_c749 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 643 klMinTree880_t2_b1_c749 = true := rfl

private theorem chk_klMinTree880_t2_b1_c750 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1372 klMinTree880_t2_b1_c750 = true := rfl

private theorem chk_klMinTree880_t2_b1_c751 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2101 klMinTree880_t2_b1_c751 = true := rfl

private theorem chk_klMinTree880_t2_b1_n752 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 643 klMinTree880_t2_b1_n752 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c749 chk_klMinTree880_t2_b1_c750 chk_klMinTree880_t2_b1_c751

private theorem chk_klMinTree880_t2_b1_n753 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 157 klMinTree880_t2_b1_n753 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n744 chk_klMinTree880_t2_b1_n748 chk_klMinTree880_t2_b1_n752

private theorem chk_klMinTree880_t2_b1_c754 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 238 klMinTree880_t2_b1_c754 = true := rfl

private theorem chk_klMinTree880_t2_b1_c755 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 967 klMinTree880_t2_b1_c755 = true := rfl

private theorem chk_klMinTree880_t2_b1_c756 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1696 klMinTree880_t2_b1_c756 = true := rfl

private theorem chk_klMinTree880_t2_b1_n757 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 238 klMinTree880_t2_b1_n757 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c754 chk_klMinTree880_t2_b1_c755 chk_klMinTree880_t2_b1_c756

private theorem chk_klMinTree880_t2_b1_c758 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 481 klMinTree880_t2_b1_c758 = true := rfl

private theorem chk_klMinTree880_t2_b1_c759 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1210 klMinTree880_t2_b1_c759 = true := rfl

private theorem chk_klMinTree880_t2_b1_c760 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1939 klMinTree880_t2_b1_c760 = true := rfl

private theorem chk_klMinTree880_t2_b1_n761 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 481 klMinTree880_t2_b1_n761 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c758 chk_klMinTree880_t2_b1_c759 chk_klMinTree880_t2_b1_c760

private theorem chk_klMinTree880_t2_b1_c762 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 724 klMinTree880_t2_b1_c762 = true := rfl

private theorem chk_klMinTree880_t2_b1_c763 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1453 klMinTree880_t2_b1_c763 = true := rfl

private theorem chk_klMinTree880_t2_b1_c764 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2182 klMinTree880_t2_b1_c764 = true := rfl

private theorem chk_klMinTree880_t2_b1_n765 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 724 klMinTree880_t2_b1_n765 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c762 chk_klMinTree880_t2_b1_c763 chk_klMinTree880_t2_b1_c764

private theorem chk_klMinTree880_t2_b1_n766 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 238 klMinTree880_t2_b1_n766 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n757 chk_klMinTree880_t2_b1_n761 chk_klMinTree880_t2_b1_n765

private theorem chk_klMinTree880_t2_b1_n767 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 76 klMinTree880_t2_b1_n767 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n740 chk_klMinTree880_t2_b1_n753 chk_klMinTree880_t2_b1_n766

private theorem chk_klMinTree880_t2_p112 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 22 klMinTree880_t2_p112 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n681 chk_klMinTree880_t2_b1_n727 chk_klMinTree880_t2_b1_n767

/-- Verified `klMinCheckSub2` certificate shard `TwoG` (`64,264` leaves). -/
theorem klMinTree880_checkTwoG :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 13 klMinTree880_t2_p111 = true ∧
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 22 klMinTree880_t2_p112 = true :=
  ⟨chk_klMinTree880_t2_p111, chk_klMinTree880_t2_p112⟩

end
