module

public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightySevenFiveTreeZero
public import Collatz.KrasikovLagariasEightySevenFiveTreeTwo

/-!
# Krasikov–Lagarias `γ = 7/8` (`0.875`) Check Shard `ZeroC`

Kernel-verified `klMinCheckSub0` leaf-inequality shard covering `4` depth-3 subtrees
(`p022`, `p100`, `p101`, `p102`; `66,804` leaves) of `klMinTree875_t0`.
-/

@[expose] public section

private theorem chk_klMinTree875_t0_c474 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 24 klMinTree875_t0_c474 = true := rfl

private theorem chk_klMinTree875_t0_c475 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 753 klMinTree875_t0_c475 = true := rfl

private theorem chk_klMinTree875_t0_c476 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1482 klMinTree875_t0_c476 = true := rfl

private theorem chk_klMinTree875_t0_n477 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 24 klMinTree875_t0_n477 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c474 chk_klMinTree875_t0_c475 chk_klMinTree875_t0_c476

private theorem chk_klMinTree875_t0_c478 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 267 klMinTree875_t0_c478 = true := rfl

private theorem chk_klMinTree875_t0_c479 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 510 klMinTree875_t0_c479 = true := rfl

private theorem chk_klMinTree875_t0_c480 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1239 klMinTree875_t0_c480 = true := rfl

private theorem chk_klMinTree875_t0_c481 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1968 klMinTree875_t0_c481 = true := rfl

private theorem chk_klMinTree875_t0_n482 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 510 klMinTree875_t0_n482 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c479 chk_klMinTree875_t0_c480 chk_klMinTree875_t0_c481

private theorem chk_klMinTree875_t0_n483 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 24 klMinTree875_t0_n483 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n477 chk_klMinTree875_t0_c478 chk_klMinTree875_t0_n482

private theorem chk_klMinTree875_t0_c484 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 105 klMinTree875_t0_c484 = true := rfl

private theorem chk_klMinTree875_t0_c485 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 348 klMinTree875_t0_c485 = true := rfl

private theorem chk_klMinTree875_t0_c486 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1077 klMinTree875_t0_c486 = true := rfl

private theorem chk_klMinTree875_t0_c487 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1806 klMinTree875_t0_c487 = true := rfl

private theorem chk_klMinTree875_t0_n488 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 348 klMinTree875_t0_n488 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c485 chk_klMinTree875_t0_c486 chk_klMinTree875_t0_c487

private theorem chk_klMinTree875_t0_c489 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 591 klMinTree875_t0_c489 = true := rfl

private theorem chk_klMinTree875_t0_c490 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1320 klMinTree875_t0_c490 = true := rfl

private theorem chk_klMinTree875_t0_c491 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 2049 klMinTree875_t0_c491 = true := rfl

private theorem chk_klMinTree875_t0_n492 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 591 klMinTree875_t0_n492 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c489 chk_klMinTree875_t0_c490 chk_klMinTree875_t0_c491

private theorem chk_klMinTree875_t0_n493 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 105 klMinTree875_t0_n493 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c484 chk_klMinTree875_t0_n488 chk_klMinTree875_t0_n492

private theorem chk_klMinTree875_t0_c494 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 186 klMinTree875_t0_c494 = true := rfl

private theorem chk_klMinTree875_t0_c495 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 429 klMinTree875_t0_c495 = true := rfl

private theorem chk_klMinTree875_t0_c496 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1158 klMinTree875_t0_c496 = true := rfl

private theorem chk_klMinTree875_t0_c497 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1887 klMinTree875_t0_c497 = true := rfl

private theorem chk_klMinTree875_t0_n498 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 429 klMinTree875_t0_n498 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c495 chk_klMinTree875_t0_c496 chk_klMinTree875_t0_c497

private theorem chk_klMinTree875_t0_c499 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 672 klMinTree875_t0_c499 = true := rfl

private theorem chk_klMinTree875_t0_c500 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1401 klMinTree875_t0_c500 = true := rfl

private theorem chk_klMinTree875_t0_c501 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 2130 klMinTree875_t0_c501 = true := rfl

private theorem chk_klMinTree875_t0_n502 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 672 klMinTree875_t0_n502 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c499 chk_klMinTree875_t0_c500 chk_klMinTree875_t0_c501

private theorem chk_klMinTree875_t0_n503 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 186 klMinTree875_t0_n503 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c494 chk_klMinTree875_t0_n498 chk_klMinTree875_t0_n502

private theorem chk_klMinTree875_t0_n504 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 24 klMinTree875_t0_n504 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n483 chk_klMinTree875_t0_n493 chk_klMinTree875_t0_n503

private theorem chk_klMinTree875_t0_c505 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 51 klMinTree875_t0_c505 = true := rfl

private theorem chk_klMinTree875_t0_c506 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 780 klMinTree875_t0_c506 = true := rfl

private theorem chk_klMinTree875_t0_c507 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1509 klMinTree875_t0_c507 = true := rfl

private theorem chk_klMinTree875_t0_n508 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 51 klMinTree875_t0_n508 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c505 chk_klMinTree875_t0_c506 chk_klMinTree875_t0_c507

private theorem chk_klMinTree875_t0_c509 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 294 klMinTree875_t0_c509 = true := rfl

private theorem chk_klMinTree875_t0_c510 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 537 klMinTree875_t0_c510 = true := rfl

private theorem chk_klMinTree875_t0_n511 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 51 klMinTree875_t0_n511 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n508 chk_klMinTree875_t0_c509 chk_klMinTree875_t0_c510

private theorem chk_klMinTree875_t0_c512 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 132 klMinTree875_t0_c512 = true := rfl

private theorem chk_klMinTree875_t0_c513 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 861 klMinTree875_t0_c513 = true := rfl

private theorem chk_klMinTree875_t0_c514 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1590 klMinTree875_t0_c514 = true := rfl

private theorem chk_klMinTree875_t0_n515 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 132 klMinTree875_t0_n515 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c512 chk_klMinTree875_t0_c513 chk_klMinTree875_t0_c514

private theorem chk_klMinTree875_t0_c516 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 375 klMinTree875_t0_c516 = true := rfl

private theorem chk_klMinTree875_t0_c517 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 618 klMinTree875_t0_c517 = true := rfl

private theorem chk_klMinTree875_t0_c518 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1347 klMinTree875_t0_c518 = true := rfl

private theorem chk_klMinTree875_t0_c519 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 2076 klMinTree875_t0_c519 = true := rfl

private theorem chk_klMinTree875_t0_n520 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 618 klMinTree875_t0_n520 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c517 chk_klMinTree875_t0_c518 chk_klMinTree875_t0_c519

private theorem chk_klMinTree875_t0_n521 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 132 klMinTree875_t0_n521 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n515 chk_klMinTree875_t0_c516 chk_klMinTree875_t0_n520

private theorem chk_klMinTree875_t0_c522 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 213 klMinTree875_t0_c522 = true := rfl

private theorem chk_klMinTree875_t0_c523 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 942 klMinTree875_t0_c523 = true := rfl

private theorem chk_klMinTree875_t0_c524 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1671 klMinTree875_t0_c524 = true := rfl

private theorem chk_klMinTree875_t0_n525 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 213 klMinTree875_t0_n525 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c522 chk_klMinTree875_t0_c523 chk_klMinTree875_t0_c524

private theorem chk_klMinTree875_t0_c526 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 456 klMinTree875_t0_c526 = true := rfl

private theorem chk_klMinTree875_t0_c527 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1185 klMinTree875_t0_c527 = true := rfl

private theorem chk_klMinTree875_t0_c528 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1914 klMinTree875_t0_c528 = true := rfl

private theorem chk_klMinTree875_t0_n529 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 456 klMinTree875_t0_n529 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c526 chk_klMinTree875_t0_c527 chk_klMinTree875_t0_c528

private theorem chk_klMinTree875_t0_c530 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 699 klMinTree875_t0_c530 = true := rfl

private theorem chk_klMinTree875_t0_n531 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 213 klMinTree875_t0_n531 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n525 chk_klMinTree875_t0_n529 chk_klMinTree875_t0_c530

private theorem chk_klMinTree875_t0_n532 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 51 klMinTree875_t0_n532 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n511 chk_klMinTree875_t0_n521 chk_klMinTree875_t0_n531

private theorem chk_klMinTree875_t0_c533 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 78 klMinTree875_t0_c533 = true := rfl

private theorem chk_klMinTree875_t0_c534 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 807 klMinTree875_t0_c534 = true := rfl

private theorem chk_klMinTree875_t0_c535 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1536 klMinTree875_t0_c535 = true := rfl

private theorem chk_klMinTree875_t0_n536 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 78 klMinTree875_t0_n536 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c533 chk_klMinTree875_t0_c534 chk_klMinTree875_t0_c535

private theorem chk_klMinTree875_t0_c537 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 321 klMinTree875_t0_c537 = true := rfl

private theorem chk_klMinTree875_t0_c538 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 564 klMinTree875_t0_c538 = true := rfl

private theorem chk_klMinTree875_t0_c539 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1293 klMinTree875_t0_c539 = true := rfl

private theorem chk_klMinTree875_t0_c540 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 2022 klMinTree875_t0_c540 = true := rfl

private theorem chk_klMinTree875_t0_n541 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 564 klMinTree875_t0_n541 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c538 chk_klMinTree875_t0_c539 chk_klMinTree875_t0_c540

private theorem chk_klMinTree875_t0_n542 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 78 klMinTree875_t0_n542 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n536 chk_klMinTree875_t0_c537 chk_klMinTree875_t0_n541

private theorem chk_klMinTree875_t0_c543 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 159 klMinTree875_t0_c543 = true := rfl

private theorem chk_klMinTree875_t0_c544 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 402 klMinTree875_t0_c544 = true := rfl

private theorem chk_klMinTree875_t0_c545 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1131 klMinTree875_t0_c545 = true := rfl

private theorem chk_klMinTree875_t0_c546 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1860 klMinTree875_t0_c546 = true := rfl

private theorem chk_klMinTree875_t0_n547 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 402 klMinTree875_t0_n547 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c544 chk_klMinTree875_t0_c545 chk_klMinTree875_t0_c546

private theorem chk_klMinTree875_t0_c548 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 645 klMinTree875_t0_c548 = true := rfl

private theorem chk_klMinTree875_t0_n549 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 159 klMinTree875_t0_n549 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c543 chk_klMinTree875_t0_n547 chk_klMinTree875_t0_c548

private theorem chk_klMinTree875_t0_c550 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 240 klMinTree875_t0_c550 = true := rfl

private theorem chk_klMinTree875_t0_c551 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 969 klMinTree875_t0_c551 = true := rfl

private theorem chk_klMinTree875_t0_c552 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1698 klMinTree875_t0_c552 = true := rfl

private theorem chk_klMinTree875_t0_n553 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 240 klMinTree875_t0_n553 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c550 chk_klMinTree875_t0_c551 chk_klMinTree875_t0_c552

private theorem chk_klMinTree875_t0_c554 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 483 klMinTree875_t0_c554 = true := rfl

private theorem chk_klMinTree875_t0_c555 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 726 klMinTree875_t0_c555 = true := rfl

private theorem chk_klMinTree875_t0_n556 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 240 klMinTree875_t0_n556 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n553 chk_klMinTree875_t0_c554 chk_klMinTree875_t0_c555

private theorem chk_klMinTree875_t0_n557 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 78 klMinTree875_t0_n557 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n542 chk_klMinTree875_t0_n549 chk_klMinTree875_t0_n556

private theorem chk_klMinTree875_t0_p022 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 24 klMinTree875_t0_p022 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n504 chk_klMinTree875_t0_n532 chk_klMinTree875_t0_n557

private theorem chk_klMinTree875_t0_c558 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 1 klMinTree875_t0_c558 = true := rfl

private theorem chk_klMinTree875_t0_c559 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 244 klMinTree875_t0_c559 = true := rfl

private theorem chk_klMinTree875_t0_c560 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 487 klMinTree875_t0_c560 = true := rfl

private theorem chk_klMinTree875_t0_n561 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 1 klMinTree875_t0_n561 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c558 chk_klMinTree875_t0_c559 chk_klMinTree875_t0_c560

private theorem chk_klMinTree875_t0_c562 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 82 klMinTree875_t0_c562 = true := rfl

private theorem chk_klMinTree875_t0_c563 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 325 klMinTree875_t0_c563 = true := rfl

private theorem chk_klMinTree875_t0_c564 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 568 klMinTree875_t0_c564 = true := rfl

private theorem chk_klMinTree875_t0_n565 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 82 klMinTree875_t0_n565 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c562 chk_klMinTree875_t0_c563 chk_klMinTree875_t0_c564

private theorem chk_klMinTree875_t0_c566 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 163 klMinTree875_t0_c566 = true := rfl

private theorem chk_klMinTree875_t0_c567 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 406 klMinTree875_t0_c567 = true := rfl

private theorem chk_klMinTree875_t0_c568 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 649 klMinTree875_t0_c568 = true := rfl

private theorem chk_klMinTree875_t0_n569 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 163 klMinTree875_t0_n569 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c566 chk_klMinTree875_t0_c567 chk_klMinTree875_t0_c568

private theorem chk_klMinTree875_t0_n570 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 1 klMinTree875_t0_n570 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n561 chk_klMinTree875_t0_n565 chk_klMinTree875_t0_n569

private theorem chk_klMinTree875_t0_c571 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 28 klMinTree875_t0_c571 = true := rfl

private theorem chk_klMinTree875_t0_c572 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 271 klMinTree875_t0_c572 = true := rfl

private theorem chk_klMinTree875_t0_c573 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 514 klMinTree875_t0_c573 = true := rfl

private theorem chk_klMinTree875_t0_c574 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1243 klMinTree875_t0_c574 = true := rfl

private theorem chk_klMinTree875_t0_c575 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1972 klMinTree875_t0_c575 = true := rfl

private theorem chk_klMinTree875_t0_n576 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 514 klMinTree875_t0_n576 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c573 chk_klMinTree875_t0_c574 chk_klMinTree875_t0_c575

private theorem chk_klMinTree875_t0_n577 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 28 klMinTree875_t0_n577 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c571 chk_klMinTree875_t0_c572 chk_klMinTree875_t0_n576

private theorem chk_klMinTree875_t0_c578 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 109 klMinTree875_t0_c578 = true := rfl

private theorem chk_klMinTree875_t0_c579 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 352 klMinTree875_t0_c579 = true := rfl

private theorem chk_klMinTree875_t0_c580 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 595 klMinTree875_t0_c580 = true := rfl

private theorem chk_klMinTree875_t0_n581 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 109 klMinTree875_t0_n581 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c578 chk_klMinTree875_t0_c579 chk_klMinTree875_t0_c580

private theorem chk_klMinTree875_t0_c582 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 190 klMinTree875_t0_c582 = true := rfl

private theorem chk_klMinTree875_t0_c583 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 433 klMinTree875_t0_c583 = true := rfl

private theorem chk_klMinTree875_t0_c584 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 676 klMinTree875_t0_c584 = true := rfl

private theorem chk_klMinTree875_t0_n585 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 190 klMinTree875_t0_n585 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c582 chk_klMinTree875_t0_c583 chk_klMinTree875_t0_c584

private theorem chk_klMinTree875_t0_n586 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 28 klMinTree875_t0_n586 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n577 chk_klMinTree875_t0_n581 chk_klMinTree875_t0_n585

private theorem chk_klMinTree875_t0_c587 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 55 klMinTree875_t0_c587 = true := rfl

private theorem chk_klMinTree875_t0_c588 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 298 klMinTree875_t0_c588 = true := rfl

private theorem chk_klMinTree875_t0_c589 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 541 klMinTree875_t0_c589 = true := rfl

private theorem chk_klMinTree875_t0_n590 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 55 klMinTree875_t0_n590 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c587 chk_klMinTree875_t0_c588 chk_klMinTree875_t0_c589

private theorem chk_klMinTree875_t0_c591 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 136 klMinTree875_t0_c591 = true := rfl

private theorem chk_klMinTree875_t0_c592 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 379 klMinTree875_t0_c592 = true := rfl

private theorem chk_klMinTree875_t0_c593 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 622 klMinTree875_t0_c593 = true := rfl

private theorem chk_klMinTree875_t0_n594 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 136 klMinTree875_t0_n594 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c591 chk_klMinTree875_t0_c592 chk_klMinTree875_t0_c593

private theorem chk_klMinTree875_t0_c595 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 217 klMinTree875_t0_c595 = true := rfl

private theorem chk_klMinTree875_t0_c596 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 460 klMinTree875_t0_c596 = true := rfl

private theorem chk_klMinTree875_t0_c597 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 703 klMinTree875_t0_c597 = true := rfl

private theorem chk_klMinTree875_t0_n598 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 217 klMinTree875_t0_n598 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c595 chk_klMinTree875_t0_c596 chk_klMinTree875_t0_c597

private theorem chk_klMinTree875_t0_n599 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 55 klMinTree875_t0_n599 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n590 chk_klMinTree875_t0_n594 chk_klMinTree875_t0_n598

private theorem chk_klMinTree875_t0_p100 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 1 klMinTree875_t0_p100 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n570 chk_klMinTree875_t0_n586 chk_klMinTree875_t0_n599

private theorem chk_klMinTree875_t0_c600 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 10 klMinTree875_t0_c600 = true := rfl

private theorem chk_klMinTree875_t0_c601 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 253 klMinTree875_t0_c601 = true := rfl

private theorem chk_klMinTree875_t0_c602 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 496 klMinTree875_t0_c602 = true := rfl

private theorem chk_klMinTree875_t0_n603 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 10 klMinTree875_t0_n603 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c600 chk_klMinTree875_t0_c601 chk_klMinTree875_t0_c602

private theorem chk_klMinTree875_t0_c604 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 91 klMinTree875_t0_c604 = true := rfl

private theorem chk_klMinTree875_t0_c605 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 334 klMinTree875_t0_c605 = true := rfl

private theorem chk_klMinTree875_t0_c606 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 577 klMinTree875_t0_c606 = true := rfl

private theorem chk_klMinTree875_t0_n607 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 91 klMinTree875_t0_n607 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c604 chk_klMinTree875_t0_c605 chk_klMinTree875_t0_c606

private theorem chk_klMinTree875_t0_c608 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 172 klMinTree875_t0_c608 = true := rfl

private theorem chk_klMinTree875_t0_c609 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 415 klMinTree875_t0_c609 = true := rfl

private theorem chk_klMinTree875_t0_c610 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 658 klMinTree875_t0_c610 = true := rfl

private theorem chk_klMinTree875_t0_n611 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 172 klMinTree875_t0_n611 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c608 chk_klMinTree875_t0_c609 chk_klMinTree875_t0_c610

private theorem chk_klMinTree875_t0_n612 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 10 klMinTree875_t0_n612 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n603 chk_klMinTree875_t0_n607 chk_klMinTree875_t0_n611

private theorem chk_klMinTree875_t0_c613 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 37 klMinTree875_t0_c613 = true := rfl

private theorem chk_klMinTree875_t0_c614 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 280 klMinTree875_t0_c614 = true := rfl

private theorem chk_klMinTree875_t0_c615 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1009 klMinTree875_t0_c615 = true := rfl

private theorem chk_klMinTree875_t0_c616 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1738 klMinTree875_t0_c616 = true := rfl

private theorem chk_klMinTree875_t0_n617 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 280 klMinTree875_t0_n617 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c614 chk_klMinTree875_t0_c615 chk_klMinTree875_t0_c616

private theorem chk_klMinTree875_t0_c618 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 523 klMinTree875_t0_c618 = true := rfl

private theorem chk_klMinTree875_t0_n619 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 37 klMinTree875_t0_n619 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c613 chk_klMinTree875_t0_n617 chk_klMinTree875_t0_c618

private theorem chk_klMinTree875_t0_c620 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 118 klMinTree875_t0_c620 = true := rfl

private theorem chk_klMinTree875_t0_c621 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 361 klMinTree875_t0_c621 = true := rfl

private theorem chk_klMinTree875_t0_c622 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 604 klMinTree875_t0_c622 = true := rfl

private theorem chk_klMinTree875_t0_c623 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1333 klMinTree875_t0_c623 = true := rfl

private theorem chk_klMinTree875_t0_c624 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 2062 klMinTree875_t0_c624 = true := rfl

private theorem chk_klMinTree875_t0_n625 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 604 klMinTree875_t0_n625 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c622 chk_klMinTree875_t0_c623 chk_klMinTree875_t0_c624

private theorem chk_klMinTree875_t0_n626 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 118 klMinTree875_t0_n626 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c620 chk_klMinTree875_t0_c621 chk_klMinTree875_t0_n625

private theorem chk_klMinTree875_t0_c627 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 199 klMinTree875_t0_c627 = true := rfl

private theorem chk_klMinTree875_t0_c628 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 442 klMinTree875_t0_c628 = true := rfl

private theorem chk_klMinTree875_t0_c629 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 685 klMinTree875_t0_c629 = true := rfl

private theorem chk_klMinTree875_t0_n630 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 199 klMinTree875_t0_n630 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c627 chk_klMinTree875_t0_c628 chk_klMinTree875_t0_c629

private theorem chk_klMinTree875_t0_n631 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 37 klMinTree875_t0_n631 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n619 chk_klMinTree875_t0_n626 chk_klMinTree875_t0_n630

private theorem chk_klMinTree875_t0_c632 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 64 klMinTree875_t0_c632 = true := rfl

private theorem chk_klMinTree875_t0_c633 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 307 klMinTree875_t0_c633 = true := rfl

private theorem chk_klMinTree875_t0_c634 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 550 klMinTree875_t0_c634 = true := rfl

private theorem chk_klMinTree875_t0_n635 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 64 klMinTree875_t0_n635 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c632 chk_klMinTree875_t0_c633 chk_klMinTree875_t0_c634

private theorem chk_klMinTree875_t0_c636 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 145 klMinTree875_t0_c636 = true := rfl

private theorem chk_klMinTree875_t0_c637 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 388 klMinTree875_t0_c637 = true := rfl

private theorem chk_klMinTree875_t0_c638 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 631 klMinTree875_t0_c638 = true := rfl

private theorem chk_klMinTree875_t0_n639 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 145 klMinTree875_t0_n639 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c636 chk_klMinTree875_t0_c637 chk_klMinTree875_t0_c638

private theorem chk_klMinTree875_t0_c640 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 226 klMinTree875_t0_c640 = true := rfl

private theorem chk_klMinTree875_t0_c641 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 469 klMinTree875_t0_c641 = true := rfl

private theorem chk_klMinTree875_t0_c642 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 712 klMinTree875_t0_c642 = true := rfl

private theorem chk_klMinTree875_t0_n643 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 226 klMinTree875_t0_n643 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c640 chk_klMinTree875_t0_c641 chk_klMinTree875_t0_c642

private theorem chk_klMinTree875_t0_n644 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 64 klMinTree875_t0_n644 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n635 chk_klMinTree875_t0_n639 chk_klMinTree875_t0_n643

private theorem chk_klMinTree875_t0_p101 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 10 klMinTree875_t0_p101 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n612 chk_klMinTree875_t0_n631 chk_klMinTree875_t0_n644

private theorem chk_klMinTree875_t0_c645 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 19 klMinTree875_t0_c645 = true := rfl

private theorem chk_klMinTree875_t0_c646 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 262 klMinTree875_t0_c646 = true := rfl

private theorem chk_klMinTree875_t0_c647 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 505 klMinTree875_t0_c647 = true := rfl

private theorem chk_klMinTree875_t0_c648 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1234 klMinTree875_t0_c648 = true := rfl

private theorem chk_klMinTree875_t0_c649 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1963 klMinTree875_t0_c649 = true := rfl

private theorem chk_klMinTree875_t0_n650 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 505 klMinTree875_t0_n650 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c647 chk_klMinTree875_t0_c648 chk_klMinTree875_t0_c649

private theorem chk_klMinTree875_t0_n651 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 19 klMinTree875_t0_n651 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c645 chk_klMinTree875_t0_c646 chk_klMinTree875_t0_n650

private theorem chk_klMinTree875_t0_c652 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 100 klMinTree875_t0_c652 = true := rfl

private theorem chk_klMinTree875_t0_c653 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 829 klMinTree875_t0_c653 = true := rfl

private theorem chk_klMinTree875_t0_c654 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1558 klMinTree875_t0_c654 = true := rfl

private theorem chk_klMinTree875_t0_n655 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 100 klMinTree875_t0_n655 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c652 chk_klMinTree875_t0_c653 chk_klMinTree875_t0_c654

private theorem chk_klMinTree875_t0_c656 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 343 klMinTree875_t0_c656 = true := rfl

private theorem chk_klMinTree875_t0_c657 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 586 klMinTree875_t0_c657 = true := rfl

private theorem chk_klMinTree875_t0_n658 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 100 klMinTree875_t0_n658 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n655 chk_klMinTree875_t0_c656 chk_klMinTree875_t0_c657

private theorem chk_klMinTree875_t0_c659 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 181 klMinTree875_t0_c659 = true := rfl

private theorem chk_klMinTree875_t0_c660 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 424 klMinTree875_t0_c660 = true := rfl

private theorem chk_klMinTree875_t0_c661 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 667 klMinTree875_t0_c661 = true := rfl

private theorem chk_klMinTree875_t0_n662 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 181 klMinTree875_t0_n662 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c659 chk_klMinTree875_t0_c660 chk_klMinTree875_t0_c661

private theorem chk_klMinTree875_t0_n663 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 19 klMinTree875_t0_n663 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n651 chk_klMinTree875_t0_n658 chk_klMinTree875_t0_n662

private theorem chk_klMinTree875_t0_c664 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 46 klMinTree875_t0_c664 = true := rfl

private theorem chk_klMinTree875_t0_c665 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 775 klMinTree875_t0_c665 = true := rfl

private theorem chk_klMinTree875_t0_c666 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1504 klMinTree875_t0_c666 = true := rfl

private theorem chk_klMinTree875_t0_n667 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 46 klMinTree875_t0_n667 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c664 chk_klMinTree875_t0_c665 chk_klMinTree875_t0_c666

private theorem chk_klMinTree875_t0_c668 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 289 klMinTree875_t0_c668 = true := rfl

private theorem chk_klMinTree875_t0_c669 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 532 klMinTree875_t0_c669 = true := rfl

private theorem chk_klMinTree875_t0_n670 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 46 klMinTree875_t0_n670 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n667 chk_klMinTree875_t0_c668 chk_klMinTree875_t0_c669

private theorem chk_klMinTree875_t0_c671 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 127 klMinTree875_t0_c671 = true := rfl

private theorem chk_klMinTree875_t0_c672 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 370 klMinTree875_t0_c672 = true := rfl

private theorem chk_klMinTree875_t0_c673 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 613 klMinTree875_t0_c673 = true := rfl

private theorem chk_klMinTree875_t0_n674 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 127 klMinTree875_t0_n674 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c671 chk_klMinTree875_t0_c672 chk_klMinTree875_t0_c673

private theorem chk_klMinTree875_t0_c675 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 208 klMinTree875_t0_c675 = true := rfl

private theorem chk_klMinTree875_t0_c676 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 451 klMinTree875_t0_c676 = true := rfl

private theorem chk_klMinTree875_t0_c677 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 694 klMinTree875_t0_c677 = true := rfl

private theorem chk_klMinTree875_t0_n678 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 208 klMinTree875_t0_n678 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c675 chk_klMinTree875_t0_c676 chk_klMinTree875_t0_c677

private theorem chk_klMinTree875_t0_n679 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 46 klMinTree875_t0_n679 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n670 chk_klMinTree875_t0_n674 chk_klMinTree875_t0_n678

private theorem chk_klMinTree875_t0_c680 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 73 klMinTree875_t0_c680 = true := rfl

private theorem chk_klMinTree875_t0_c681 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 316 klMinTree875_t0_c681 = true := rfl

private theorem chk_klMinTree875_t0_c682 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 559 klMinTree875_t0_c682 = true := rfl

private theorem chk_klMinTree875_t0_n683 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 73 klMinTree875_t0_n683 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c680 chk_klMinTree875_t0_c681 chk_klMinTree875_t0_c682

private theorem chk_klMinTree875_t0_c684 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 154 klMinTree875_t0_c684 = true := rfl

private theorem chk_klMinTree875_t0_c685 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 397 klMinTree875_t0_c685 = true := rfl

private theorem chk_klMinTree875_t0_c686 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1126 klMinTree875_t0_c686 = true := rfl

private theorem chk_klMinTree875_t0_c687 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1855 klMinTree875_t0_c687 = true := rfl

private theorem chk_klMinTree875_t0_n688 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 397 klMinTree875_t0_n688 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c685 chk_klMinTree875_t0_c686 chk_klMinTree875_t0_c687

private theorem chk_klMinTree875_t0_c689 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 640 klMinTree875_t0_c689 = true := rfl

private theorem chk_klMinTree875_t0_n690 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 154 klMinTree875_t0_n690 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c684 chk_klMinTree875_t0_n688 chk_klMinTree875_t0_c689

private theorem chk_klMinTree875_t0_c691 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 235 klMinTree875_t0_c691 = true := rfl

private theorem chk_klMinTree875_t0_c692 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 478 klMinTree875_t0_c692 = true := rfl

private theorem chk_klMinTree875_t0_c693 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 721 klMinTree875_t0_c693 = true := rfl

private theorem chk_klMinTree875_t0_n694 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 235 klMinTree875_t0_n694 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c691 chk_klMinTree875_t0_c692 chk_klMinTree875_t0_c693

private theorem chk_klMinTree875_t0_n695 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 73 klMinTree875_t0_n695 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n683 chk_klMinTree875_t0_n690 chk_klMinTree875_t0_n694

private theorem chk_klMinTree875_t0_p102 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 19 klMinTree875_t0_p102 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n663 chk_klMinTree875_t0_n679 chk_klMinTree875_t0_n695

/-- Verified `klMinCheckSub0` certificate shard `ZeroC` (`66,804` leaves). -/
theorem klMinTree875_checkZeroC :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 24 klMinTree875_t0_p022 = true ∧
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 1 klMinTree875_t0_p100 = true ∧
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 10 klMinTree875_t0_p101 = true ∧
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 19 klMinTree875_t0_p102 = true :=
  ⟨chk_klMinTree875_t0_p022, chk_klMinTree875_t0_p100, chk_klMinTree875_t0_p101, chk_klMinTree875_t0_p102⟩

end
