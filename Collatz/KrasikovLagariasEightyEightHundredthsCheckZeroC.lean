module

public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeZero
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeTwo

/-!
# Krasikov–Lagarias `γ = 22/25 = 0.880` Check Shard `ZeroC`

Kernel-verified `klMinCheckSub0` leaf-inequality shard covering `2` depth-3 subtrees
(`p011`, `p012`; `55,848` leaves) of `klMinTree880_t0`.
-/

@[expose] public section

private theorem chk_klMinTree880_t0_b0_c483 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 12 klMinTree880_t0_b0_c483 = true := rfl

private theorem chk_klMinTree880_t0_b0_c484 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 741 klMinTree880_t0_b0_c484 = true := rfl

private theorem chk_klMinTree880_t0_b0_c485 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1470 klMinTree880_t0_b0_c485 = true := rfl

private theorem chk_klMinTree880_t0_b0_n486 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 12 klMinTree880_t0_b0_n486 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c483 chk_klMinTree880_t0_b0_c484 chk_klMinTree880_t0_b0_c485

private theorem chk_klMinTree880_t0_b0_c487 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 255 klMinTree880_t0_b0_c487 = true := rfl

private theorem chk_klMinTree880_t0_b0_c488 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 984 klMinTree880_t0_b0_c488 = true := rfl

private theorem chk_klMinTree880_t0_b0_c489 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1713 klMinTree880_t0_b0_c489 = true := rfl

private theorem chk_klMinTree880_t0_b0_n490 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 255 klMinTree880_t0_b0_n490 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c487 chk_klMinTree880_t0_b0_c488 chk_klMinTree880_t0_b0_c489

private theorem chk_klMinTree880_t0_b0_c491 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 498 klMinTree880_t0_b0_c491 = true := rfl

private theorem chk_klMinTree880_t0_b0_c492 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1227 klMinTree880_t0_b0_c492 = true := rfl

private theorem chk_klMinTree880_t0_b0_c493 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1956 klMinTree880_t0_b0_c493 = true := rfl

private theorem chk_klMinTree880_t0_b0_n494 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 498 klMinTree880_t0_b0_n494 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c491 chk_klMinTree880_t0_b0_c492 chk_klMinTree880_t0_b0_c493

private theorem chk_klMinTree880_t0_b0_n495 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 12 klMinTree880_t0_b0_n495 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n486 chk_klMinTree880_t0_b0_n490 chk_klMinTree880_t0_b0_n494

private theorem chk_klMinTree880_t0_b0_c496 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 93 klMinTree880_t0_b0_c496 = true := rfl

private theorem chk_klMinTree880_t0_b0_c497 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 822 klMinTree880_t0_b0_c497 = true := rfl

private theorem chk_klMinTree880_t0_b0_c498 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1551 klMinTree880_t0_b0_c498 = true := rfl

private theorem chk_klMinTree880_t0_b0_n499 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 93 klMinTree880_t0_b0_n499 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c496 chk_klMinTree880_t0_b0_c497 chk_klMinTree880_t0_b0_c498

private theorem chk_klMinTree880_t0_b0_c500 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 336 klMinTree880_t0_b0_c500 = true := rfl

private theorem chk_klMinTree880_t0_b0_c501 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1065 klMinTree880_t0_b0_c501 = true := rfl

private theorem chk_klMinTree880_t0_b0_c502 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1794 klMinTree880_t0_b0_c502 = true := rfl

private theorem chk_klMinTree880_t0_b0_n503 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 336 klMinTree880_t0_b0_n503 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c500 chk_klMinTree880_t0_b0_c501 chk_klMinTree880_t0_b0_c502

private theorem chk_klMinTree880_t0_b0_c504 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 579 klMinTree880_t0_b0_c504 = true := rfl

private theorem chk_klMinTree880_t0_b0_c505 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1308 klMinTree880_t0_b0_c505 = true := rfl

private theorem chk_klMinTree880_t0_b0_c506 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2037 klMinTree880_t0_b0_c506 = true := rfl

private theorem chk_klMinTree880_t0_b0_n507 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 579 klMinTree880_t0_b0_n507 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c504 chk_klMinTree880_t0_b0_c505 chk_klMinTree880_t0_b0_c506

private theorem chk_klMinTree880_t0_b0_n508 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 93 klMinTree880_t0_b0_n508 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n499 chk_klMinTree880_t0_b0_n503 chk_klMinTree880_t0_b0_n507

private theorem chk_klMinTree880_t0_b0_c509 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 174 klMinTree880_t0_b0_c509 = true := rfl

private theorem chk_klMinTree880_t0_b0_c510 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 903 klMinTree880_t0_b0_c510 = true := rfl

private theorem chk_klMinTree880_t0_b0_c511 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1632 klMinTree880_t0_b0_c511 = true := rfl

private theorem chk_klMinTree880_t0_b0_n512 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 174 klMinTree880_t0_b0_n512 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c509 chk_klMinTree880_t0_b0_c510 chk_klMinTree880_t0_b0_c511

private theorem chk_klMinTree880_t0_b0_c513 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 417 klMinTree880_t0_b0_c513 = true := rfl

private theorem chk_klMinTree880_t0_b0_c514 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1146 klMinTree880_t0_b0_c514 = true := rfl

private theorem chk_klMinTree880_t0_b0_c515 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1875 klMinTree880_t0_b0_c515 = true := rfl

private theorem chk_klMinTree880_t0_b0_n516 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 417 klMinTree880_t0_b0_n516 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c513 chk_klMinTree880_t0_b0_c514 chk_klMinTree880_t0_b0_c515

private theorem chk_klMinTree880_t0_b0_c517 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 660 klMinTree880_t0_b0_c517 = true := rfl

private theorem chk_klMinTree880_t0_b0_c518 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1389 klMinTree880_t0_b0_c518 = true := rfl

private theorem chk_klMinTree880_t0_b0_c519 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2118 klMinTree880_t0_b0_c519 = true := rfl

private theorem chk_klMinTree880_t0_b0_n520 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 660 klMinTree880_t0_b0_n520 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c517 chk_klMinTree880_t0_b0_c518 chk_klMinTree880_t0_b0_c519

private theorem chk_klMinTree880_t0_b0_n521 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 174 klMinTree880_t0_b0_n521 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n512 chk_klMinTree880_t0_b0_n516 chk_klMinTree880_t0_b0_n520

private theorem chk_klMinTree880_t0_b0_n522 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 12 klMinTree880_t0_b0_n522 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n495 chk_klMinTree880_t0_b0_n508 chk_klMinTree880_t0_b0_n521

private theorem chk_klMinTree880_t0_b0_c523 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 39 klMinTree880_t0_b0_c523 = true := rfl

private theorem chk_klMinTree880_t0_b0_c524 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 768 klMinTree880_t0_b0_c524 = true := rfl

private theorem chk_klMinTree880_t0_b0_c525 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1497 klMinTree880_t0_b0_c525 = true := rfl

private theorem chk_klMinTree880_t0_b0_n526 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 39 klMinTree880_t0_b0_n526 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c523 chk_klMinTree880_t0_b0_c524 chk_klMinTree880_t0_b0_c525

private theorem chk_klMinTree880_t0_b0_c527 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 282 klMinTree880_t0_b0_c527 = true := rfl

private theorem chk_klMinTree880_t0_b0_c528 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1011 klMinTree880_t0_b0_c528 = true := rfl

private theorem chk_klMinTree880_t0_b0_c529 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1740 klMinTree880_t0_b0_c529 = true := rfl

private theorem chk_klMinTree880_t0_b0_n530 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 282 klMinTree880_t0_b0_n530 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c527 chk_klMinTree880_t0_b0_c528 chk_klMinTree880_t0_b0_c529

private theorem chk_klMinTree880_t0_b0_c531 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 525 klMinTree880_t0_b0_c531 = true := rfl

private theorem chk_klMinTree880_t0_b0_c532 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1254 klMinTree880_t0_b0_c532 = true := rfl

private theorem chk_klMinTree880_t0_b0_c533 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1983 klMinTree880_t0_b0_c533 = true := rfl

private theorem chk_klMinTree880_t0_b0_n534 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 525 klMinTree880_t0_b0_n534 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c531 chk_klMinTree880_t0_b0_c532 chk_klMinTree880_t0_b0_c533

private theorem chk_klMinTree880_t0_b0_n535 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 39 klMinTree880_t0_b0_n535 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n526 chk_klMinTree880_t0_b0_n530 chk_klMinTree880_t0_b0_n534

private theorem chk_klMinTree880_t0_b0_c536 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 120 klMinTree880_t0_b0_c536 = true := rfl

private theorem chk_klMinTree880_t0_b0_c537 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 849 klMinTree880_t0_b0_c537 = true := rfl

private theorem chk_klMinTree880_t0_b0_c538 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 3036 klMinTree880_t0_b0_c538 = true := rfl

private theorem chk_klMinTree880_t0_b0_c539 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 5223 klMinTree880_t0_b0_c539 = true := rfl

private theorem chk_klMinTree880_t0_b0_n540 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 849 klMinTree880_t0_b0_n540 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c537 chk_klMinTree880_t0_b0_c538 chk_klMinTree880_t0_b0_c539

private theorem chk_klMinTree880_t0_b0_c541 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1578 klMinTree880_t0_b0_c541 = true := rfl

private theorem chk_klMinTree880_t0_b0_n542 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 120 klMinTree880_t0_b0_n542 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c536 chk_klMinTree880_t0_b0_n540 chk_klMinTree880_t0_b0_c541

private theorem chk_klMinTree880_t0_b0_c543 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 363 klMinTree880_t0_b0_c543 = true := rfl

private theorem chk_klMinTree880_t0_b0_c544 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1092 klMinTree880_t0_b0_c544 = true := rfl

private theorem chk_klMinTree880_t0_b0_c545 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1821 klMinTree880_t0_b0_c545 = true := rfl

private theorem chk_klMinTree880_t0_b0_n546 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 363 klMinTree880_t0_b0_n546 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c543 chk_klMinTree880_t0_b0_c544 chk_klMinTree880_t0_b0_c545

private theorem chk_klMinTree880_t0_b0_c547 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 606 klMinTree880_t0_b0_c547 = true := rfl

private theorem chk_klMinTree880_t0_b0_c548 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1335 klMinTree880_t0_b0_c548 = true := rfl

private theorem chk_klMinTree880_t0_b0_c549 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2064 klMinTree880_t0_b0_c549 = true := rfl

private theorem chk_klMinTree880_t0_b0_n550 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 606 klMinTree880_t0_b0_n550 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c547 chk_klMinTree880_t0_b0_c548 chk_klMinTree880_t0_b0_c549

private theorem chk_klMinTree880_t0_b0_n551 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 120 klMinTree880_t0_b0_n551 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n542 chk_klMinTree880_t0_b0_n546 chk_klMinTree880_t0_b0_n550

private theorem chk_klMinTree880_t0_b0_c552 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 201 klMinTree880_t0_b0_c552 = true := rfl

private theorem chk_klMinTree880_t0_b0_c553 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 930 klMinTree880_t0_b0_c553 = true := rfl

private theorem chk_klMinTree880_t0_b0_c554 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1659 klMinTree880_t0_b0_c554 = true := rfl

private theorem chk_klMinTree880_t0_b0_n555 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 201 klMinTree880_t0_b0_n555 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c552 chk_klMinTree880_t0_b0_c553 chk_klMinTree880_t0_b0_c554

private theorem chk_klMinTree880_t0_b0_c556 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 444 klMinTree880_t0_b0_c556 = true := rfl

private theorem chk_klMinTree880_t0_b0_c557 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1173 klMinTree880_t0_b0_c557 = true := rfl

private theorem chk_klMinTree880_t0_b0_c558 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1902 klMinTree880_t0_b0_c558 = true := rfl

private theorem chk_klMinTree880_t0_b0_n559 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 444 klMinTree880_t0_b0_n559 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c556 chk_klMinTree880_t0_b0_c557 chk_klMinTree880_t0_b0_c558

private theorem chk_klMinTree880_t0_b0_c560 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 687 klMinTree880_t0_b0_c560 = true := rfl

private theorem chk_klMinTree880_t0_b0_c561 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1416 klMinTree880_t0_b0_c561 = true := rfl

private theorem chk_klMinTree880_t0_b0_c562 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2145 klMinTree880_t0_b0_c562 = true := rfl

private theorem chk_klMinTree880_t0_b0_n563 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 687 klMinTree880_t0_b0_n563 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c560 chk_klMinTree880_t0_b0_c561 chk_klMinTree880_t0_b0_c562

private theorem chk_klMinTree880_t0_b0_n564 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 201 klMinTree880_t0_b0_n564 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n555 chk_klMinTree880_t0_b0_n559 chk_klMinTree880_t0_b0_n563

private theorem chk_klMinTree880_t0_b0_n565 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 39 klMinTree880_t0_b0_n565 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n535 chk_klMinTree880_t0_b0_n551 chk_klMinTree880_t0_b0_n564

private theorem chk_klMinTree880_t0_b0_c566 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 66 klMinTree880_t0_b0_c566 = true := rfl

private theorem chk_klMinTree880_t0_b0_c567 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 795 klMinTree880_t0_b0_c567 = true := rfl

private theorem chk_klMinTree880_t0_b0_c568 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1524 klMinTree880_t0_b0_c568 = true := rfl

private theorem chk_klMinTree880_t0_b0_n569 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 66 klMinTree880_t0_b0_n569 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c566 chk_klMinTree880_t0_b0_c567 chk_klMinTree880_t0_b0_c568

private theorem chk_klMinTree880_t0_b0_c570 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 309 klMinTree880_t0_b0_c570 = true := rfl

private theorem chk_klMinTree880_t0_b0_c571 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1038 klMinTree880_t0_b0_c571 = true := rfl

private theorem chk_klMinTree880_t0_b0_c572 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1767 klMinTree880_t0_b0_c572 = true := rfl

private theorem chk_klMinTree880_t0_b0_n573 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 309 klMinTree880_t0_b0_n573 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c570 chk_klMinTree880_t0_b0_c571 chk_klMinTree880_t0_b0_c572

private theorem chk_klMinTree880_t0_b0_c574 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 552 klMinTree880_t0_b0_c574 = true := rfl

private theorem chk_klMinTree880_t0_b0_c575 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1281 klMinTree880_t0_b0_c575 = true := rfl

private theorem chk_klMinTree880_t0_b0_c576 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2010 klMinTree880_t0_b0_c576 = true := rfl

private theorem chk_klMinTree880_t0_b0_n577 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 552 klMinTree880_t0_b0_n577 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c574 chk_klMinTree880_t0_b0_c575 chk_klMinTree880_t0_b0_c576

private theorem chk_klMinTree880_t0_b0_n578 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 66 klMinTree880_t0_b0_n578 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n569 chk_klMinTree880_t0_b0_n573 chk_klMinTree880_t0_b0_n577

private theorem chk_klMinTree880_t0_b0_c579 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 147 klMinTree880_t0_b0_c579 = true := rfl

private theorem chk_klMinTree880_t0_b0_c580 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 876 klMinTree880_t0_b0_c580 = true := rfl

private theorem chk_klMinTree880_t0_b0_c581 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1605 klMinTree880_t0_b0_c581 = true := rfl

private theorem chk_klMinTree880_t0_b0_n582 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 147 klMinTree880_t0_b0_n582 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c579 chk_klMinTree880_t0_b0_c580 chk_klMinTree880_t0_b0_c581

private theorem chk_klMinTree880_t0_b0_c583 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 390 klMinTree880_t0_b0_c583 = true := rfl

private theorem chk_klMinTree880_t0_b0_c584 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1119 klMinTree880_t0_b0_c584 = true := rfl

private theorem chk_klMinTree880_t0_b0_c585 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1848 klMinTree880_t0_b0_c585 = true := rfl

private theorem chk_klMinTree880_t0_b0_n586 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 390 klMinTree880_t0_b0_n586 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c583 chk_klMinTree880_t0_b0_c584 chk_klMinTree880_t0_b0_c585

private theorem chk_klMinTree880_t0_b0_c587 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 633 klMinTree880_t0_b0_c587 = true := rfl

private theorem chk_klMinTree880_t0_b0_c588 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1362 klMinTree880_t0_b0_c588 = true := rfl

private theorem chk_klMinTree880_t0_b0_c589 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2091 klMinTree880_t0_b0_c589 = true := rfl

private theorem chk_klMinTree880_t0_b0_n590 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 633 klMinTree880_t0_b0_n590 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c587 chk_klMinTree880_t0_b0_c588 chk_klMinTree880_t0_b0_c589

private theorem chk_klMinTree880_t0_b0_n591 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 147 klMinTree880_t0_b0_n591 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n582 chk_klMinTree880_t0_b0_n586 chk_klMinTree880_t0_b0_n590

private theorem chk_klMinTree880_t0_b0_c592 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 228 klMinTree880_t0_b0_c592 = true := rfl

private theorem chk_klMinTree880_t0_b0_c593 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 957 klMinTree880_t0_b0_c593 = true := rfl

private theorem chk_klMinTree880_t0_b0_c594 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1686 klMinTree880_t0_b0_c594 = true := rfl

private theorem chk_klMinTree880_t0_b0_n595 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 228 klMinTree880_t0_b0_n595 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c592 chk_klMinTree880_t0_b0_c593 chk_klMinTree880_t0_b0_c594

private theorem chk_klMinTree880_t0_b0_c596 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 471 klMinTree880_t0_b0_c596 = true := rfl

private theorem chk_klMinTree880_t0_b0_c597 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1200 klMinTree880_t0_b0_c597 = true := rfl

private theorem chk_klMinTree880_t0_b0_c598 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1929 klMinTree880_t0_b0_c598 = true := rfl

private theorem chk_klMinTree880_t0_b0_n599 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 471 klMinTree880_t0_b0_n599 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c596 chk_klMinTree880_t0_b0_c597 chk_klMinTree880_t0_b0_c598

private theorem chk_klMinTree880_t0_b0_c600 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 714 klMinTree880_t0_b0_c600 = true := rfl

private theorem chk_klMinTree880_t0_b0_c601 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1443 klMinTree880_t0_b0_c601 = true := rfl

private theorem chk_klMinTree880_t0_b0_c602 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2172 klMinTree880_t0_b0_c602 = true := rfl

private theorem chk_klMinTree880_t0_b0_n603 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 714 klMinTree880_t0_b0_n603 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c600 chk_klMinTree880_t0_b0_c601 chk_klMinTree880_t0_b0_c602

private theorem chk_klMinTree880_t0_b0_n604 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 228 klMinTree880_t0_b0_n604 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n595 chk_klMinTree880_t0_b0_n599 chk_klMinTree880_t0_b0_n603

private theorem chk_klMinTree880_t0_b0_n605 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 66 klMinTree880_t0_b0_n605 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n578 chk_klMinTree880_t0_b0_n591 chk_klMinTree880_t0_b0_n604

private theorem chk_klMinTree880_t0_p011 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 12 klMinTree880_t0_p011 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n522 chk_klMinTree880_t0_b0_n565 chk_klMinTree880_t0_b0_n605

private theorem chk_klMinTree880_t0_b0_c606 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 21 klMinTree880_t0_b0_c606 = true := rfl

private theorem chk_klMinTree880_t0_b0_c607 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 750 klMinTree880_t0_b0_c607 = true := rfl

private theorem chk_klMinTree880_t0_b0_c608 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1479 klMinTree880_t0_b0_c608 = true := rfl

private theorem chk_klMinTree880_t0_b0_n609 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 21 klMinTree880_t0_b0_n609 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c606 chk_klMinTree880_t0_b0_c607 chk_klMinTree880_t0_b0_c608

private theorem chk_klMinTree880_t0_b0_c610 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 264 klMinTree880_t0_b0_c610 = true := rfl

private theorem chk_klMinTree880_t0_b0_c611 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 993 klMinTree880_t0_b0_c611 = true := rfl

private theorem chk_klMinTree880_t0_b0_c612 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1722 klMinTree880_t0_b0_c612 = true := rfl

private theorem chk_klMinTree880_t0_b0_n613 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 264 klMinTree880_t0_b0_n613 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c610 chk_klMinTree880_t0_b0_c611 chk_klMinTree880_t0_b0_c612

private theorem chk_klMinTree880_t0_b0_c614 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 507 klMinTree880_t0_b0_c614 = true := rfl

private theorem chk_klMinTree880_t0_b0_c615 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1236 klMinTree880_t0_b0_c615 = true := rfl

private theorem chk_klMinTree880_t0_b0_c616 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1965 klMinTree880_t0_b0_c616 = true := rfl

private theorem chk_klMinTree880_t0_b0_n617 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 507 klMinTree880_t0_b0_n617 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c614 chk_klMinTree880_t0_b0_c615 chk_klMinTree880_t0_b0_c616

private theorem chk_klMinTree880_t0_b0_n618 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 21 klMinTree880_t0_b0_n618 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n609 chk_klMinTree880_t0_b0_n613 chk_klMinTree880_t0_b0_n617

private theorem chk_klMinTree880_t0_b0_c619 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 102 klMinTree880_t0_b0_c619 = true := rfl

private theorem chk_klMinTree880_t0_b0_c620 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 831 klMinTree880_t0_b0_c620 = true := rfl

private theorem chk_klMinTree880_t0_b0_c621 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1560 klMinTree880_t0_b0_c621 = true := rfl

private theorem chk_klMinTree880_t0_b0_n622 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 102 klMinTree880_t0_b0_n622 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c619 chk_klMinTree880_t0_b0_c620 chk_klMinTree880_t0_b0_c621

private theorem chk_klMinTree880_t0_b0_c623 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 345 klMinTree880_t0_b0_c623 = true := rfl

private theorem chk_klMinTree880_t0_b0_c624 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1074 klMinTree880_t0_b0_c624 = true := rfl

private theorem chk_klMinTree880_t0_b0_c625 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1803 klMinTree880_t0_b0_c625 = true := rfl

private theorem chk_klMinTree880_t0_b0_n626 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 345 klMinTree880_t0_b0_n626 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c623 chk_klMinTree880_t0_b0_c624 chk_klMinTree880_t0_b0_c625

private theorem chk_klMinTree880_t0_b0_c627 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 588 klMinTree880_t0_b0_c627 = true := rfl

private theorem chk_klMinTree880_t0_b0_c628 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1317 klMinTree880_t0_b0_c628 = true := rfl

private theorem chk_klMinTree880_t0_b0_c629 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2046 klMinTree880_t0_b0_c629 = true := rfl

private theorem chk_klMinTree880_t0_b0_n630 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 588 klMinTree880_t0_b0_n630 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c627 chk_klMinTree880_t0_b0_c628 chk_klMinTree880_t0_b0_c629

private theorem chk_klMinTree880_t0_b0_n631 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 102 klMinTree880_t0_b0_n631 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n622 chk_klMinTree880_t0_b0_n626 chk_klMinTree880_t0_b0_n630

private theorem chk_klMinTree880_t0_b0_c632 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 183 klMinTree880_t0_b0_c632 = true := rfl

private theorem chk_klMinTree880_t0_b0_c633 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 912 klMinTree880_t0_b0_c633 = true := rfl

private theorem chk_klMinTree880_t0_b0_c634 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1641 klMinTree880_t0_b0_c634 = true := rfl

private theorem chk_klMinTree880_t0_b0_n635 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 183 klMinTree880_t0_b0_n635 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c632 chk_klMinTree880_t0_b0_c633 chk_klMinTree880_t0_b0_c634

private theorem chk_klMinTree880_t0_b0_c636 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 426 klMinTree880_t0_b0_c636 = true := rfl

private theorem chk_klMinTree880_t0_b0_c637 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1155 klMinTree880_t0_b0_c637 = true := rfl

private theorem chk_klMinTree880_t0_b0_c638 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1884 klMinTree880_t0_b0_c638 = true := rfl

private theorem chk_klMinTree880_t0_b0_n639 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 426 klMinTree880_t0_b0_n639 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c636 chk_klMinTree880_t0_b0_c637 chk_klMinTree880_t0_b0_c638

private theorem chk_klMinTree880_t0_b0_c640 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 669 klMinTree880_t0_b0_c640 = true := rfl

private theorem chk_klMinTree880_t0_b0_c641 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1398 klMinTree880_t0_b0_c641 = true := rfl

private theorem chk_klMinTree880_t0_b0_c642 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2127 klMinTree880_t0_b0_c642 = true := rfl

private theorem chk_klMinTree880_t0_b0_n643 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 669 klMinTree880_t0_b0_n643 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c640 chk_klMinTree880_t0_b0_c641 chk_klMinTree880_t0_b0_c642

private theorem chk_klMinTree880_t0_b0_n644 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 183 klMinTree880_t0_b0_n644 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n635 chk_klMinTree880_t0_b0_n639 chk_klMinTree880_t0_b0_n643

private theorem chk_klMinTree880_t0_b0_n645 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 21 klMinTree880_t0_b0_n645 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n618 chk_klMinTree880_t0_b0_n631 chk_klMinTree880_t0_b0_n644

private theorem chk_klMinTree880_t0_b0_c646 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 48 klMinTree880_t0_b0_c646 = true := rfl

private theorem chk_klMinTree880_t0_b0_c647 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 777 klMinTree880_t0_b0_c647 = true := rfl

private theorem chk_klMinTree880_t0_b0_c648 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1506 klMinTree880_t0_b0_c648 = true := rfl

private theorem chk_klMinTree880_t0_b0_n649 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 48 klMinTree880_t0_b0_n649 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c646 chk_klMinTree880_t0_b0_c647 chk_klMinTree880_t0_b0_c648

private theorem chk_klMinTree880_t0_b0_c650 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 291 klMinTree880_t0_b0_c650 = true := rfl

private theorem chk_klMinTree880_t0_b0_c651 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1020 klMinTree880_t0_b0_c651 = true := rfl

private theorem chk_klMinTree880_t0_b0_c652 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1749 klMinTree880_t0_b0_c652 = true := rfl

private theorem chk_klMinTree880_t0_b0_n653 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 291 klMinTree880_t0_b0_n653 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c650 chk_klMinTree880_t0_b0_c651 chk_klMinTree880_t0_b0_c652

private theorem chk_klMinTree880_t0_b0_c654 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 534 klMinTree880_t0_b0_c654 = true := rfl

private theorem chk_klMinTree880_t0_b0_c655 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1263 klMinTree880_t0_b0_c655 = true := rfl

private theorem chk_klMinTree880_t0_b0_c656 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1992 klMinTree880_t0_b0_c656 = true := rfl

private theorem chk_klMinTree880_t0_b0_n657 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 534 klMinTree880_t0_b0_n657 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c654 chk_klMinTree880_t0_b0_c655 chk_klMinTree880_t0_b0_c656

private theorem chk_klMinTree880_t0_b0_n658 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 48 klMinTree880_t0_b0_n658 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n649 chk_klMinTree880_t0_b0_n653 chk_klMinTree880_t0_b0_n657

private theorem chk_klMinTree880_t0_b0_c659 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 129 klMinTree880_t0_b0_c659 = true := rfl

private theorem chk_klMinTree880_t0_b0_c660 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 858 klMinTree880_t0_b0_c660 = true := rfl

private theorem chk_klMinTree880_t0_b0_c661 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1587 klMinTree880_t0_b0_c661 = true := rfl

private theorem chk_klMinTree880_t0_b0_n662 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 129 klMinTree880_t0_b0_n662 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c659 chk_klMinTree880_t0_b0_c660 chk_klMinTree880_t0_b0_c661

private theorem chk_klMinTree880_t0_b0_c663 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 372 klMinTree880_t0_b0_c663 = true := rfl

private theorem chk_klMinTree880_t0_b0_c664 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1101 klMinTree880_t0_b0_c664 = true := rfl

private theorem chk_klMinTree880_t0_b0_c665 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1830 klMinTree880_t0_b0_c665 = true := rfl

private theorem chk_klMinTree880_t0_b0_n666 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 372 klMinTree880_t0_b0_n666 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c663 chk_klMinTree880_t0_b0_c664 chk_klMinTree880_t0_b0_c665

private theorem chk_klMinTree880_t0_b0_c667 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 615 klMinTree880_t0_b0_c667 = true := rfl

private theorem chk_klMinTree880_t0_b0_c668 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1344 klMinTree880_t0_b0_c668 = true := rfl

private theorem chk_klMinTree880_t0_b0_c669 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2073 klMinTree880_t0_b0_c669 = true := rfl

private theorem chk_klMinTree880_t0_b0_n670 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 615 klMinTree880_t0_b0_n670 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c667 chk_klMinTree880_t0_b0_c668 chk_klMinTree880_t0_b0_c669

private theorem chk_klMinTree880_t0_b0_n671 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 129 klMinTree880_t0_b0_n671 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n662 chk_klMinTree880_t0_b0_n666 chk_klMinTree880_t0_b0_n670

private theorem chk_klMinTree880_t0_b0_c672 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 210 klMinTree880_t0_b0_c672 = true := rfl

private theorem chk_klMinTree880_t0_b0_c673 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 939 klMinTree880_t0_b0_c673 = true := rfl

private theorem chk_klMinTree880_t0_b0_c674 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1668 klMinTree880_t0_b0_c674 = true := rfl

private theorem chk_klMinTree880_t0_b0_n675 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 210 klMinTree880_t0_b0_n675 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c672 chk_klMinTree880_t0_b0_c673 chk_klMinTree880_t0_b0_c674

private theorem chk_klMinTree880_t0_b0_c676 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 453 klMinTree880_t0_b0_c676 = true := rfl

private theorem chk_klMinTree880_t0_b0_c677 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1182 klMinTree880_t0_b0_c677 = true := rfl

private theorem chk_klMinTree880_t0_b0_c678 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1911 klMinTree880_t0_b0_c678 = true := rfl

private theorem chk_klMinTree880_t0_b0_n679 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 453 klMinTree880_t0_b0_n679 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c676 chk_klMinTree880_t0_b0_c677 chk_klMinTree880_t0_b0_c678

private theorem chk_klMinTree880_t0_b0_c680 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 696 klMinTree880_t0_b0_c680 = true := rfl

private theorem chk_klMinTree880_t0_b0_c681 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1425 klMinTree880_t0_b0_c681 = true := rfl

private theorem chk_klMinTree880_t0_b0_c682 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2154 klMinTree880_t0_b0_c682 = true := rfl

private theorem chk_klMinTree880_t0_b0_n683 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 696 klMinTree880_t0_b0_n683 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c680 chk_klMinTree880_t0_b0_c681 chk_klMinTree880_t0_b0_c682

private theorem chk_klMinTree880_t0_b0_n684 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 210 klMinTree880_t0_b0_n684 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n675 chk_klMinTree880_t0_b0_n679 chk_klMinTree880_t0_b0_n683

private theorem chk_klMinTree880_t0_b0_n685 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 48 klMinTree880_t0_b0_n685 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n658 chk_klMinTree880_t0_b0_n671 chk_klMinTree880_t0_b0_n684

private theorem chk_klMinTree880_t0_b0_c686 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 75 klMinTree880_t0_b0_c686 = true := rfl

private theorem chk_klMinTree880_t0_b0_c687 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 804 klMinTree880_t0_b0_c687 = true := rfl

private theorem chk_klMinTree880_t0_b0_c688 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1533 klMinTree880_t0_b0_c688 = true := rfl

private theorem chk_klMinTree880_t0_b0_n689 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 75 klMinTree880_t0_b0_n689 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c686 chk_klMinTree880_t0_b0_c687 chk_klMinTree880_t0_b0_c688

private theorem chk_klMinTree880_t0_b0_c690 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 318 klMinTree880_t0_b0_c690 = true := rfl

private theorem chk_klMinTree880_t0_b0_c691 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1047 klMinTree880_t0_b0_c691 = true := rfl

private theorem chk_klMinTree880_t0_b0_c692 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1776 klMinTree880_t0_b0_c692 = true := rfl

private theorem chk_klMinTree880_t0_b0_n693 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 318 klMinTree880_t0_b0_n693 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c690 chk_klMinTree880_t0_b0_c691 chk_klMinTree880_t0_b0_c692

private theorem chk_klMinTree880_t0_b0_c694 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 561 klMinTree880_t0_b0_c694 = true := rfl

private theorem chk_klMinTree880_t0_b0_c695 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1290 klMinTree880_t0_b0_c695 = true := rfl

private theorem chk_klMinTree880_t0_b0_c696 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2019 klMinTree880_t0_b0_c696 = true := rfl

private theorem chk_klMinTree880_t0_b0_n697 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 561 klMinTree880_t0_b0_n697 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c694 chk_klMinTree880_t0_b0_c695 chk_klMinTree880_t0_b0_c696

private theorem chk_klMinTree880_t0_b0_n698 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 75 klMinTree880_t0_b0_n698 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n689 chk_klMinTree880_t0_b0_n693 chk_klMinTree880_t0_b0_n697

private theorem chk_klMinTree880_t0_b0_c699 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 156 klMinTree880_t0_b0_c699 = true := rfl

private theorem chk_klMinTree880_t0_b0_c700 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 885 klMinTree880_t0_b0_c700 = true := rfl

private theorem chk_klMinTree880_t0_b0_c701 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1614 klMinTree880_t0_b0_c701 = true := rfl

private theorem chk_klMinTree880_t0_b0_n702 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 156 klMinTree880_t0_b0_n702 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c699 chk_klMinTree880_t0_b0_c700 chk_klMinTree880_t0_b0_c701

private theorem chk_klMinTree880_t0_b0_c703 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 399 klMinTree880_t0_b0_c703 = true := rfl

private theorem chk_klMinTree880_t0_b0_c704 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1128 klMinTree880_t0_b0_c704 = true := rfl

private theorem chk_klMinTree880_t0_b0_c705 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1857 klMinTree880_t0_b0_c705 = true := rfl

private theorem chk_klMinTree880_t0_b0_n706 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 399 klMinTree880_t0_b0_n706 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c703 chk_klMinTree880_t0_b0_c704 chk_klMinTree880_t0_b0_c705

private theorem chk_klMinTree880_t0_b0_c707 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 642 klMinTree880_t0_b0_c707 = true := rfl

private theorem chk_klMinTree880_t0_b0_c708 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1371 klMinTree880_t0_b0_c708 = true := rfl

private theorem chk_klMinTree880_t0_b0_c709 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2100 klMinTree880_t0_b0_c709 = true := rfl

private theorem chk_klMinTree880_t0_b0_n710 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 642 klMinTree880_t0_b0_n710 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c707 chk_klMinTree880_t0_b0_c708 chk_klMinTree880_t0_b0_c709

private theorem chk_klMinTree880_t0_b0_n711 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 156 klMinTree880_t0_b0_n711 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n702 chk_klMinTree880_t0_b0_n706 chk_klMinTree880_t0_b0_n710

private theorem chk_klMinTree880_t0_b0_c712 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 237 klMinTree880_t0_b0_c712 = true := rfl

private theorem chk_klMinTree880_t0_b0_c713 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 966 klMinTree880_t0_b0_c713 = true := rfl

private theorem chk_klMinTree880_t0_b0_c714 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1695 klMinTree880_t0_b0_c714 = true := rfl

private theorem chk_klMinTree880_t0_b0_n715 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 237 klMinTree880_t0_b0_n715 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c712 chk_klMinTree880_t0_b0_c713 chk_klMinTree880_t0_b0_c714

private theorem chk_klMinTree880_t0_b0_c716 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 480 klMinTree880_t0_b0_c716 = true := rfl

private theorem chk_klMinTree880_t0_b0_c717 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1209 klMinTree880_t0_b0_c717 = true := rfl

private theorem chk_klMinTree880_t0_b0_c718 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1938 klMinTree880_t0_b0_c718 = true := rfl

private theorem chk_klMinTree880_t0_b0_n719 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 480 klMinTree880_t0_b0_n719 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c716 chk_klMinTree880_t0_b0_c717 chk_klMinTree880_t0_b0_c718

private theorem chk_klMinTree880_t0_b0_c720 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 723 klMinTree880_t0_b0_c720 = true := rfl

private theorem chk_klMinTree880_t0_b0_c721 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1452 klMinTree880_t0_b0_c721 = true := rfl

private theorem chk_klMinTree880_t0_b0_c722 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2181 klMinTree880_t0_b0_c722 = true := rfl

private theorem chk_klMinTree880_t0_b0_n723 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 723 klMinTree880_t0_b0_n723 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c720 chk_klMinTree880_t0_b0_c721 chk_klMinTree880_t0_b0_c722

private theorem chk_klMinTree880_t0_b0_n724 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 237 klMinTree880_t0_b0_n724 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n715 chk_klMinTree880_t0_b0_n719 chk_klMinTree880_t0_b0_n723

private theorem chk_klMinTree880_t0_b0_n725 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 75 klMinTree880_t0_b0_n725 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n698 chk_klMinTree880_t0_b0_n711 chk_klMinTree880_t0_b0_n724

private theorem chk_klMinTree880_t0_p012 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 21 klMinTree880_t0_p012 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n645 chk_klMinTree880_t0_b0_n685 chk_klMinTree880_t0_b0_n725

/-- Verified `klMinCheckSub0` certificate shard `ZeroC` (`55,848` leaves). -/
theorem klMinTree880_checkZeroC :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 12 klMinTree880_t0_p011 = true ∧
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 21 klMinTree880_t0_p012 = true :=
  ⟨chk_klMinTree880_t0_p011, chk_klMinTree880_t0_p012⟩

end
