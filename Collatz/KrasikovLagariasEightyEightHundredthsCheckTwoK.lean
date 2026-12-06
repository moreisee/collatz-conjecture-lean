module

public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeZero
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeTwo

/-!
# Krasikov–Lagarias `γ = 22/25 = 0.880` Check Shard `TwoK`

Kernel-verified `klMinCheckSub2` leaf-inequality shard covering `2` depth-3 subtrees
(`p210`, `p211`; `60,716` leaves) of `klMinTree880_t2`.
-/

@[expose] public section

private theorem chk_klMinTree880_t2_b2_c429 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 5 klMinTree880_t2_b2_c429 = true := rfl

private theorem chk_klMinTree880_t2_b2_c430 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 734 klMinTree880_t2_b2_c430 = true := rfl

private theorem chk_klMinTree880_t2_b2_c431 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1463 klMinTree880_t2_b2_c431 = true := rfl

private theorem chk_klMinTree880_t2_b2_n432 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 5 klMinTree880_t2_b2_n432 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c429 chk_klMinTree880_t2_b2_c430 chk_klMinTree880_t2_b2_c431

private theorem chk_klMinTree880_t2_b2_c433 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 248 klMinTree880_t2_b2_c433 = true := rfl

private theorem chk_klMinTree880_t2_b2_c434 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 977 klMinTree880_t2_b2_c434 = true := rfl

private theorem chk_klMinTree880_t2_b2_c435 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1706 klMinTree880_t2_b2_c435 = true := rfl

private theorem chk_klMinTree880_t2_b2_n436 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 248 klMinTree880_t2_b2_n436 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c433 chk_klMinTree880_t2_b2_c434 chk_klMinTree880_t2_b2_c435

private theorem chk_klMinTree880_t2_b2_c437 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 491 klMinTree880_t2_b2_c437 = true := rfl

private theorem chk_klMinTree880_t2_b2_c438 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1220 klMinTree880_t2_b2_c438 = true := rfl

private theorem chk_klMinTree880_t2_b2_c439 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1949 klMinTree880_t2_b2_c439 = true := rfl

private theorem chk_klMinTree880_t2_b2_n440 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 491 klMinTree880_t2_b2_n440 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c437 chk_klMinTree880_t2_b2_c438 chk_klMinTree880_t2_b2_c439

private theorem chk_klMinTree880_t2_b2_n441 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 5 klMinTree880_t2_b2_n441 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n432 chk_klMinTree880_t2_b2_n436 chk_klMinTree880_t2_b2_n440

private theorem chk_klMinTree880_t2_b2_c442 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 86 klMinTree880_t2_b2_c442 = true := rfl

private theorem chk_klMinTree880_t2_b2_c443 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 815 klMinTree880_t2_b2_c443 = true := rfl

private theorem chk_klMinTree880_t2_b2_c444 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1544 klMinTree880_t2_b2_c444 = true := rfl

private theorem chk_klMinTree880_t2_b2_n445 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 86 klMinTree880_t2_b2_n445 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c442 chk_klMinTree880_t2_b2_c443 chk_klMinTree880_t2_b2_c444

private theorem chk_klMinTree880_t2_b2_c446 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 329 klMinTree880_t2_b2_c446 = true := rfl

private theorem chk_klMinTree880_t2_b2_c447 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1058 klMinTree880_t2_b2_c447 = true := rfl

private theorem chk_klMinTree880_t2_b2_c448 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1787 klMinTree880_t2_b2_c448 = true := rfl

private theorem chk_klMinTree880_t2_b2_c449 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3974 klMinTree880_t2_b2_c449 = true := rfl

private theorem chk_klMinTree880_t2_b2_c450 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 6161 klMinTree880_t2_b2_c450 = true := rfl

private theorem chk_klMinTree880_t2_b2_n451 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1787 klMinTree880_t2_b2_n451 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c448 chk_klMinTree880_t2_b2_c449 chk_klMinTree880_t2_b2_c450

private theorem chk_klMinTree880_t2_b2_n452 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 329 klMinTree880_t2_b2_n452 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c446 chk_klMinTree880_t2_b2_c447 chk_klMinTree880_t2_b2_n451

private theorem chk_klMinTree880_t2_b2_c453 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 572 klMinTree880_t2_b2_c453 = true := rfl

private theorem chk_klMinTree880_t2_b2_c454 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1301 klMinTree880_t2_b2_c454 = true := rfl

private theorem chk_klMinTree880_t2_b2_c455 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2030 klMinTree880_t2_b2_c455 = true := rfl

private theorem chk_klMinTree880_t2_b2_n456 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 572 klMinTree880_t2_b2_n456 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c453 chk_klMinTree880_t2_b2_c454 chk_klMinTree880_t2_b2_c455

private theorem chk_klMinTree880_t2_b2_n457 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 86 klMinTree880_t2_b2_n457 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n445 chk_klMinTree880_t2_b2_n452 chk_klMinTree880_t2_b2_n456

private theorem chk_klMinTree880_t2_b2_c458 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 167 klMinTree880_t2_b2_c458 = true := rfl

private theorem chk_klMinTree880_t2_b2_c459 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 896 klMinTree880_t2_b2_c459 = true := rfl

private theorem chk_klMinTree880_t2_b2_c460 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1625 klMinTree880_t2_b2_c460 = true := rfl

private theorem chk_klMinTree880_t2_b2_n461 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 167 klMinTree880_t2_b2_n461 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c458 chk_klMinTree880_t2_b2_c459 chk_klMinTree880_t2_b2_c460

private theorem chk_klMinTree880_t2_b2_c462 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 410 klMinTree880_t2_b2_c462 = true := rfl

private theorem chk_klMinTree880_t2_b2_c463 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1139 klMinTree880_t2_b2_c463 = true := rfl

private theorem chk_klMinTree880_t2_b2_c464 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1868 klMinTree880_t2_b2_c464 = true := rfl

private theorem chk_klMinTree880_t2_b2_n465 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 410 klMinTree880_t2_b2_n465 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c462 chk_klMinTree880_t2_b2_c463 chk_klMinTree880_t2_b2_c464

private theorem chk_klMinTree880_t2_b2_c466 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 653 klMinTree880_t2_b2_c466 = true := rfl

private theorem chk_klMinTree880_t2_b2_c467 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1382 klMinTree880_t2_b2_c467 = true := rfl

private theorem chk_klMinTree880_t2_b2_c468 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2111 klMinTree880_t2_b2_c468 = true := rfl

private theorem chk_klMinTree880_t2_b2_n469 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 653 klMinTree880_t2_b2_n469 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c466 chk_klMinTree880_t2_b2_c467 chk_klMinTree880_t2_b2_c468

private theorem chk_klMinTree880_t2_b2_n470 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 167 klMinTree880_t2_b2_n470 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n461 chk_klMinTree880_t2_b2_n465 chk_klMinTree880_t2_b2_n469

private theorem chk_klMinTree880_t2_b2_n471 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 5 klMinTree880_t2_b2_n471 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n441 chk_klMinTree880_t2_b2_n457 chk_klMinTree880_t2_b2_n470

private theorem chk_klMinTree880_t2_b2_c472 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 32 klMinTree880_t2_b2_c472 = true := rfl

private theorem chk_klMinTree880_t2_b2_c473 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 761 klMinTree880_t2_b2_c473 = true := rfl

private theorem chk_klMinTree880_t2_b2_c474 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1490 klMinTree880_t2_b2_c474 = true := rfl

private theorem chk_klMinTree880_t2_b2_n475 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 32 klMinTree880_t2_b2_n475 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c472 chk_klMinTree880_t2_b2_c473 chk_klMinTree880_t2_b2_c474

private theorem chk_klMinTree880_t2_b2_c476 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 275 klMinTree880_t2_b2_c476 = true := rfl

private theorem chk_klMinTree880_t2_b2_c477 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1004 klMinTree880_t2_b2_c477 = true := rfl

private theorem chk_klMinTree880_t2_b2_c478 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1733 klMinTree880_t2_b2_c478 = true := rfl

private theorem chk_klMinTree880_t2_b2_n479 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 275 klMinTree880_t2_b2_n479 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c476 chk_klMinTree880_t2_b2_c477 chk_klMinTree880_t2_b2_c478

private theorem chk_klMinTree880_t2_b2_c480 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 518 klMinTree880_t2_b2_c480 = true := rfl

private theorem chk_klMinTree880_t2_b2_c481 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1247 klMinTree880_t2_b2_c481 = true := rfl

private theorem chk_klMinTree880_t2_b2_c482 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1976 klMinTree880_t2_b2_c482 = true := rfl

private theorem chk_klMinTree880_t2_b2_n483 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 518 klMinTree880_t2_b2_n483 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c480 chk_klMinTree880_t2_b2_c481 chk_klMinTree880_t2_b2_c482

private theorem chk_klMinTree880_t2_b2_n484 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 32 klMinTree880_t2_b2_n484 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n475 chk_klMinTree880_t2_b2_n479 chk_klMinTree880_t2_b2_n483

private theorem chk_klMinTree880_t2_b2_c485 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 113 klMinTree880_t2_b2_c485 = true := rfl

private theorem chk_klMinTree880_t2_b2_c486 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 842 klMinTree880_t2_b2_c486 = true := rfl

private theorem chk_klMinTree880_t2_b2_c487 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1571 klMinTree880_t2_b2_c487 = true := rfl

private theorem chk_klMinTree880_t2_b2_n488 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 113 klMinTree880_t2_b2_n488 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c485 chk_klMinTree880_t2_b2_c486 chk_klMinTree880_t2_b2_c487

private theorem chk_klMinTree880_t2_b2_c489 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 356 klMinTree880_t2_b2_c489 = true := rfl

private theorem chk_klMinTree880_t2_b2_c490 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1085 klMinTree880_t2_b2_c490 = true := rfl

private theorem chk_klMinTree880_t2_b2_c491 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1814 klMinTree880_t2_b2_c491 = true := rfl

private theorem chk_klMinTree880_t2_b2_n492 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 356 klMinTree880_t2_b2_n492 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c489 chk_klMinTree880_t2_b2_c490 chk_klMinTree880_t2_b2_c491

private theorem chk_klMinTree880_t2_b2_c493 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 599 klMinTree880_t2_b2_c493 = true := rfl

private theorem chk_klMinTree880_t2_b2_c494 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2786 klMinTree880_t2_b2_c494 = true := rfl

private theorem chk_klMinTree880_t2_b2_c495 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4973 klMinTree880_t2_b2_c495 = true := rfl

private theorem chk_klMinTree880_t2_b2_n496 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 599 klMinTree880_t2_b2_n496 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c493 chk_klMinTree880_t2_b2_c494 chk_klMinTree880_t2_b2_c495

private theorem chk_klMinTree880_t2_b2_c497 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1328 klMinTree880_t2_b2_c497 = true := rfl

private theorem chk_klMinTree880_t2_b2_c498 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2057 klMinTree880_t2_b2_c498 = true := rfl

private theorem chk_klMinTree880_t2_b2_n499 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 599 klMinTree880_t2_b2_n499 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n496 chk_klMinTree880_t2_b2_c497 chk_klMinTree880_t2_b2_c498

private theorem chk_klMinTree880_t2_b2_n500 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 113 klMinTree880_t2_b2_n500 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n488 chk_klMinTree880_t2_b2_n492 chk_klMinTree880_t2_b2_n499

private theorem chk_klMinTree880_t2_b2_c501 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 194 klMinTree880_t2_b2_c501 = true := rfl

private theorem chk_klMinTree880_t2_b2_c502 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 923 klMinTree880_t2_b2_c502 = true := rfl

private theorem chk_klMinTree880_t2_b2_c503 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1652 klMinTree880_t2_b2_c503 = true := rfl

private theorem chk_klMinTree880_t2_b2_n504 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 194 klMinTree880_t2_b2_n504 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c501 chk_klMinTree880_t2_b2_c502 chk_klMinTree880_t2_b2_c503

private theorem chk_klMinTree880_t2_b2_c505 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 437 klMinTree880_t2_b2_c505 = true := rfl

private theorem chk_klMinTree880_t2_b2_c506 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1166 klMinTree880_t2_b2_c506 = true := rfl

private theorem chk_klMinTree880_t2_b2_c507 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1895 klMinTree880_t2_b2_c507 = true := rfl

private theorem chk_klMinTree880_t2_b2_n508 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 437 klMinTree880_t2_b2_n508 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c505 chk_klMinTree880_t2_b2_c506 chk_klMinTree880_t2_b2_c507

private theorem chk_klMinTree880_t2_b2_c509 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 680 klMinTree880_t2_b2_c509 = true := rfl

private theorem chk_klMinTree880_t2_b2_c510 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1409 klMinTree880_t2_b2_c510 = true := rfl

private theorem chk_klMinTree880_t2_b2_c511 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2138 klMinTree880_t2_b2_c511 = true := rfl

private theorem chk_klMinTree880_t2_b2_n512 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 680 klMinTree880_t2_b2_n512 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c509 chk_klMinTree880_t2_b2_c510 chk_klMinTree880_t2_b2_c511

private theorem chk_klMinTree880_t2_b2_n513 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 194 klMinTree880_t2_b2_n513 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n504 chk_klMinTree880_t2_b2_n508 chk_klMinTree880_t2_b2_n512

private theorem chk_klMinTree880_t2_b2_n514 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 32 klMinTree880_t2_b2_n514 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n484 chk_klMinTree880_t2_b2_n500 chk_klMinTree880_t2_b2_n513

private theorem chk_klMinTree880_t2_b2_c515 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 59 klMinTree880_t2_b2_c515 = true := rfl

private theorem chk_klMinTree880_t2_b2_c516 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 788 klMinTree880_t2_b2_c516 = true := rfl

private theorem chk_klMinTree880_t2_b2_c517 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1517 klMinTree880_t2_b2_c517 = true := rfl

private theorem chk_klMinTree880_t2_b2_n518 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 59 klMinTree880_t2_b2_n518 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c515 chk_klMinTree880_t2_b2_c516 chk_klMinTree880_t2_b2_c517

private theorem chk_klMinTree880_t2_b2_c519 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 302 klMinTree880_t2_b2_c519 = true := rfl

private theorem chk_klMinTree880_t2_b2_c520 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1031 klMinTree880_t2_b2_c520 = true := rfl

private theorem chk_klMinTree880_t2_b2_c521 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1760 klMinTree880_t2_b2_c521 = true := rfl

private theorem chk_klMinTree880_t2_b2_n522 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 302 klMinTree880_t2_b2_n522 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c519 chk_klMinTree880_t2_b2_c520 chk_klMinTree880_t2_b2_c521

private theorem chk_klMinTree880_t2_b2_c523 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 545 klMinTree880_t2_b2_c523 = true := rfl

private theorem chk_klMinTree880_t2_b2_c524 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1274 klMinTree880_t2_b2_c524 = true := rfl

private theorem chk_klMinTree880_t2_b2_c525 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2003 klMinTree880_t2_b2_c525 = true := rfl

private theorem chk_klMinTree880_t2_b2_n526 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 545 klMinTree880_t2_b2_n526 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c523 chk_klMinTree880_t2_b2_c524 chk_klMinTree880_t2_b2_c525

private theorem chk_klMinTree880_t2_b2_n527 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 59 klMinTree880_t2_b2_n527 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n518 chk_klMinTree880_t2_b2_n522 chk_klMinTree880_t2_b2_n526

private theorem chk_klMinTree880_t2_b2_c528 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 140 klMinTree880_t2_b2_c528 = true := rfl

private theorem chk_klMinTree880_t2_b2_c529 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 869 klMinTree880_t2_b2_c529 = true := rfl

private theorem chk_klMinTree880_t2_b2_c530 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1598 klMinTree880_t2_b2_c530 = true := rfl

private theorem chk_klMinTree880_t2_b2_n531 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 140 klMinTree880_t2_b2_n531 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c528 chk_klMinTree880_t2_b2_c529 chk_klMinTree880_t2_b2_c530

private theorem chk_klMinTree880_t2_b2_c532 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 383 klMinTree880_t2_b2_c532 = true := rfl

private theorem chk_klMinTree880_t2_b2_c533 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1112 klMinTree880_t2_b2_c533 = true := rfl

private theorem chk_klMinTree880_t2_b2_c534 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1841 klMinTree880_t2_b2_c534 = true := rfl

private theorem chk_klMinTree880_t2_b2_n535 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 383 klMinTree880_t2_b2_n535 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c532 chk_klMinTree880_t2_b2_c533 chk_klMinTree880_t2_b2_c534

private theorem chk_klMinTree880_t2_b2_c536 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 626 klMinTree880_t2_b2_c536 = true := rfl

private theorem chk_klMinTree880_t2_b2_c537 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1355 klMinTree880_t2_b2_c537 = true := rfl

private theorem chk_klMinTree880_t2_b2_c538 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2084 klMinTree880_t2_b2_c538 = true := rfl

private theorem chk_klMinTree880_t2_b2_n539 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 626 klMinTree880_t2_b2_n539 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c536 chk_klMinTree880_t2_b2_c537 chk_klMinTree880_t2_b2_c538

private theorem chk_klMinTree880_t2_b2_n540 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 140 klMinTree880_t2_b2_n540 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n531 chk_klMinTree880_t2_b2_n535 chk_klMinTree880_t2_b2_n539

private theorem chk_klMinTree880_t2_b2_c541 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 221 klMinTree880_t2_b2_c541 = true := rfl

private theorem chk_klMinTree880_t2_b2_c542 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 950 klMinTree880_t2_b2_c542 = true := rfl

private theorem chk_klMinTree880_t2_b2_c543 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1679 klMinTree880_t2_b2_c543 = true := rfl

private theorem chk_klMinTree880_t2_b2_n544 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 221 klMinTree880_t2_b2_n544 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c541 chk_klMinTree880_t2_b2_c542 chk_klMinTree880_t2_b2_c543

private theorem chk_klMinTree880_t2_b2_c545 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 464 klMinTree880_t2_b2_c545 = true := rfl

private theorem chk_klMinTree880_t2_b2_c546 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1193 klMinTree880_t2_b2_c546 = true := rfl

private theorem chk_klMinTree880_t2_b2_c547 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1922 klMinTree880_t2_b2_c547 = true := rfl

private theorem chk_klMinTree880_t2_b2_n548 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 464 klMinTree880_t2_b2_n548 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c545 chk_klMinTree880_t2_b2_c546 chk_klMinTree880_t2_b2_c547

private theorem chk_klMinTree880_t2_b2_c549 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 707 klMinTree880_t2_b2_c549 = true := rfl

private theorem chk_klMinTree880_t2_b2_c550 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1436 klMinTree880_t2_b2_c550 = true := rfl

private theorem chk_klMinTree880_t2_b2_c551 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2165 klMinTree880_t2_b2_c551 = true := rfl

private theorem chk_klMinTree880_t2_b2_n552 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 707 klMinTree880_t2_b2_n552 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c549 chk_klMinTree880_t2_b2_c550 chk_klMinTree880_t2_b2_c551

private theorem chk_klMinTree880_t2_b2_n553 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 221 klMinTree880_t2_b2_n553 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n544 chk_klMinTree880_t2_b2_n548 chk_klMinTree880_t2_b2_n552

private theorem chk_klMinTree880_t2_b2_n554 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 59 klMinTree880_t2_b2_n554 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n527 chk_klMinTree880_t2_b2_n540 chk_klMinTree880_t2_b2_n553

private theorem chk_klMinTree880_t2_p210 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 5 klMinTree880_t2_p210 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n471 chk_klMinTree880_t2_b2_n514 chk_klMinTree880_t2_b2_n554

private theorem chk_klMinTree880_t2_b2_c555 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 14 klMinTree880_t2_b2_c555 = true := rfl

private theorem chk_klMinTree880_t2_b2_c556 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 743 klMinTree880_t2_b2_c556 = true := rfl

private theorem chk_klMinTree880_t2_b2_c557 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1472 klMinTree880_t2_b2_c557 = true := rfl

private theorem chk_klMinTree880_t2_b2_n558 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 14 klMinTree880_t2_b2_n558 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c555 chk_klMinTree880_t2_b2_c556 chk_klMinTree880_t2_b2_c557

private theorem chk_klMinTree880_t2_b2_c559 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 257 klMinTree880_t2_b2_c559 = true := rfl

private theorem chk_klMinTree880_t2_b2_c560 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 986 klMinTree880_t2_b2_c560 = true := rfl

private theorem chk_klMinTree880_t2_b2_c561 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1715 klMinTree880_t2_b2_c561 = true := rfl

private theorem chk_klMinTree880_t2_b2_n562 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 257 klMinTree880_t2_b2_n562 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c559 chk_klMinTree880_t2_b2_c560 chk_klMinTree880_t2_b2_c561

private theorem chk_klMinTree880_t2_b2_c563 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 500 klMinTree880_t2_b2_c563 = true := rfl

private theorem chk_klMinTree880_t2_b2_c564 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1229 klMinTree880_t2_b2_c564 = true := rfl

private theorem chk_klMinTree880_t2_b2_c565 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1958 klMinTree880_t2_b2_c565 = true := rfl

private theorem chk_klMinTree880_t2_b2_n566 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 500 klMinTree880_t2_b2_n566 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c563 chk_klMinTree880_t2_b2_c564 chk_klMinTree880_t2_b2_c565

private theorem chk_klMinTree880_t2_b2_n567 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 14 klMinTree880_t2_b2_n567 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n558 chk_klMinTree880_t2_b2_n562 chk_klMinTree880_t2_b2_n566

private theorem chk_klMinTree880_t2_b2_c568 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 95 klMinTree880_t2_b2_c568 = true := rfl

private theorem chk_klMinTree880_t2_b2_c569 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 824 klMinTree880_t2_b2_c569 = true := rfl

private theorem chk_klMinTree880_t2_b2_c570 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1553 klMinTree880_t2_b2_c570 = true := rfl

private theorem chk_klMinTree880_t2_b2_n571 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 95 klMinTree880_t2_b2_n571 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c568 chk_klMinTree880_t2_b2_c569 chk_klMinTree880_t2_b2_c570

private theorem chk_klMinTree880_t2_b2_c572 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 338 klMinTree880_t2_b2_c572 = true := rfl

private theorem chk_klMinTree880_t2_b2_c573 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1067 klMinTree880_t2_b2_c573 = true := rfl

private theorem chk_klMinTree880_t2_b2_c574 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1796 klMinTree880_t2_b2_c574 = true := rfl

private theorem chk_klMinTree880_t2_b2_n575 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 338 klMinTree880_t2_b2_n575 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c572 chk_klMinTree880_t2_b2_c573 chk_klMinTree880_t2_b2_c574

private theorem chk_klMinTree880_t2_b2_c576 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 581 klMinTree880_t2_b2_c576 = true := rfl

private theorem chk_klMinTree880_t2_b2_c577 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1310 klMinTree880_t2_b2_c577 = true := rfl

private theorem chk_klMinTree880_t2_b2_c578 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2039 klMinTree880_t2_b2_c578 = true := rfl

private theorem chk_klMinTree880_t2_b2_n579 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 581 klMinTree880_t2_b2_n579 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c576 chk_klMinTree880_t2_b2_c577 chk_klMinTree880_t2_b2_c578

private theorem chk_klMinTree880_t2_b2_n580 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 95 klMinTree880_t2_b2_n580 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n571 chk_klMinTree880_t2_b2_n575 chk_klMinTree880_t2_b2_n579

private theorem chk_klMinTree880_t2_b2_c581 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 176 klMinTree880_t2_b2_c581 = true := rfl

private theorem chk_klMinTree880_t2_b2_c582 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 905 klMinTree880_t2_b2_c582 = true := rfl

private theorem chk_klMinTree880_t2_b2_c583 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1634 klMinTree880_t2_b2_c583 = true := rfl

private theorem chk_klMinTree880_t2_b2_n584 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 176 klMinTree880_t2_b2_n584 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c581 chk_klMinTree880_t2_b2_c582 chk_klMinTree880_t2_b2_c583

private theorem chk_klMinTree880_t2_b2_c585 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 419 klMinTree880_t2_b2_c585 = true := rfl

private theorem chk_klMinTree880_t2_b2_c586 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1148 klMinTree880_t2_b2_c586 = true := rfl

private theorem chk_klMinTree880_t2_b2_c587 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1877 klMinTree880_t2_b2_c587 = true := rfl

private theorem chk_klMinTree880_t2_b2_n588 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 419 klMinTree880_t2_b2_n588 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c585 chk_klMinTree880_t2_b2_c586 chk_klMinTree880_t2_b2_c587

private theorem chk_klMinTree880_t2_b2_c589 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 662 klMinTree880_t2_b2_c589 = true := rfl

private theorem chk_klMinTree880_t2_b2_c590 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1391 klMinTree880_t2_b2_c590 = true := rfl

private theorem chk_klMinTree880_t2_b2_c591 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2120 klMinTree880_t2_b2_c591 = true := rfl

private theorem chk_klMinTree880_t2_b2_n592 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 662 klMinTree880_t2_b2_n592 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c589 chk_klMinTree880_t2_b2_c590 chk_klMinTree880_t2_b2_c591

private theorem chk_klMinTree880_t2_b2_n593 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 176 klMinTree880_t2_b2_n593 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n584 chk_klMinTree880_t2_b2_n588 chk_klMinTree880_t2_b2_n592

private theorem chk_klMinTree880_t2_b2_n594 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 14 klMinTree880_t2_b2_n594 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n567 chk_klMinTree880_t2_b2_n580 chk_klMinTree880_t2_b2_n593

private theorem chk_klMinTree880_t2_b2_c595 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 41 klMinTree880_t2_b2_c595 = true := rfl

private theorem chk_klMinTree880_t2_b2_c596 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 770 klMinTree880_t2_b2_c596 = true := rfl

private theorem chk_klMinTree880_t2_b2_c597 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1499 klMinTree880_t2_b2_c597 = true := rfl

private theorem chk_klMinTree880_t2_b2_n598 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 41 klMinTree880_t2_b2_n598 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c595 chk_klMinTree880_t2_b2_c596 chk_klMinTree880_t2_b2_c597

private theorem chk_klMinTree880_t2_b2_c599 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 284 klMinTree880_t2_b2_c599 = true := rfl

private theorem chk_klMinTree880_t2_b2_c600 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1013 klMinTree880_t2_b2_c600 = true := rfl

private theorem chk_klMinTree880_t2_b2_c601 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1742 klMinTree880_t2_b2_c601 = true := rfl

private theorem chk_klMinTree880_t2_b2_n602 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 284 klMinTree880_t2_b2_n602 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c599 chk_klMinTree880_t2_b2_c600 chk_klMinTree880_t2_b2_c601

private theorem chk_klMinTree880_t2_b2_c603 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 527 klMinTree880_t2_b2_c603 = true := rfl

private theorem chk_klMinTree880_t2_b2_c604 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1256 klMinTree880_t2_b2_c604 = true := rfl

private theorem chk_klMinTree880_t2_b2_c605 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1985 klMinTree880_t2_b2_c605 = true := rfl

private theorem chk_klMinTree880_t2_b2_n606 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 527 klMinTree880_t2_b2_n606 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c603 chk_klMinTree880_t2_b2_c604 chk_klMinTree880_t2_b2_c605

private theorem chk_klMinTree880_t2_b2_n607 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 41 klMinTree880_t2_b2_n607 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n598 chk_klMinTree880_t2_b2_n602 chk_klMinTree880_t2_b2_n606

private theorem chk_klMinTree880_t2_b2_c608 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 122 klMinTree880_t2_b2_c608 = true := rfl

private theorem chk_klMinTree880_t2_b2_c609 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2309 klMinTree880_t2_b2_c609 = true := rfl

private theorem chk_klMinTree880_t2_b2_c610 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4496 klMinTree880_t2_b2_c610 = true := rfl

private theorem chk_klMinTree880_t2_b2_n611 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 122 klMinTree880_t2_b2_n611 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c608 chk_klMinTree880_t2_b2_c609 chk_klMinTree880_t2_b2_c610

private theorem chk_klMinTree880_t2_b2_c612 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 851 klMinTree880_t2_b2_c612 = true := rfl

private theorem chk_klMinTree880_t2_b2_c613 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1580 klMinTree880_t2_b2_c613 = true := rfl

private theorem chk_klMinTree880_t2_b2_n614 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 122 klMinTree880_t2_b2_n614 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n611 chk_klMinTree880_t2_b2_c612 chk_klMinTree880_t2_b2_c613

private theorem chk_klMinTree880_t2_b2_c615 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 365 klMinTree880_t2_b2_c615 = true := rfl

private theorem chk_klMinTree880_t2_b2_c616 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1094 klMinTree880_t2_b2_c616 = true := rfl

private theorem chk_klMinTree880_t2_b2_c617 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1823 klMinTree880_t2_b2_c617 = true := rfl

private theorem chk_klMinTree880_t2_b2_n618 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 365 klMinTree880_t2_b2_n618 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c615 chk_klMinTree880_t2_b2_c616 chk_klMinTree880_t2_b2_c617

private theorem chk_klMinTree880_t2_b2_c619 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 608 klMinTree880_t2_b2_c619 = true := rfl

private theorem chk_klMinTree880_t2_b2_c620 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1337 klMinTree880_t2_b2_c620 = true := rfl

private theorem chk_klMinTree880_t2_b2_c621 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2066 klMinTree880_t2_b2_c621 = true := rfl

private theorem chk_klMinTree880_t2_b2_c622 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4253 klMinTree880_t2_b2_c622 = true := rfl

private theorem chk_klMinTree880_t2_b2_c623 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 6440 klMinTree880_t2_b2_c623 = true := rfl

private theorem chk_klMinTree880_t2_b2_n624 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2066 klMinTree880_t2_b2_n624 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c621 chk_klMinTree880_t2_b2_c622 chk_klMinTree880_t2_b2_c623

private theorem chk_klMinTree880_t2_b2_n625 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 608 klMinTree880_t2_b2_n625 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c619 chk_klMinTree880_t2_b2_c620 chk_klMinTree880_t2_b2_n624

private theorem chk_klMinTree880_t2_b2_n626 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 122 klMinTree880_t2_b2_n626 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n614 chk_klMinTree880_t2_b2_n618 chk_klMinTree880_t2_b2_n625

private theorem chk_klMinTree880_t2_b2_c627 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 203 klMinTree880_t2_b2_c627 = true := rfl

private theorem chk_klMinTree880_t2_b2_c628 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 932 klMinTree880_t2_b2_c628 = true := rfl

private theorem chk_klMinTree880_t2_b2_c629 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1661 klMinTree880_t2_b2_c629 = true := rfl

private theorem chk_klMinTree880_t2_b2_n630 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 203 klMinTree880_t2_b2_n630 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c627 chk_klMinTree880_t2_b2_c628 chk_klMinTree880_t2_b2_c629

private theorem chk_klMinTree880_t2_b2_c631 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 446 klMinTree880_t2_b2_c631 = true := rfl

private theorem chk_klMinTree880_t2_b2_c632 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1175 klMinTree880_t2_b2_c632 = true := rfl

private theorem chk_klMinTree880_t2_b2_c633 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1904 klMinTree880_t2_b2_c633 = true := rfl

private theorem chk_klMinTree880_t2_b2_n634 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 446 klMinTree880_t2_b2_n634 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c631 chk_klMinTree880_t2_b2_c632 chk_klMinTree880_t2_b2_c633

private theorem chk_klMinTree880_t2_b2_c635 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 689 klMinTree880_t2_b2_c635 = true := rfl

private theorem chk_klMinTree880_t2_b2_c636 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1418 klMinTree880_t2_b2_c636 = true := rfl

private theorem chk_klMinTree880_t2_b2_c637 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2147 klMinTree880_t2_b2_c637 = true := rfl

private theorem chk_klMinTree880_t2_b2_n638 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 689 klMinTree880_t2_b2_n638 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c635 chk_klMinTree880_t2_b2_c636 chk_klMinTree880_t2_b2_c637

private theorem chk_klMinTree880_t2_b2_n639 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 203 klMinTree880_t2_b2_n639 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n630 chk_klMinTree880_t2_b2_n634 chk_klMinTree880_t2_b2_n638

private theorem chk_klMinTree880_t2_b2_n640 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 41 klMinTree880_t2_b2_n640 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n607 chk_klMinTree880_t2_b2_n626 chk_klMinTree880_t2_b2_n639

private theorem chk_klMinTree880_t2_b2_c641 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 68 klMinTree880_t2_b2_c641 = true := rfl

private theorem chk_klMinTree880_t2_b2_c642 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 797 klMinTree880_t2_b2_c642 = true := rfl

private theorem chk_klMinTree880_t2_b2_c643 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1526 klMinTree880_t2_b2_c643 = true := rfl

private theorem chk_klMinTree880_t2_b2_n644 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 68 klMinTree880_t2_b2_n644 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c641 chk_klMinTree880_t2_b2_c642 chk_klMinTree880_t2_b2_c643

private theorem chk_klMinTree880_t2_b2_c645 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 311 klMinTree880_t2_b2_c645 = true := rfl

private theorem chk_klMinTree880_t2_b2_c646 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1040 klMinTree880_t2_b2_c646 = true := rfl

private theorem chk_klMinTree880_t2_b2_c647 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1769 klMinTree880_t2_b2_c647 = true := rfl

private theorem chk_klMinTree880_t2_b2_n648 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 311 klMinTree880_t2_b2_n648 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c645 chk_klMinTree880_t2_b2_c646 chk_klMinTree880_t2_b2_c647

private theorem chk_klMinTree880_t2_b2_c649 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 554 klMinTree880_t2_b2_c649 = true := rfl

private theorem chk_klMinTree880_t2_b2_c650 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1283 klMinTree880_t2_b2_c650 = true := rfl

private theorem chk_klMinTree880_t2_b2_c651 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2012 klMinTree880_t2_b2_c651 = true := rfl

private theorem chk_klMinTree880_t2_b2_n652 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 554 klMinTree880_t2_b2_n652 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c649 chk_klMinTree880_t2_b2_c650 chk_klMinTree880_t2_b2_c651

private theorem chk_klMinTree880_t2_b2_n653 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 68 klMinTree880_t2_b2_n653 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n644 chk_klMinTree880_t2_b2_n648 chk_klMinTree880_t2_b2_n652

private theorem chk_klMinTree880_t2_b2_c654 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 149 klMinTree880_t2_b2_c654 = true := rfl

private theorem chk_klMinTree880_t2_b2_c655 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2336 klMinTree880_t2_b2_c655 = true := rfl

private theorem chk_klMinTree880_t2_b2_c656 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4523 klMinTree880_t2_b2_c656 = true := rfl

private theorem chk_klMinTree880_t2_b2_n657 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 149 klMinTree880_t2_b2_n657 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c654 chk_klMinTree880_t2_b2_c655 chk_klMinTree880_t2_b2_c656

private theorem chk_klMinTree880_t2_b2_c658 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 878 klMinTree880_t2_b2_c658 = true := rfl

private theorem chk_klMinTree880_t2_b2_c659 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1607 klMinTree880_t2_b2_c659 = true := rfl

private theorem chk_klMinTree880_t2_b2_n660 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 149 klMinTree880_t2_b2_n660 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n657 chk_klMinTree880_t2_b2_c658 chk_klMinTree880_t2_b2_c659

private theorem chk_klMinTree880_t2_b2_c661 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 392 klMinTree880_t2_b2_c661 = true := rfl

private theorem chk_klMinTree880_t2_b2_c662 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1121 klMinTree880_t2_b2_c662 = true := rfl

private theorem chk_klMinTree880_t2_b2_c663 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1850 klMinTree880_t2_b2_c663 = true := rfl

private theorem chk_klMinTree880_t2_b2_n664 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 392 klMinTree880_t2_b2_n664 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c661 chk_klMinTree880_t2_b2_c662 chk_klMinTree880_t2_b2_c663

private theorem chk_klMinTree880_t2_b2_c665 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 635 klMinTree880_t2_b2_c665 = true := rfl

private theorem chk_klMinTree880_t2_b2_c666 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1364 klMinTree880_t2_b2_c666 = true := rfl

private theorem chk_klMinTree880_t2_b2_c667 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2093 klMinTree880_t2_b2_c667 = true := rfl

private theorem chk_klMinTree880_t2_b2_n668 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 635 klMinTree880_t2_b2_n668 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c665 chk_klMinTree880_t2_b2_c666 chk_klMinTree880_t2_b2_c667

private theorem chk_klMinTree880_t2_b2_n669 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 149 klMinTree880_t2_b2_n669 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n660 chk_klMinTree880_t2_b2_n664 chk_klMinTree880_t2_b2_n668

private theorem chk_klMinTree880_t2_b2_c670 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 230 klMinTree880_t2_b2_c670 = true := rfl

private theorem chk_klMinTree880_t2_b2_c671 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 959 klMinTree880_t2_b2_c671 = true := rfl

private theorem chk_klMinTree880_t2_b2_c672 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1688 klMinTree880_t2_b2_c672 = true := rfl

private theorem chk_klMinTree880_t2_b2_c673 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3875 klMinTree880_t2_b2_c673 = true := rfl

private theorem chk_klMinTree880_t2_b2_c674 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 6062 klMinTree880_t2_b2_c674 = true := rfl

private theorem chk_klMinTree880_t2_b2_n675 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1688 klMinTree880_t2_b2_n675 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c672 chk_klMinTree880_t2_b2_c673 chk_klMinTree880_t2_b2_c674

private theorem chk_klMinTree880_t2_b2_n676 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 230 klMinTree880_t2_b2_n676 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c670 chk_klMinTree880_t2_b2_c671 chk_klMinTree880_t2_b2_n675

private theorem chk_klMinTree880_t2_b2_c677 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 473 klMinTree880_t2_b2_c677 = true := rfl

private theorem chk_klMinTree880_t2_b2_c678 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1202 klMinTree880_t2_b2_c678 = true := rfl

private theorem chk_klMinTree880_t2_b2_c679 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1931 klMinTree880_t2_b2_c679 = true := rfl

private theorem chk_klMinTree880_t2_b2_n680 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 473 klMinTree880_t2_b2_n680 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c677 chk_klMinTree880_t2_b2_c678 chk_klMinTree880_t2_b2_c679

private theorem chk_klMinTree880_t2_b2_c681 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 716 klMinTree880_t2_b2_c681 = true := rfl

private theorem chk_klMinTree880_t2_b2_c682 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1445 klMinTree880_t2_b2_c682 = true := rfl

private theorem chk_klMinTree880_t2_b2_c683 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2174 klMinTree880_t2_b2_c683 = true := rfl

private theorem chk_klMinTree880_t2_b2_n684 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 716 klMinTree880_t2_b2_n684 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c681 chk_klMinTree880_t2_b2_c682 chk_klMinTree880_t2_b2_c683

private theorem chk_klMinTree880_t2_b2_n685 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 230 klMinTree880_t2_b2_n685 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n676 chk_klMinTree880_t2_b2_n680 chk_klMinTree880_t2_b2_n684

private theorem chk_klMinTree880_t2_b2_n686 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 68 klMinTree880_t2_b2_n686 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n653 chk_klMinTree880_t2_b2_n669 chk_klMinTree880_t2_b2_n685

private theorem chk_klMinTree880_t2_p211 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 14 klMinTree880_t2_p211 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n594 chk_klMinTree880_t2_b2_n640 chk_klMinTree880_t2_b2_n686

/-- Verified `klMinCheckSub2` certificate shard `TwoK` (`60,716` leaves). -/
theorem klMinTree880_checkTwoK :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 5 klMinTree880_t2_p210 = true ∧
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 14 klMinTree880_t2_p211 = true :=
  ⟨chk_klMinTree880_t2_p210, chk_klMinTree880_t2_p211⟩

end
