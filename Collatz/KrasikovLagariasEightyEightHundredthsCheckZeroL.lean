module

public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeZero
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeTwo

/-!
# Krasikov–Lagarias `γ = 22/25 = 0.880` Check Shard `ZeroL`

Kernel-verified `klMinCheckSub0` leaf-inequality shard covering `2` depth-3 subtrees
(`p211`, `p212`; `58,674` leaves) of `klMinTree880_t0`.
-/

@[expose] public section

private theorem chk_klMinTree880_t0_b2_c543 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 14 klMinTree880_t0_b2_c543 = true := rfl

private theorem chk_klMinTree880_t0_b2_c544 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 743 klMinTree880_t0_b2_c544 = true := rfl

private theorem chk_klMinTree880_t0_b2_c545 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1472 klMinTree880_t0_b2_c545 = true := rfl

private theorem chk_klMinTree880_t0_b2_n546 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 14 klMinTree880_t0_b2_n546 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c543 chk_klMinTree880_t0_b2_c544 chk_klMinTree880_t0_b2_c545

private theorem chk_klMinTree880_t0_b2_c547 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 257 klMinTree880_t0_b2_c547 = true := rfl

private theorem chk_klMinTree880_t0_b2_c548 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 986 klMinTree880_t0_b2_c548 = true := rfl

private theorem chk_klMinTree880_t0_b2_c549 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1715 klMinTree880_t0_b2_c549 = true := rfl

private theorem chk_klMinTree880_t0_b2_n550 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 257 klMinTree880_t0_b2_n550 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c547 chk_klMinTree880_t0_b2_c548 chk_klMinTree880_t0_b2_c549

private theorem chk_klMinTree880_t0_b2_c551 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 500 klMinTree880_t0_b2_c551 = true := rfl

private theorem chk_klMinTree880_t0_b2_c552 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1229 klMinTree880_t0_b2_c552 = true := rfl

private theorem chk_klMinTree880_t0_b2_c553 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1958 klMinTree880_t0_b2_c553 = true := rfl

private theorem chk_klMinTree880_t0_b2_n554 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 500 klMinTree880_t0_b2_n554 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c551 chk_klMinTree880_t0_b2_c552 chk_klMinTree880_t0_b2_c553

private theorem chk_klMinTree880_t0_b2_n555 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 14 klMinTree880_t0_b2_n555 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n546 chk_klMinTree880_t0_b2_n550 chk_klMinTree880_t0_b2_n554

private theorem chk_klMinTree880_t0_b2_c556 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 95 klMinTree880_t0_b2_c556 = true := rfl

private theorem chk_klMinTree880_t0_b2_c557 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 824 klMinTree880_t0_b2_c557 = true := rfl

private theorem chk_klMinTree880_t0_b2_c558 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1553 klMinTree880_t0_b2_c558 = true := rfl

private theorem chk_klMinTree880_t0_b2_n559 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 95 klMinTree880_t0_b2_n559 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c556 chk_klMinTree880_t0_b2_c557 chk_klMinTree880_t0_b2_c558

private theorem chk_klMinTree880_t0_b2_c560 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 338 klMinTree880_t0_b2_c560 = true := rfl

private theorem chk_klMinTree880_t0_b2_c561 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1067 klMinTree880_t0_b2_c561 = true := rfl

private theorem chk_klMinTree880_t0_b2_c562 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1796 klMinTree880_t0_b2_c562 = true := rfl

private theorem chk_klMinTree880_t0_b2_n563 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 338 klMinTree880_t0_b2_n563 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c560 chk_klMinTree880_t0_b2_c561 chk_klMinTree880_t0_b2_c562

private theorem chk_klMinTree880_t0_b2_c564 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 581 klMinTree880_t0_b2_c564 = true := rfl

private theorem chk_klMinTree880_t0_b2_c565 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1310 klMinTree880_t0_b2_c565 = true := rfl

private theorem chk_klMinTree880_t0_b2_c566 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2039 klMinTree880_t0_b2_c566 = true := rfl

private theorem chk_klMinTree880_t0_b2_n567 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 581 klMinTree880_t0_b2_n567 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c564 chk_klMinTree880_t0_b2_c565 chk_klMinTree880_t0_b2_c566

private theorem chk_klMinTree880_t0_b2_n568 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 95 klMinTree880_t0_b2_n568 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n559 chk_klMinTree880_t0_b2_n563 chk_klMinTree880_t0_b2_n567

private theorem chk_klMinTree880_t0_b2_c569 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 176 klMinTree880_t0_b2_c569 = true := rfl

private theorem chk_klMinTree880_t0_b2_c570 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 905 klMinTree880_t0_b2_c570 = true := rfl

private theorem chk_klMinTree880_t0_b2_c571 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1634 klMinTree880_t0_b2_c571 = true := rfl

private theorem chk_klMinTree880_t0_b2_n572 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 176 klMinTree880_t0_b2_n572 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c569 chk_klMinTree880_t0_b2_c570 chk_klMinTree880_t0_b2_c571

private theorem chk_klMinTree880_t0_b2_c573 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 419 klMinTree880_t0_b2_c573 = true := rfl

private theorem chk_klMinTree880_t0_b2_c574 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1148 klMinTree880_t0_b2_c574 = true := rfl

private theorem chk_klMinTree880_t0_b2_c575 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1877 klMinTree880_t0_b2_c575 = true := rfl

private theorem chk_klMinTree880_t0_b2_n576 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 419 klMinTree880_t0_b2_n576 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c573 chk_klMinTree880_t0_b2_c574 chk_klMinTree880_t0_b2_c575

private theorem chk_klMinTree880_t0_b2_c577 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 662 klMinTree880_t0_b2_c577 = true := rfl

private theorem chk_klMinTree880_t0_b2_c578 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1391 klMinTree880_t0_b2_c578 = true := rfl

private theorem chk_klMinTree880_t0_b2_c579 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2120 klMinTree880_t0_b2_c579 = true := rfl

private theorem chk_klMinTree880_t0_b2_n580 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 662 klMinTree880_t0_b2_n580 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c577 chk_klMinTree880_t0_b2_c578 chk_klMinTree880_t0_b2_c579

private theorem chk_klMinTree880_t0_b2_n581 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 176 klMinTree880_t0_b2_n581 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n572 chk_klMinTree880_t0_b2_n576 chk_klMinTree880_t0_b2_n580

private theorem chk_klMinTree880_t0_b2_n582 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 14 klMinTree880_t0_b2_n582 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n555 chk_klMinTree880_t0_b2_n568 chk_klMinTree880_t0_b2_n581

private theorem chk_klMinTree880_t0_b2_c583 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 41 klMinTree880_t0_b2_c583 = true := rfl

private theorem chk_klMinTree880_t0_b2_c584 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 770 klMinTree880_t0_b2_c584 = true := rfl

private theorem chk_klMinTree880_t0_b2_c585 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1499 klMinTree880_t0_b2_c585 = true := rfl

private theorem chk_klMinTree880_t0_b2_n586 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 41 klMinTree880_t0_b2_n586 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c583 chk_klMinTree880_t0_b2_c584 chk_klMinTree880_t0_b2_c585

private theorem chk_klMinTree880_t0_b2_c587 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 284 klMinTree880_t0_b2_c587 = true := rfl

private theorem chk_klMinTree880_t0_b2_c588 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 1013 klMinTree880_t0_b2_c588 = true := rfl

private theorem chk_klMinTree880_t0_b2_c589 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 3200 klMinTree880_t0_b2_c589 = true := rfl

private theorem chk_klMinTree880_t0_b2_c590 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 5387 klMinTree880_t0_b2_c590 = true := rfl

private theorem chk_klMinTree880_t0_b2_n591 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1013 klMinTree880_t0_b2_n591 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c588 chk_klMinTree880_t0_b2_c589 chk_klMinTree880_t0_b2_c590

private theorem chk_klMinTree880_t0_b2_c592 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1742 klMinTree880_t0_b2_c592 = true := rfl

private theorem chk_klMinTree880_t0_b2_n593 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 284 klMinTree880_t0_b2_n593 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c587 chk_klMinTree880_t0_b2_n591 chk_klMinTree880_t0_b2_c592

private theorem chk_klMinTree880_t0_b2_c594 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 527 klMinTree880_t0_b2_c594 = true := rfl

private theorem chk_klMinTree880_t0_b2_c595 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1256 klMinTree880_t0_b2_c595 = true := rfl

private theorem chk_klMinTree880_t0_b2_c596 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1985 klMinTree880_t0_b2_c596 = true := rfl

private theorem chk_klMinTree880_t0_b2_n597 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 527 klMinTree880_t0_b2_n597 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c594 chk_klMinTree880_t0_b2_c595 chk_klMinTree880_t0_b2_c596

private theorem chk_klMinTree880_t0_b2_n598 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 41 klMinTree880_t0_b2_n598 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n586 chk_klMinTree880_t0_b2_n593 chk_klMinTree880_t0_b2_n597

private theorem chk_klMinTree880_t0_b2_c599 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 122 klMinTree880_t0_b2_c599 = true := rfl

private theorem chk_klMinTree880_t0_b2_c600 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 851 klMinTree880_t0_b2_c600 = true := rfl

private theorem chk_klMinTree880_t0_b2_c601 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1580 klMinTree880_t0_b2_c601 = true := rfl

private theorem chk_klMinTree880_t0_b2_n602 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 122 klMinTree880_t0_b2_n602 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c599 chk_klMinTree880_t0_b2_c600 chk_klMinTree880_t0_b2_c601

private theorem chk_klMinTree880_t0_b2_c603 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 365 klMinTree880_t0_b2_c603 = true := rfl

private theorem chk_klMinTree880_t0_b2_c604 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1094 klMinTree880_t0_b2_c604 = true := rfl

private theorem chk_klMinTree880_t0_b2_c605 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1823 klMinTree880_t0_b2_c605 = true := rfl

private theorem chk_klMinTree880_t0_b2_n606 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 365 klMinTree880_t0_b2_n606 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c603 chk_klMinTree880_t0_b2_c604 chk_klMinTree880_t0_b2_c605

private theorem chk_klMinTree880_t0_b2_c607 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 608 klMinTree880_t0_b2_c607 = true := rfl

private theorem chk_klMinTree880_t0_b2_c608 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1337 klMinTree880_t0_b2_c608 = true := rfl

private theorem chk_klMinTree880_t0_b2_c609 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2066 klMinTree880_t0_b2_c609 = true := rfl

private theorem chk_klMinTree880_t0_b2_n610 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 608 klMinTree880_t0_b2_n610 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c607 chk_klMinTree880_t0_b2_c608 chk_klMinTree880_t0_b2_c609

private theorem chk_klMinTree880_t0_b2_n611 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 122 klMinTree880_t0_b2_n611 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n602 chk_klMinTree880_t0_b2_n606 chk_klMinTree880_t0_b2_n610

private theorem chk_klMinTree880_t0_b2_c612 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 203 klMinTree880_t0_b2_c612 = true := rfl

private theorem chk_klMinTree880_t0_b2_c613 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 932 klMinTree880_t0_b2_c613 = true := rfl

private theorem chk_klMinTree880_t0_b2_c614 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1661 klMinTree880_t0_b2_c614 = true := rfl

private theorem chk_klMinTree880_t0_b2_n615 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 203 klMinTree880_t0_b2_n615 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c612 chk_klMinTree880_t0_b2_c613 chk_klMinTree880_t0_b2_c614

private theorem chk_klMinTree880_t0_b2_c616 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 446 klMinTree880_t0_b2_c616 = true := rfl

private theorem chk_klMinTree880_t0_b2_c617 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1175 klMinTree880_t0_b2_c617 = true := rfl

private theorem chk_klMinTree880_t0_b2_c618 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1904 klMinTree880_t0_b2_c618 = true := rfl

private theorem chk_klMinTree880_t0_b2_n619 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 446 klMinTree880_t0_b2_n619 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c616 chk_klMinTree880_t0_b2_c617 chk_klMinTree880_t0_b2_c618

private theorem chk_klMinTree880_t0_b2_c620 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 689 klMinTree880_t0_b2_c620 = true := rfl

private theorem chk_klMinTree880_t0_b2_c621 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1418 klMinTree880_t0_b2_c621 = true := rfl

private theorem chk_klMinTree880_t0_b2_c622 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2147 klMinTree880_t0_b2_c622 = true := rfl

private theorem chk_klMinTree880_t0_b2_n623 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 689 klMinTree880_t0_b2_n623 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c620 chk_klMinTree880_t0_b2_c621 chk_klMinTree880_t0_b2_c622

private theorem chk_klMinTree880_t0_b2_n624 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 203 klMinTree880_t0_b2_n624 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n615 chk_klMinTree880_t0_b2_n619 chk_klMinTree880_t0_b2_n623

private theorem chk_klMinTree880_t0_b2_n625 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 41 klMinTree880_t0_b2_n625 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n598 chk_klMinTree880_t0_b2_n611 chk_klMinTree880_t0_b2_n624

private theorem chk_klMinTree880_t0_b2_c626 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 68 klMinTree880_t0_b2_c626 = true := rfl

private theorem chk_klMinTree880_t0_b2_c627 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 797 klMinTree880_t0_b2_c627 = true := rfl

private theorem chk_klMinTree880_t0_b2_c628 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1526 klMinTree880_t0_b2_c628 = true := rfl

private theorem chk_klMinTree880_t0_b2_n629 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 68 klMinTree880_t0_b2_n629 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c626 chk_klMinTree880_t0_b2_c627 chk_klMinTree880_t0_b2_c628

private theorem chk_klMinTree880_t0_b2_c630 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 311 klMinTree880_t0_b2_c630 = true := rfl

private theorem chk_klMinTree880_t0_b2_c631 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1040 klMinTree880_t0_b2_c631 = true := rfl

private theorem chk_klMinTree880_t0_b2_c632 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1769 klMinTree880_t0_b2_c632 = true := rfl

private theorem chk_klMinTree880_t0_b2_n633 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 311 klMinTree880_t0_b2_n633 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c630 chk_klMinTree880_t0_b2_c631 chk_klMinTree880_t0_b2_c632

private theorem chk_klMinTree880_t0_b2_c634 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 554 klMinTree880_t0_b2_c634 = true := rfl

private theorem chk_klMinTree880_t0_b2_c635 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1283 klMinTree880_t0_b2_c635 = true := rfl

private theorem chk_klMinTree880_t0_b2_c636 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2012 klMinTree880_t0_b2_c636 = true := rfl

private theorem chk_klMinTree880_t0_b2_n637 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 554 klMinTree880_t0_b2_n637 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c634 chk_klMinTree880_t0_b2_c635 chk_klMinTree880_t0_b2_c636

private theorem chk_klMinTree880_t0_b2_n638 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 68 klMinTree880_t0_b2_n638 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n629 chk_klMinTree880_t0_b2_n633 chk_klMinTree880_t0_b2_n637

private theorem chk_klMinTree880_t0_b2_c639 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 149 klMinTree880_t0_b2_c639 = true := rfl

private theorem chk_klMinTree880_t0_b2_c640 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 878 klMinTree880_t0_b2_c640 = true := rfl

private theorem chk_klMinTree880_t0_b2_c641 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1607 klMinTree880_t0_b2_c641 = true := rfl

private theorem chk_klMinTree880_t0_b2_n642 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 149 klMinTree880_t0_b2_n642 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c639 chk_klMinTree880_t0_b2_c640 chk_klMinTree880_t0_b2_c641

private theorem chk_klMinTree880_t0_b2_c643 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 392 klMinTree880_t0_b2_c643 = true := rfl

private theorem chk_klMinTree880_t0_b2_c644 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1121 klMinTree880_t0_b2_c644 = true := rfl

private theorem chk_klMinTree880_t0_b2_c645 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1850 klMinTree880_t0_b2_c645 = true := rfl

private theorem chk_klMinTree880_t0_b2_n646 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 392 klMinTree880_t0_b2_n646 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c643 chk_klMinTree880_t0_b2_c644 chk_klMinTree880_t0_b2_c645

private theorem chk_klMinTree880_t0_b2_c647 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 635 klMinTree880_t0_b2_c647 = true := rfl

private theorem chk_klMinTree880_t0_b2_c648 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1364 klMinTree880_t0_b2_c648 = true := rfl

private theorem chk_klMinTree880_t0_b2_c649 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2093 klMinTree880_t0_b2_c649 = true := rfl

private theorem chk_klMinTree880_t0_b2_n650 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 635 klMinTree880_t0_b2_n650 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c647 chk_klMinTree880_t0_b2_c648 chk_klMinTree880_t0_b2_c649

private theorem chk_klMinTree880_t0_b2_n651 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 149 klMinTree880_t0_b2_n651 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n642 chk_klMinTree880_t0_b2_n646 chk_klMinTree880_t0_b2_n650

private theorem chk_klMinTree880_t0_b2_c652 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 230 klMinTree880_t0_b2_c652 = true := rfl

private theorem chk_klMinTree880_t0_b2_c653 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 959 klMinTree880_t0_b2_c653 = true := rfl

private theorem chk_klMinTree880_t0_b2_c654 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1688 klMinTree880_t0_b2_c654 = true := rfl

private theorem chk_klMinTree880_t0_b2_n655 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 230 klMinTree880_t0_b2_n655 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c652 chk_klMinTree880_t0_b2_c653 chk_klMinTree880_t0_b2_c654

private theorem chk_klMinTree880_t0_b2_c656 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 473 klMinTree880_t0_b2_c656 = true := rfl

private theorem chk_klMinTree880_t0_b2_c657 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1202 klMinTree880_t0_b2_c657 = true := rfl

private theorem chk_klMinTree880_t0_b2_c658 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1931 klMinTree880_t0_b2_c658 = true := rfl

private theorem chk_klMinTree880_t0_b2_n659 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 473 klMinTree880_t0_b2_n659 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c656 chk_klMinTree880_t0_b2_c657 chk_klMinTree880_t0_b2_c658

private theorem chk_klMinTree880_t0_b2_c660 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 716 klMinTree880_t0_b2_c660 = true := rfl

private theorem chk_klMinTree880_t0_b2_c661 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1445 klMinTree880_t0_b2_c661 = true := rfl

private theorem chk_klMinTree880_t0_b2_c662 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2174 klMinTree880_t0_b2_c662 = true := rfl

private theorem chk_klMinTree880_t0_b2_n663 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 716 klMinTree880_t0_b2_n663 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c660 chk_klMinTree880_t0_b2_c661 chk_klMinTree880_t0_b2_c662

private theorem chk_klMinTree880_t0_b2_n664 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 230 klMinTree880_t0_b2_n664 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n655 chk_klMinTree880_t0_b2_n659 chk_klMinTree880_t0_b2_n663

private theorem chk_klMinTree880_t0_b2_n665 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 68 klMinTree880_t0_b2_n665 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n638 chk_klMinTree880_t0_b2_n651 chk_klMinTree880_t0_b2_n664

private theorem chk_klMinTree880_t0_p211 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 14 klMinTree880_t0_p211 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n582 chk_klMinTree880_t0_b2_n625 chk_klMinTree880_t0_b2_n665

private theorem chk_klMinTree880_t0_b2_c666 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 23 klMinTree880_t0_b2_c666 = true := rfl

private theorem chk_klMinTree880_t0_b2_c667 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 752 klMinTree880_t0_b2_c667 = true := rfl

private theorem chk_klMinTree880_t0_b2_c668 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1481 klMinTree880_t0_b2_c668 = true := rfl

private theorem chk_klMinTree880_t0_b2_n669 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 23 klMinTree880_t0_b2_n669 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c666 chk_klMinTree880_t0_b2_c667 chk_klMinTree880_t0_b2_c668

private theorem chk_klMinTree880_t0_b2_c670 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 266 klMinTree880_t0_b2_c670 = true := rfl

private theorem chk_klMinTree880_t0_b2_c671 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 995 klMinTree880_t0_b2_c671 = true := rfl

private theorem chk_klMinTree880_t0_b2_c672 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1724 klMinTree880_t0_b2_c672 = true := rfl

private theorem chk_klMinTree880_t0_b2_n673 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 266 klMinTree880_t0_b2_n673 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c670 chk_klMinTree880_t0_b2_c671 chk_klMinTree880_t0_b2_c672

private theorem chk_klMinTree880_t0_b2_c674 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 509 klMinTree880_t0_b2_c674 = true := rfl

private theorem chk_klMinTree880_t0_b2_c675 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1238 klMinTree880_t0_b2_c675 = true := rfl

private theorem chk_klMinTree880_t0_b2_c676 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1967 klMinTree880_t0_b2_c676 = true := rfl

private theorem chk_klMinTree880_t0_b2_n677 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 509 klMinTree880_t0_b2_n677 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c674 chk_klMinTree880_t0_b2_c675 chk_klMinTree880_t0_b2_c676

private theorem chk_klMinTree880_t0_b2_n678 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 23 klMinTree880_t0_b2_n678 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n669 chk_klMinTree880_t0_b2_n673 chk_klMinTree880_t0_b2_n677

private theorem chk_klMinTree880_t0_b2_c679 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 104 klMinTree880_t0_b2_c679 = true := rfl

private theorem chk_klMinTree880_t0_b2_c680 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 833 klMinTree880_t0_b2_c680 = true := rfl

private theorem chk_klMinTree880_t0_b2_c681 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1562 klMinTree880_t0_b2_c681 = true := rfl

private theorem chk_klMinTree880_t0_b2_n682 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 104 klMinTree880_t0_b2_n682 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c679 chk_klMinTree880_t0_b2_c680 chk_klMinTree880_t0_b2_c681

private theorem chk_klMinTree880_t0_b2_c683 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 347 klMinTree880_t0_b2_c683 = true := rfl

private theorem chk_klMinTree880_t0_b2_c684 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1076 klMinTree880_t0_b2_c684 = true := rfl

private theorem chk_klMinTree880_t0_b2_c685 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1805 klMinTree880_t0_b2_c685 = true := rfl

private theorem chk_klMinTree880_t0_b2_n686 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 347 klMinTree880_t0_b2_n686 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c683 chk_klMinTree880_t0_b2_c684 chk_klMinTree880_t0_b2_c685

private theorem chk_klMinTree880_t0_b2_c687 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 590 klMinTree880_t0_b2_c687 = true := rfl

private theorem chk_klMinTree880_t0_b2_c688 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1319 klMinTree880_t0_b2_c688 = true := rfl

private theorem chk_klMinTree880_t0_b2_c689 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2048 klMinTree880_t0_b2_c689 = true := rfl

private theorem chk_klMinTree880_t0_b2_n690 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 590 klMinTree880_t0_b2_n690 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c687 chk_klMinTree880_t0_b2_c688 chk_klMinTree880_t0_b2_c689

private theorem chk_klMinTree880_t0_b2_n691 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 104 klMinTree880_t0_b2_n691 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n682 chk_klMinTree880_t0_b2_n686 chk_klMinTree880_t0_b2_n690

private theorem chk_klMinTree880_t0_b2_c692 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 185 klMinTree880_t0_b2_c692 = true := rfl

private theorem chk_klMinTree880_t0_b2_c693 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 914 klMinTree880_t0_b2_c693 = true := rfl

private theorem chk_klMinTree880_t0_b2_c694 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1643 klMinTree880_t0_b2_c694 = true := rfl

private theorem chk_klMinTree880_t0_b2_n695 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 185 klMinTree880_t0_b2_n695 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c692 chk_klMinTree880_t0_b2_c693 chk_klMinTree880_t0_b2_c694

private theorem chk_klMinTree880_t0_b2_c696 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 428 klMinTree880_t0_b2_c696 = true := rfl

private theorem chk_klMinTree880_t0_b2_c697 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1157 klMinTree880_t0_b2_c697 = true := rfl

private theorem chk_klMinTree880_t0_b2_c698 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1886 klMinTree880_t0_b2_c698 = true := rfl

private theorem chk_klMinTree880_t0_b2_n699 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 428 klMinTree880_t0_b2_n699 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c696 chk_klMinTree880_t0_b2_c697 chk_klMinTree880_t0_b2_c698

private theorem chk_klMinTree880_t0_b2_c700 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 671 klMinTree880_t0_b2_c700 = true := rfl

private theorem chk_klMinTree880_t0_b2_c701 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1400 klMinTree880_t0_b2_c701 = true := rfl

private theorem chk_klMinTree880_t0_b2_c702 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2129 klMinTree880_t0_b2_c702 = true := rfl

private theorem chk_klMinTree880_t0_b2_n703 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 671 klMinTree880_t0_b2_n703 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c700 chk_klMinTree880_t0_b2_c701 chk_klMinTree880_t0_b2_c702

private theorem chk_klMinTree880_t0_b2_n704 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 185 klMinTree880_t0_b2_n704 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n695 chk_klMinTree880_t0_b2_n699 chk_klMinTree880_t0_b2_n703

private theorem chk_klMinTree880_t0_b2_n705 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 23 klMinTree880_t0_b2_n705 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n678 chk_klMinTree880_t0_b2_n691 chk_klMinTree880_t0_b2_n704

private theorem chk_klMinTree880_t0_b2_c706 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 50 klMinTree880_t0_b2_c706 = true := rfl

private theorem chk_klMinTree880_t0_b2_c707 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 779 klMinTree880_t0_b2_c707 = true := rfl

private theorem chk_klMinTree880_t0_b2_c708 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1508 klMinTree880_t0_b2_c708 = true := rfl

private theorem chk_klMinTree880_t0_b2_n709 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 50 klMinTree880_t0_b2_n709 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c706 chk_klMinTree880_t0_b2_c707 chk_klMinTree880_t0_b2_c708

private theorem chk_klMinTree880_t0_b2_c710 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 293 klMinTree880_t0_b2_c710 = true := rfl

private theorem chk_klMinTree880_t0_b2_c711 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1022 klMinTree880_t0_b2_c711 = true := rfl

private theorem chk_klMinTree880_t0_b2_c712 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1751 klMinTree880_t0_b2_c712 = true := rfl

private theorem chk_klMinTree880_t0_b2_n713 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 293 klMinTree880_t0_b2_n713 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c710 chk_klMinTree880_t0_b2_c711 chk_klMinTree880_t0_b2_c712

private theorem chk_klMinTree880_t0_b2_c714 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 536 klMinTree880_t0_b2_c714 = true := rfl

private theorem chk_klMinTree880_t0_b2_c715 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1265 klMinTree880_t0_b2_c715 = true := rfl

private theorem chk_klMinTree880_t0_b2_c716 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1994 klMinTree880_t0_b2_c716 = true := rfl

private theorem chk_klMinTree880_t0_b2_n717 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 536 klMinTree880_t0_b2_n717 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c714 chk_klMinTree880_t0_b2_c715 chk_klMinTree880_t0_b2_c716

private theorem chk_klMinTree880_t0_b2_n718 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 50 klMinTree880_t0_b2_n718 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n709 chk_klMinTree880_t0_b2_n713 chk_klMinTree880_t0_b2_n717

private theorem chk_klMinTree880_t0_b2_c719 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 131 klMinTree880_t0_b2_c719 = true := rfl

private theorem chk_klMinTree880_t0_b2_c720 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 860 klMinTree880_t0_b2_c720 = true := rfl

private theorem chk_klMinTree880_t0_b2_c721 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1589 klMinTree880_t0_b2_c721 = true := rfl

private theorem chk_klMinTree880_t0_b2_n722 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 131 klMinTree880_t0_b2_n722 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c719 chk_klMinTree880_t0_b2_c720 chk_klMinTree880_t0_b2_c721

private theorem chk_klMinTree880_t0_b2_c723 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 374 klMinTree880_t0_b2_c723 = true := rfl

private theorem chk_klMinTree880_t0_b2_c724 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1103 klMinTree880_t0_b2_c724 = true := rfl

private theorem chk_klMinTree880_t0_b2_c725 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1832 klMinTree880_t0_b2_c725 = true := rfl

private theorem chk_klMinTree880_t0_b2_n726 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 374 klMinTree880_t0_b2_n726 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c723 chk_klMinTree880_t0_b2_c724 chk_klMinTree880_t0_b2_c725

private theorem chk_klMinTree880_t0_b2_c727 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 617 klMinTree880_t0_b2_c727 = true := rfl

private theorem chk_klMinTree880_t0_b2_c728 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1346 klMinTree880_t0_b2_c728 = true := rfl

private theorem chk_klMinTree880_t0_b2_c729 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2075 klMinTree880_t0_b2_c729 = true := rfl

private theorem chk_klMinTree880_t0_b2_n730 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 617 klMinTree880_t0_b2_n730 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c727 chk_klMinTree880_t0_b2_c728 chk_klMinTree880_t0_b2_c729

private theorem chk_klMinTree880_t0_b2_n731 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 131 klMinTree880_t0_b2_n731 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n722 chk_klMinTree880_t0_b2_n726 chk_klMinTree880_t0_b2_n730

private theorem chk_klMinTree880_t0_b2_c732 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 212 klMinTree880_t0_b2_c732 = true := rfl

private theorem chk_klMinTree880_t0_b2_c733 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 941 klMinTree880_t0_b2_c733 = true := rfl

private theorem chk_klMinTree880_t0_b2_c734 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1670 klMinTree880_t0_b2_c734 = true := rfl

private theorem chk_klMinTree880_t0_b2_n735 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 212 klMinTree880_t0_b2_n735 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c732 chk_klMinTree880_t0_b2_c733 chk_klMinTree880_t0_b2_c734

private theorem chk_klMinTree880_t0_b2_c736 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 455 klMinTree880_t0_b2_c736 = true := rfl

private theorem chk_klMinTree880_t0_b2_c737 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 1184 klMinTree880_t0_b2_c737 = true := rfl

private theorem chk_klMinTree880_t0_b2_c738 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 3371 klMinTree880_t0_b2_c738 = true := rfl

private theorem chk_klMinTree880_t0_b2_c739 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 5558 klMinTree880_t0_b2_c739 = true := rfl

private theorem chk_klMinTree880_t0_b2_n740 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1184 klMinTree880_t0_b2_n740 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c737 chk_klMinTree880_t0_b2_c738 chk_klMinTree880_t0_b2_c739

private theorem chk_klMinTree880_t0_b2_c741 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1913 klMinTree880_t0_b2_c741 = true := rfl

private theorem chk_klMinTree880_t0_b2_n742 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 455 klMinTree880_t0_b2_n742 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c736 chk_klMinTree880_t0_b2_n740 chk_klMinTree880_t0_b2_c741

private theorem chk_klMinTree880_t0_b2_c743 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 698 klMinTree880_t0_b2_c743 = true := rfl

private theorem chk_klMinTree880_t0_b2_c744 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1427 klMinTree880_t0_b2_c744 = true := rfl

private theorem chk_klMinTree880_t0_b2_c745 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2156 klMinTree880_t0_b2_c745 = true := rfl

private theorem chk_klMinTree880_t0_b2_n746 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 698 klMinTree880_t0_b2_n746 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c743 chk_klMinTree880_t0_b2_c744 chk_klMinTree880_t0_b2_c745

private theorem chk_klMinTree880_t0_b2_n747 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 212 klMinTree880_t0_b2_n747 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n735 chk_klMinTree880_t0_b2_n742 chk_klMinTree880_t0_b2_n746

private theorem chk_klMinTree880_t0_b2_n748 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 50 klMinTree880_t0_b2_n748 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n718 chk_klMinTree880_t0_b2_n731 chk_klMinTree880_t0_b2_n747

private theorem chk_klMinTree880_t0_b2_c749 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 77 klMinTree880_t0_b2_c749 = true := rfl

private theorem chk_klMinTree880_t0_b2_c750 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 806 klMinTree880_t0_b2_c750 = true := rfl

private theorem chk_klMinTree880_t0_b2_c751 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1535 klMinTree880_t0_b2_c751 = true := rfl

private theorem chk_klMinTree880_t0_b2_n752 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 77 klMinTree880_t0_b2_n752 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c749 chk_klMinTree880_t0_b2_c750 chk_klMinTree880_t0_b2_c751

private theorem chk_klMinTree880_t0_b2_c753 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 320 klMinTree880_t0_b2_c753 = true := rfl

private theorem chk_klMinTree880_t0_b2_c754 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1049 klMinTree880_t0_b2_c754 = true := rfl

private theorem chk_klMinTree880_t0_b2_c755 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1778 klMinTree880_t0_b2_c755 = true := rfl

private theorem chk_klMinTree880_t0_b2_n756 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 320 klMinTree880_t0_b2_n756 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c753 chk_klMinTree880_t0_b2_c754 chk_klMinTree880_t0_b2_c755

private theorem chk_klMinTree880_t0_b2_c757 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 563 klMinTree880_t0_b2_c757 = true := rfl

private theorem chk_klMinTree880_t0_b2_c758 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1292 klMinTree880_t0_b2_c758 = true := rfl

private theorem chk_klMinTree880_t0_b2_c759 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2021 klMinTree880_t0_b2_c759 = true := rfl

private theorem chk_klMinTree880_t0_b2_n760 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 563 klMinTree880_t0_b2_n760 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c757 chk_klMinTree880_t0_b2_c758 chk_klMinTree880_t0_b2_c759

private theorem chk_klMinTree880_t0_b2_n761 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 77 klMinTree880_t0_b2_n761 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n752 chk_klMinTree880_t0_b2_n756 chk_klMinTree880_t0_b2_n760

private theorem chk_klMinTree880_t0_b2_c762 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 158 klMinTree880_t0_b2_c762 = true := rfl

private theorem chk_klMinTree880_t0_b2_c763 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 887 klMinTree880_t0_b2_c763 = true := rfl

private theorem chk_klMinTree880_t0_b2_c764 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1616 klMinTree880_t0_b2_c764 = true := rfl

private theorem chk_klMinTree880_t0_b2_n765 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 158 klMinTree880_t0_b2_n765 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c762 chk_klMinTree880_t0_b2_c763 chk_klMinTree880_t0_b2_c764

private theorem chk_klMinTree880_t0_b2_c766 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 401 klMinTree880_t0_b2_c766 = true := rfl

private theorem chk_klMinTree880_t0_b2_c767 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1130 klMinTree880_t0_b2_c767 = true := rfl

private theorem chk_klMinTree880_t0_b2_c768 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1859 klMinTree880_t0_b2_c768 = true := rfl

private theorem chk_klMinTree880_t0_b2_n769 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 401 klMinTree880_t0_b2_n769 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c766 chk_klMinTree880_t0_b2_c767 chk_klMinTree880_t0_b2_c768

private theorem chk_klMinTree880_t0_b2_c770 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 644 klMinTree880_t0_b2_c770 = true := rfl

private theorem chk_klMinTree880_t0_b2_c771 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1373 klMinTree880_t0_b2_c771 = true := rfl

private theorem chk_klMinTree880_t0_b2_c772 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2102 klMinTree880_t0_b2_c772 = true := rfl

private theorem chk_klMinTree880_t0_b2_n773 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 644 klMinTree880_t0_b2_n773 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c770 chk_klMinTree880_t0_b2_c771 chk_klMinTree880_t0_b2_c772

private theorem chk_klMinTree880_t0_b2_n774 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 158 klMinTree880_t0_b2_n774 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n765 chk_klMinTree880_t0_b2_n769 chk_klMinTree880_t0_b2_n773

private theorem chk_klMinTree880_t0_b2_c775 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 239 klMinTree880_t0_b2_c775 = true := rfl

private theorem chk_klMinTree880_t0_b2_c776 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 968 klMinTree880_t0_b2_c776 = true := rfl

private theorem chk_klMinTree880_t0_b2_c777 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1697 klMinTree880_t0_b2_c777 = true := rfl

private theorem chk_klMinTree880_t0_b2_n778 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 239 klMinTree880_t0_b2_n778 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c775 chk_klMinTree880_t0_b2_c776 chk_klMinTree880_t0_b2_c777

private theorem chk_klMinTree880_t0_b2_c779 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 482 klMinTree880_t0_b2_c779 = true := rfl

private theorem chk_klMinTree880_t0_b2_c780 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1211 klMinTree880_t0_b2_c780 = true := rfl

private theorem chk_klMinTree880_t0_b2_c781 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1940 klMinTree880_t0_b2_c781 = true := rfl

private theorem chk_klMinTree880_t0_b2_n782 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 482 klMinTree880_t0_b2_n782 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c779 chk_klMinTree880_t0_b2_c780 chk_klMinTree880_t0_b2_c781

private theorem chk_klMinTree880_t0_b2_c783 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 725 klMinTree880_t0_b2_c783 = true := rfl

private theorem chk_klMinTree880_t0_b2_c784 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1454 klMinTree880_t0_b2_c784 = true := rfl

private theorem chk_klMinTree880_t0_b2_c785 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2183 klMinTree880_t0_b2_c785 = true := rfl

private theorem chk_klMinTree880_t0_b2_n786 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 725 klMinTree880_t0_b2_n786 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c783 chk_klMinTree880_t0_b2_c784 chk_klMinTree880_t0_b2_c785

private theorem chk_klMinTree880_t0_b2_n787 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 239 klMinTree880_t0_b2_n787 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n778 chk_klMinTree880_t0_b2_n782 chk_klMinTree880_t0_b2_n786

private theorem chk_klMinTree880_t0_b2_n788 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 77 klMinTree880_t0_b2_n788 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n761 chk_klMinTree880_t0_b2_n774 chk_klMinTree880_t0_b2_n787

private theorem chk_klMinTree880_t0_p212 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 23 klMinTree880_t0_p212 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n705 chk_klMinTree880_t0_b2_n748 chk_klMinTree880_t0_b2_n788

/-- Verified `klMinCheckSub0` certificate shard `ZeroL` (`58,674` leaves). -/
theorem klMinTree880_checkZeroL :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 14 klMinTree880_t0_p211 = true ∧
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 23 klMinTree880_t0_p212 = true :=
  ⟨chk_klMinTree880_t0_p211, chk_klMinTree880_t0_p212⟩

end
