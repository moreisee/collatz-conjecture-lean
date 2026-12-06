module

public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightySevenFiveTreeZero
public import Collatz.KrasikovLagariasEightySevenFiveTreeTwo

/-!
# Krasikov–Lagarias `γ = 7/8` (`0.875`) Check Shard `TwoG`

Kernel-verified `klMinCheckSub2` leaf-inequality shard covering `3` depth-3 subtrees
(`p210`, `p211`, `p212`; `50,985` leaves) of `klMinTree875_t2`.
-/

@[expose] public section

private theorem chk_klMinTree875_t2_c1494 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 5 klMinTree875_t2_c1494 = true := rfl

private theorem chk_klMinTree875_t2_c1495 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 248 klMinTree875_t2_c1495 = true := rfl

private theorem chk_klMinTree875_t2_c1496 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 491 klMinTree875_t2_c1496 = true := rfl

private theorem chk_klMinTree875_t2_n1497 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 5 klMinTree875_t2_n1497 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1494 chk_klMinTree875_t2_c1495 chk_klMinTree875_t2_c1496

private theorem chk_klMinTree875_t2_c1498 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 86 klMinTree875_t2_c1498 = true := rfl

private theorem chk_klMinTree875_t2_c1499 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 329 klMinTree875_t2_c1499 = true := rfl

private theorem chk_klMinTree875_t2_c1500 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 572 klMinTree875_t2_c1500 = true := rfl

private theorem chk_klMinTree875_t2_n1501 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 86 klMinTree875_t2_n1501 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1498 chk_klMinTree875_t2_c1499 chk_klMinTree875_t2_c1500

private theorem chk_klMinTree875_t2_c1502 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 167 klMinTree875_t2_c1502 = true := rfl

private theorem chk_klMinTree875_t2_c1503 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 410 klMinTree875_t2_c1503 = true := rfl

private theorem chk_klMinTree875_t2_c1504 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 653 klMinTree875_t2_c1504 = true := rfl

private theorem chk_klMinTree875_t2_n1505 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 167 klMinTree875_t2_n1505 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1502 chk_klMinTree875_t2_c1503 chk_klMinTree875_t2_c1504

private theorem chk_klMinTree875_t2_n1506 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 5 klMinTree875_t2_n1506 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1497 chk_klMinTree875_t2_n1501 chk_klMinTree875_t2_n1505

private theorem chk_klMinTree875_t2_c1507 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 32 klMinTree875_t2_c1507 = true := rfl

private theorem chk_klMinTree875_t2_c1508 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 275 klMinTree875_t2_c1508 = true := rfl

private theorem chk_klMinTree875_t2_c1509 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1004 klMinTree875_t2_c1509 = true := rfl

private theorem chk_klMinTree875_t2_c1510 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1733 klMinTree875_t2_c1510 = true := rfl

private theorem chk_klMinTree875_t2_n1511 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 275 klMinTree875_t2_n1511 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1508 chk_klMinTree875_t2_c1509 chk_klMinTree875_t2_c1510

private theorem chk_klMinTree875_t2_c1512 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 518 klMinTree875_t2_c1512 = true := rfl

private theorem chk_klMinTree875_t2_n1513 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 32 klMinTree875_t2_n1513 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1507 chk_klMinTree875_t2_n1511 chk_klMinTree875_t2_c1512

private theorem chk_klMinTree875_t2_c1514 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 113 klMinTree875_t2_c1514 = true := rfl

private theorem chk_klMinTree875_t2_c1515 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 356 klMinTree875_t2_c1515 = true := rfl

private theorem chk_klMinTree875_t2_c1516 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 599 klMinTree875_t2_c1516 = true := rfl

private theorem chk_klMinTree875_t2_n1517 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 113 klMinTree875_t2_n1517 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1514 chk_klMinTree875_t2_c1515 chk_klMinTree875_t2_c1516

private theorem chk_klMinTree875_t2_c1518 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 194 klMinTree875_t2_c1518 = true := rfl

private theorem chk_klMinTree875_t2_c1519 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 923 klMinTree875_t2_c1519 = true := rfl

private theorem chk_klMinTree875_t2_c1520 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1652 klMinTree875_t2_c1520 = true := rfl

private theorem chk_klMinTree875_t2_n1521 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 194 klMinTree875_t2_n1521 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1518 chk_klMinTree875_t2_c1519 chk_klMinTree875_t2_c1520

private theorem chk_klMinTree875_t2_c1522 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 437 klMinTree875_t2_c1522 = true := rfl

private theorem chk_klMinTree875_t2_c1523 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1166 klMinTree875_t2_c1523 = true := rfl

private theorem chk_klMinTree875_t2_c1524 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1895 klMinTree875_t2_c1524 = true := rfl

private theorem chk_klMinTree875_t2_n1525 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 437 klMinTree875_t2_n1525 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1522 chk_klMinTree875_t2_c1523 chk_klMinTree875_t2_c1524

private theorem chk_klMinTree875_t2_c1526 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 680 klMinTree875_t2_c1526 = true := rfl

private theorem chk_klMinTree875_t2_c1527 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1409 klMinTree875_t2_c1527 = true := rfl

private theorem chk_klMinTree875_t2_c1528 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2138 klMinTree875_t2_c1528 = true := rfl

private theorem chk_klMinTree875_t2_n1529 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 680 klMinTree875_t2_n1529 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1526 chk_klMinTree875_t2_c1527 chk_klMinTree875_t2_c1528

private theorem chk_klMinTree875_t2_n1530 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 194 klMinTree875_t2_n1530 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1521 chk_klMinTree875_t2_n1525 chk_klMinTree875_t2_n1529

private theorem chk_klMinTree875_t2_n1531 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 32 klMinTree875_t2_n1531 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1513 chk_klMinTree875_t2_n1517 chk_klMinTree875_t2_n1530

private theorem chk_klMinTree875_t2_c1532 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 59 klMinTree875_t2_c1532 = true := rfl

private theorem chk_klMinTree875_t2_c1533 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 788 klMinTree875_t2_c1533 = true := rfl

private theorem chk_klMinTree875_t2_c1534 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1517 klMinTree875_t2_c1534 = true := rfl

private theorem chk_klMinTree875_t2_n1535 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 59 klMinTree875_t2_n1535 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1532 chk_klMinTree875_t2_c1533 chk_klMinTree875_t2_c1534

private theorem chk_klMinTree875_t2_c1536 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 302 klMinTree875_t2_c1536 = true := rfl

private theorem chk_klMinTree875_t2_c1537 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 545 klMinTree875_t2_c1537 = true := rfl

private theorem chk_klMinTree875_t2_n1538 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 59 klMinTree875_t2_n1538 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1535 chk_klMinTree875_t2_c1536 chk_klMinTree875_t2_c1537

private theorem chk_klMinTree875_t2_c1539 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 140 klMinTree875_t2_c1539 = true := rfl

private theorem chk_klMinTree875_t2_c1540 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 383 klMinTree875_t2_c1540 = true := rfl

private theorem chk_klMinTree875_t2_c1541 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 626 klMinTree875_t2_c1541 = true := rfl

private theorem chk_klMinTree875_t2_n1542 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 140 klMinTree875_t2_n1542 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1539 chk_klMinTree875_t2_c1540 chk_klMinTree875_t2_c1541

private theorem chk_klMinTree875_t2_c1543 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 221 klMinTree875_t2_c1543 = true := rfl

private theorem chk_klMinTree875_t2_c1544 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 464 klMinTree875_t2_c1544 = true := rfl

private theorem chk_klMinTree875_t2_c1545 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1193 klMinTree875_t2_c1545 = true := rfl

private theorem chk_klMinTree875_t2_c1546 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1922 klMinTree875_t2_c1546 = true := rfl

private theorem chk_klMinTree875_t2_n1547 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 464 klMinTree875_t2_n1547 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1544 chk_klMinTree875_t2_c1545 chk_klMinTree875_t2_c1546

private theorem chk_klMinTree875_t2_c1548 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 707 klMinTree875_t2_c1548 = true := rfl

private theorem chk_klMinTree875_t2_n1549 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 221 klMinTree875_t2_n1549 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1543 chk_klMinTree875_t2_n1547 chk_klMinTree875_t2_c1548

private theorem chk_klMinTree875_t2_n1550 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 59 klMinTree875_t2_n1550 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1538 chk_klMinTree875_t2_n1542 chk_klMinTree875_t2_n1549

private theorem chk_klMinTree875_t2_p210 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 5 klMinTree875_t2_p210 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1506 chk_klMinTree875_t2_n1531 chk_klMinTree875_t2_n1550

private theorem chk_klMinTree875_t2_c1551 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 14 klMinTree875_t2_c1551 = true := rfl

private theorem chk_klMinTree875_t2_c1552 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 257 klMinTree875_t2_c1552 = true := rfl

private theorem chk_klMinTree875_t2_c1553 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 500 klMinTree875_t2_c1553 = true := rfl

private theorem chk_klMinTree875_t2_n1554 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 14 klMinTree875_t2_n1554 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1551 chk_klMinTree875_t2_c1552 chk_klMinTree875_t2_c1553

private theorem chk_klMinTree875_t2_c1555 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 95 klMinTree875_t2_c1555 = true := rfl

private theorem chk_klMinTree875_t2_c1556 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 824 klMinTree875_t2_c1556 = true := rfl

private theorem chk_klMinTree875_t2_c1557 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1553 klMinTree875_t2_c1557 = true := rfl

private theorem chk_klMinTree875_t2_n1558 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 95 klMinTree875_t2_n1558 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1555 chk_klMinTree875_t2_c1556 chk_klMinTree875_t2_c1557

private theorem chk_klMinTree875_t2_c1559 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 338 klMinTree875_t2_c1559 = true := rfl

private theorem chk_klMinTree875_t2_c1560 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 581 klMinTree875_t2_c1560 = true := rfl

private theorem chk_klMinTree875_t2_n1561 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 95 klMinTree875_t2_n1561 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1558 chk_klMinTree875_t2_c1559 chk_klMinTree875_t2_c1560

private theorem chk_klMinTree875_t2_c1562 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 176 klMinTree875_t2_c1562 = true := rfl

private theorem chk_klMinTree875_t2_c1563 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 419 klMinTree875_t2_c1563 = true := rfl

private theorem chk_klMinTree875_t2_c1564 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1148 klMinTree875_t2_c1564 = true := rfl

private theorem chk_klMinTree875_t2_c1565 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1877 klMinTree875_t2_c1565 = true := rfl

private theorem chk_klMinTree875_t2_n1566 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 419 klMinTree875_t2_n1566 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1563 chk_klMinTree875_t2_c1564 chk_klMinTree875_t2_c1565

private theorem chk_klMinTree875_t2_c1567 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 662 klMinTree875_t2_c1567 = true := rfl

private theorem chk_klMinTree875_t2_n1568 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 176 klMinTree875_t2_n1568 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1562 chk_klMinTree875_t2_n1566 chk_klMinTree875_t2_c1567

private theorem chk_klMinTree875_t2_n1569 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 14 klMinTree875_t2_n1569 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1554 chk_klMinTree875_t2_n1561 chk_klMinTree875_t2_n1568

private theorem chk_klMinTree875_t2_c1570 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 41 klMinTree875_t2_c1570 = true := rfl

private theorem chk_klMinTree875_t2_c1571 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 770 klMinTree875_t2_c1571 = true := rfl

private theorem chk_klMinTree875_t2_c1572 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1499 klMinTree875_t2_c1572 = true := rfl

private theorem chk_klMinTree875_t2_n1573 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 41 klMinTree875_t2_n1573 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1570 chk_klMinTree875_t2_c1571 chk_klMinTree875_t2_c1572

private theorem chk_klMinTree875_t2_c1574 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 284 klMinTree875_t2_c1574 = true := rfl

private theorem chk_klMinTree875_t2_c1575 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1013 klMinTree875_t2_c1575 = true := rfl

private theorem chk_klMinTree875_t2_c1576 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1742 klMinTree875_t2_c1576 = true := rfl

private theorem chk_klMinTree875_t2_n1577 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 284 klMinTree875_t2_n1577 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1574 chk_klMinTree875_t2_c1575 chk_klMinTree875_t2_c1576

private theorem chk_klMinTree875_t2_c1578 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 527 klMinTree875_t2_c1578 = true := rfl

private theorem chk_klMinTree875_t2_c1579 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1256 klMinTree875_t2_c1579 = true := rfl

private theorem chk_klMinTree875_t2_c1580 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1985 klMinTree875_t2_c1580 = true := rfl

private theorem chk_klMinTree875_t2_n1581 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 527 klMinTree875_t2_n1581 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1578 chk_klMinTree875_t2_c1579 chk_klMinTree875_t2_c1580

private theorem chk_klMinTree875_t2_n1582 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 41 klMinTree875_t2_n1582 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1573 chk_klMinTree875_t2_n1577 chk_klMinTree875_t2_n1581

private theorem chk_klMinTree875_t2_c1583 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 122 klMinTree875_t2_c1583 = true := rfl

private theorem chk_klMinTree875_t2_c1584 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 851 klMinTree875_t2_c1584 = true := rfl

private theorem chk_klMinTree875_t2_c1585 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1580 klMinTree875_t2_c1585 = true := rfl

private theorem chk_klMinTree875_t2_n1586 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 122 klMinTree875_t2_n1586 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1583 chk_klMinTree875_t2_c1584 chk_klMinTree875_t2_c1585

private theorem chk_klMinTree875_t2_c1587 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 365 klMinTree875_t2_c1587 = true := rfl

private theorem chk_klMinTree875_t2_c1588 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 608 klMinTree875_t2_c1588 = true := rfl

private theorem chk_klMinTree875_t2_n1589 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 122 klMinTree875_t2_n1589 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1586 chk_klMinTree875_t2_c1587 chk_klMinTree875_t2_c1588

private theorem chk_klMinTree875_t2_c1590 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 203 klMinTree875_t2_c1590 = true := rfl

private theorem chk_klMinTree875_t2_c1591 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 446 klMinTree875_t2_c1591 = true := rfl

private theorem chk_klMinTree875_t2_c1592 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 689 klMinTree875_t2_c1592 = true := rfl

private theorem chk_klMinTree875_t2_n1593 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 203 klMinTree875_t2_n1593 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1590 chk_klMinTree875_t2_c1591 chk_klMinTree875_t2_c1592

private theorem chk_klMinTree875_t2_n1594 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 41 klMinTree875_t2_n1594 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1582 chk_klMinTree875_t2_n1589 chk_klMinTree875_t2_n1593

private theorem chk_klMinTree875_t2_c1595 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 68 klMinTree875_t2_c1595 = true := rfl

private theorem chk_klMinTree875_t2_c1596 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 311 klMinTree875_t2_c1596 = true := rfl

private theorem chk_klMinTree875_t2_c1597 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 554 klMinTree875_t2_c1597 = true := rfl

private theorem chk_klMinTree875_t2_n1598 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 68 klMinTree875_t2_n1598 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1595 chk_klMinTree875_t2_c1596 chk_klMinTree875_t2_c1597

private theorem chk_klMinTree875_t2_c1599 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 149 klMinTree875_t2_c1599 = true := rfl

private theorem chk_klMinTree875_t2_c1600 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 878 klMinTree875_t2_c1600 = true := rfl

private theorem chk_klMinTree875_t2_c1601 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1607 klMinTree875_t2_c1601 = true := rfl

private theorem chk_klMinTree875_t2_n1602 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 149 klMinTree875_t2_n1602 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1599 chk_klMinTree875_t2_c1600 chk_klMinTree875_t2_c1601

private theorem chk_klMinTree875_t2_c1603 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 392 klMinTree875_t2_c1603 = true := rfl

private theorem chk_klMinTree875_t2_c1604 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1121 klMinTree875_t2_c1604 = true := rfl

private theorem chk_klMinTree875_t2_c1605 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1850 klMinTree875_t2_c1605 = true := rfl

private theorem chk_klMinTree875_t2_n1606 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 392 klMinTree875_t2_n1606 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1603 chk_klMinTree875_t2_c1604 chk_klMinTree875_t2_c1605

private theorem chk_klMinTree875_t2_c1607 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 635 klMinTree875_t2_c1607 = true := rfl

private theorem chk_klMinTree875_t2_n1608 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 149 klMinTree875_t2_n1608 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1602 chk_klMinTree875_t2_n1606 chk_klMinTree875_t2_c1607

private theorem chk_klMinTree875_t2_c1609 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 230 klMinTree875_t2_c1609 = true := rfl

private theorem chk_klMinTree875_t2_c1610 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 473 klMinTree875_t2_c1610 = true := rfl

private theorem chk_klMinTree875_t2_c1611 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 716 klMinTree875_t2_c1611 = true := rfl

private theorem chk_klMinTree875_t2_n1612 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 230 klMinTree875_t2_n1612 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1609 chk_klMinTree875_t2_c1610 chk_klMinTree875_t2_c1611

private theorem chk_klMinTree875_t2_n1613 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 68 klMinTree875_t2_n1613 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1598 chk_klMinTree875_t2_n1608 chk_klMinTree875_t2_n1612

private theorem chk_klMinTree875_t2_p211 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 14 klMinTree875_t2_p211 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1569 chk_klMinTree875_t2_n1594 chk_klMinTree875_t2_n1613

private theorem chk_klMinTree875_t2_c1614 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 23 klMinTree875_t2_c1614 = true := rfl

private theorem chk_klMinTree875_t2_c1615 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 266 klMinTree875_t2_c1615 = true := rfl

private theorem chk_klMinTree875_t2_c1616 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 509 klMinTree875_t2_c1616 = true := rfl

private theorem chk_klMinTree875_t2_c1617 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1238 klMinTree875_t2_c1617 = true := rfl

private theorem chk_klMinTree875_t2_c1618 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1967 klMinTree875_t2_c1618 = true := rfl

private theorem chk_klMinTree875_t2_n1619 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 509 klMinTree875_t2_n1619 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1616 chk_klMinTree875_t2_c1617 chk_klMinTree875_t2_c1618

private theorem chk_klMinTree875_t2_n1620 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 23 klMinTree875_t2_n1620 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1614 chk_klMinTree875_t2_c1615 chk_klMinTree875_t2_n1619

private theorem chk_klMinTree875_t2_c1621 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 104 klMinTree875_t2_c1621 = true := rfl

private theorem chk_klMinTree875_t2_c1622 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 833 klMinTree875_t2_c1622 = true := rfl

private theorem chk_klMinTree875_t2_c1623 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1562 klMinTree875_t2_c1623 = true := rfl

private theorem chk_klMinTree875_t2_n1624 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 104 klMinTree875_t2_n1624 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1621 chk_klMinTree875_t2_c1622 chk_klMinTree875_t2_c1623

private theorem chk_klMinTree875_t2_c1625 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 347 klMinTree875_t2_c1625 = true := rfl

private theorem chk_klMinTree875_t2_c1626 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 590 klMinTree875_t2_c1626 = true := rfl

private theorem chk_klMinTree875_t2_n1627 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 104 klMinTree875_t2_n1627 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1624 chk_klMinTree875_t2_c1625 chk_klMinTree875_t2_c1626

private theorem chk_klMinTree875_t2_c1628 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 185 klMinTree875_t2_c1628 = true := rfl

private theorem chk_klMinTree875_t2_c1629 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 428 klMinTree875_t2_c1629 = true := rfl

private theorem chk_klMinTree875_t2_c1630 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1157 klMinTree875_t2_c1630 = true := rfl

private theorem chk_klMinTree875_t2_c1631 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1886 klMinTree875_t2_c1631 = true := rfl

private theorem chk_klMinTree875_t2_n1632 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 428 klMinTree875_t2_n1632 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1629 chk_klMinTree875_t2_c1630 chk_klMinTree875_t2_c1631

private theorem chk_klMinTree875_t2_c1633 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 671 klMinTree875_t2_c1633 = true := rfl

private theorem chk_klMinTree875_t2_n1634 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 185 klMinTree875_t2_n1634 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1628 chk_klMinTree875_t2_n1632 chk_klMinTree875_t2_c1633

private theorem chk_klMinTree875_t2_n1635 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 23 klMinTree875_t2_n1635 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1620 chk_klMinTree875_t2_n1627 chk_klMinTree875_t2_n1634

private theorem chk_klMinTree875_t2_c1636 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 50 klMinTree875_t2_c1636 = true := rfl

private theorem chk_klMinTree875_t2_c1637 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 779 klMinTree875_t2_c1637 = true := rfl

private theorem chk_klMinTree875_t2_c1638 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1508 klMinTree875_t2_c1638 = true := rfl

private theorem chk_klMinTree875_t2_n1639 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 50 klMinTree875_t2_n1639 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1636 chk_klMinTree875_t2_c1637 chk_klMinTree875_t2_c1638

private theorem chk_klMinTree875_t2_c1640 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 293 klMinTree875_t2_c1640 = true := rfl

private theorem chk_klMinTree875_t2_c1641 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 536 klMinTree875_t2_c1641 = true := rfl

private theorem chk_klMinTree875_t2_n1642 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 50 klMinTree875_t2_n1642 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1639 chk_klMinTree875_t2_c1640 chk_klMinTree875_t2_c1641

private theorem chk_klMinTree875_t2_c1643 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 131 klMinTree875_t2_c1643 = true := rfl

private theorem chk_klMinTree875_t2_c1644 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 374 klMinTree875_t2_c1644 = true := rfl

private theorem chk_klMinTree875_t2_c1645 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1103 klMinTree875_t2_c1645 = true := rfl

private theorem chk_klMinTree875_t2_c1646 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1832 klMinTree875_t2_c1646 = true := rfl

private theorem chk_klMinTree875_t2_n1647 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 374 klMinTree875_t2_n1647 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1644 chk_klMinTree875_t2_c1645 chk_klMinTree875_t2_c1646

private theorem chk_klMinTree875_t2_c1648 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 617 klMinTree875_t2_c1648 = true := rfl

private theorem chk_klMinTree875_t2_n1649 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 131 klMinTree875_t2_n1649 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1643 chk_klMinTree875_t2_n1647 chk_klMinTree875_t2_c1648

private theorem chk_klMinTree875_t2_c1650 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 212 klMinTree875_t2_c1650 = true := rfl

private theorem chk_klMinTree875_t2_c1651 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 455 klMinTree875_t2_c1651 = true := rfl

private theorem chk_klMinTree875_t2_c1652 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 698 klMinTree875_t2_c1652 = true := rfl

private theorem chk_klMinTree875_t2_n1653 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 212 klMinTree875_t2_n1653 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1650 chk_klMinTree875_t2_c1651 chk_klMinTree875_t2_c1652

private theorem chk_klMinTree875_t2_n1654 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 50 klMinTree875_t2_n1654 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1642 chk_klMinTree875_t2_n1649 chk_klMinTree875_t2_n1653

private theorem chk_klMinTree875_t2_c1655 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 77 klMinTree875_t2_c1655 = true := rfl

private theorem chk_klMinTree875_t2_c1656 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 320 klMinTree875_t2_c1656 = true := rfl

private theorem chk_klMinTree875_t2_c1657 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 563 klMinTree875_t2_c1657 = true := rfl

private theorem chk_klMinTree875_t2_n1658 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 77 klMinTree875_t2_n1658 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1655 chk_klMinTree875_t2_c1656 chk_klMinTree875_t2_c1657

private theorem chk_klMinTree875_t2_c1659 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 158 klMinTree875_t2_c1659 = true := rfl

private theorem chk_klMinTree875_t2_c1660 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 401 klMinTree875_t2_c1660 = true := rfl

private theorem chk_klMinTree875_t2_c1661 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 644 klMinTree875_t2_c1661 = true := rfl

private theorem chk_klMinTree875_t2_n1662 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 158 klMinTree875_t2_n1662 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1659 chk_klMinTree875_t2_c1660 chk_klMinTree875_t2_c1661

private theorem chk_klMinTree875_t2_c1663 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 239 klMinTree875_t2_c1663 = true := rfl

private theorem chk_klMinTree875_t2_c1664 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 482 klMinTree875_t2_c1664 = true := rfl

private theorem chk_klMinTree875_t2_c1665 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 725 klMinTree875_t2_c1665 = true := rfl

private theorem chk_klMinTree875_t2_n1666 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 239 klMinTree875_t2_n1666 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1663 chk_klMinTree875_t2_c1664 chk_klMinTree875_t2_c1665

private theorem chk_klMinTree875_t2_n1667 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 77 klMinTree875_t2_n1667 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1658 chk_klMinTree875_t2_n1662 chk_klMinTree875_t2_n1666

private theorem chk_klMinTree875_t2_p212 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 23 klMinTree875_t2_p212 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1635 chk_klMinTree875_t2_n1654 chk_klMinTree875_t2_n1667

/-- Verified `klMinCheckSub2` certificate shard `TwoG` (`50,985` leaves). -/
theorem klMinTree875_checkTwoG :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 5 klMinTree875_t2_p210 = true ∧
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 14 klMinTree875_t2_p211 = true ∧
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 23 klMinTree875_t2_p212 = true :=
  ⟨chk_klMinTree875_t2_p210, chk_klMinTree875_t2_p211, chk_klMinTree875_t2_p212⟩

end
