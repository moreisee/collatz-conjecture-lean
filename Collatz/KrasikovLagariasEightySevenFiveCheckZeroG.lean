module

public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightySevenFiveTreeZero
public import Collatz.KrasikovLagariasEightySevenFiveTreeTwo

/-!
# Krasikov–Lagarias `γ = 7/8` (`0.875`) Check Shard `ZeroG`

Kernel-verified `klMinCheckSub0` leaf-inequality shard covering `3` depth-3 subtrees
(`p220`, `p221`, `p222`; `58,625` leaves) of `klMinTree875_t0`.
-/

@[expose] public section

private theorem chk_klMinTree875_t0_c1443 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 8 klMinTree875_t0_c1443 = true := rfl

private theorem chk_klMinTree875_t0_c1444 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 737 klMinTree875_t0_c1444 = true := rfl

private theorem chk_klMinTree875_t0_c1445 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1466 klMinTree875_t0_c1445 = true := rfl

private theorem chk_klMinTree875_t0_n1446 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 8 klMinTree875_t0_n1446 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1443 chk_klMinTree875_t0_c1444 chk_klMinTree875_t0_c1445

private theorem chk_klMinTree875_t0_c1447 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 251 klMinTree875_t0_c1447 = true := rfl

private theorem chk_klMinTree875_t0_c1448 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 494 klMinTree875_t0_c1448 = true := rfl

private theorem chk_klMinTree875_t0_n1449 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 8 klMinTree875_t0_n1449 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1446 chk_klMinTree875_t0_c1447 chk_klMinTree875_t0_c1448

private theorem chk_klMinTree875_t0_c1450 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 89 klMinTree875_t0_c1450 = true := rfl

private theorem chk_klMinTree875_t0_c1451 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 332 klMinTree875_t0_c1451 = true := rfl

private theorem chk_klMinTree875_t0_c1452 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1061 klMinTree875_t0_c1452 = true := rfl

private theorem chk_klMinTree875_t0_c1453 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1790 klMinTree875_t0_c1453 = true := rfl

private theorem chk_klMinTree875_t0_n1454 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 332 klMinTree875_t0_n1454 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1451 chk_klMinTree875_t0_c1452 chk_klMinTree875_t0_c1453

private theorem chk_klMinTree875_t0_c1455 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 575 klMinTree875_t0_c1455 = true := rfl

private theorem chk_klMinTree875_t0_n1456 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 89 klMinTree875_t0_n1456 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1450 chk_klMinTree875_t0_n1454 chk_klMinTree875_t0_c1455

private theorem chk_klMinTree875_t0_c1457 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 170 klMinTree875_t0_c1457 = true := rfl

private theorem chk_klMinTree875_t0_c1458 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 899 klMinTree875_t0_c1458 = true := rfl

private theorem chk_klMinTree875_t0_c1459 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1628 klMinTree875_t0_c1459 = true := rfl

private theorem chk_klMinTree875_t0_n1460 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 170 klMinTree875_t0_n1460 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1457 chk_klMinTree875_t0_c1458 chk_klMinTree875_t0_c1459

private theorem chk_klMinTree875_t0_c1461 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 413 klMinTree875_t0_c1461 = true := rfl

private theorem chk_klMinTree875_t0_c1462 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1142 klMinTree875_t0_c1462 = true := rfl

private theorem chk_klMinTree875_t0_c1463 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1871 klMinTree875_t0_c1463 = true := rfl

private theorem chk_klMinTree875_t0_n1464 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 413 klMinTree875_t0_n1464 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1461 chk_klMinTree875_t0_c1462 chk_klMinTree875_t0_c1463

private theorem chk_klMinTree875_t0_c1465 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 656 klMinTree875_t0_c1465 = true := rfl

private theorem chk_klMinTree875_t0_c1466 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1385 klMinTree875_t0_c1466 = true := rfl

private theorem chk_klMinTree875_t0_c1467 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 2114 klMinTree875_t0_c1467 = true := rfl

private theorem chk_klMinTree875_t0_n1468 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 656 klMinTree875_t0_n1468 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1465 chk_klMinTree875_t0_c1466 chk_klMinTree875_t0_c1467

private theorem chk_klMinTree875_t0_n1469 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 170 klMinTree875_t0_n1469 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1460 chk_klMinTree875_t0_n1464 chk_klMinTree875_t0_n1468

private theorem chk_klMinTree875_t0_n1470 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 8 klMinTree875_t0_n1470 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1449 chk_klMinTree875_t0_n1456 chk_klMinTree875_t0_n1469

private theorem chk_klMinTree875_t0_c1471 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 35 klMinTree875_t0_c1471 = true := rfl

private theorem chk_klMinTree875_t0_c1472 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 278 klMinTree875_t0_c1472 = true := rfl

private theorem chk_klMinTree875_t0_c1473 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 521 klMinTree875_t0_c1473 = true := rfl

private theorem chk_klMinTree875_t0_n1474 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 35 klMinTree875_t0_n1474 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1471 chk_klMinTree875_t0_c1472 chk_klMinTree875_t0_c1473

private theorem chk_klMinTree875_t0_c1475 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 116 klMinTree875_t0_c1475 = true := rfl

private theorem chk_klMinTree875_t0_c1476 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 845 klMinTree875_t0_c1476 = true := rfl

private theorem chk_klMinTree875_t0_c1477 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1574 klMinTree875_t0_c1477 = true := rfl

private theorem chk_klMinTree875_t0_n1478 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 116 klMinTree875_t0_n1478 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1475 chk_klMinTree875_t0_c1476 chk_klMinTree875_t0_c1477

private theorem chk_klMinTree875_t0_c1479 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 359 klMinTree875_t0_c1479 = true := rfl

private theorem chk_klMinTree875_t0_c1480 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 602 klMinTree875_t0_c1480 = true := rfl

private theorem chk_klMinTree875_t0_c1481 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1331 klMinTree875_t0_c1481 = true := rfl

private theorem chk_klMinTree875_t0_c1482 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 2060 klMinTree875_t0_c1482 = true := rfl

private theorem chk_klMinTree875_t0_n1483 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 602 klMinTree875_t0_n1483 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1480 chk_klMinTree875_t0_c1481 chk_klMinTree875_t0_c1482

private theorem chk_klMinTree875_t0_n1484 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 116 klMinTree875_t0_n1484 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1478 chk_klMinTree875_t0_c1479 chk_klMinTree875_t0_n1483

private theorem chk_klMinTree875_t0_c1485 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 197 klMinTree875_t0_c1485 = true := rfl

private theorem chk_klMinTree875_t0_c1486 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 926 klMinTree875_t0_c1486 = true := rfl

private theorem chk_klMinTree875_t0_c1487 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1655 klMinTree875_t0_c1487 = true := rfl

private theorem chk_klMinTree875_t0_n1488 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 197 klMinTree875_t0_n1488 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1485 chk_klMinTree875_t0_c1486 chk_klMinTree875_t0_c1487

private theorem chk_klMinTree875_t0_c1489 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 440 klMinTree875_t0_c1489 = true := rfl

private theorem chk_klMinTree875_t0_c1490 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 683 klMinTree875_t0_c1490 = true := rfl

private theorem chk_klMinTree875_t0_n1491 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 197 klMinTree875_t0_n1491 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1488 chk_klMinTree875_t0_c1489 chk_klMinTree875_t0_c1490

private theorem chk_klMinTree875_t0_n1492 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 35 klMinTree875_t0_n1492 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1474 chk_klMinTree875_t0_n1484 chk_klMinTree875_t0_n1491

private theorem chk_klMinTree875_t0_c1493 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 62 klMinTree875_t0_c1493 = true := rfl

private theorem chk_klMinTree875_t0_c1494 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 791 klMinTree875_t0_c1494 = true := rfl

private theorem chk_klMinTree875_t0_c1495 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1520 klMinTree875_t0_c1495 = true := rfl

private theorem chk_klMinTree875_t0_n1496 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 62 klMinTree875_t0_n1496 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1493 chk_klMinTree875_t0_c1494 chk_klMinTree875_t0_c1495

private theorem chk_klMinTree875_t0_c1497 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 305 klMinTree875_t0_c1497 = true := rfl

private theorem chk_klMinTree875_t0_c1498 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 548 klMinTree875_t0_c1498 = true := rfl

private theorem chk_klMinTree875_t0_n1499 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 62 klMinTree875_t0_n1499 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1496 chk_klMinTree875_t0_c1497 chk_klMinTree875_t0_c1498

private theorem chk_klMinTree875_t0_c1500 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 143 klMinTree875_t0_c1500 = true := rfl

private theorem chk_klMinTree875_t0_c1501 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 386 klMinTree875_t0_c1501 = true := rfl

private theorem chk_klMinTree875_t0_c1502 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1115 klMinTree875_t0_c1502 = true := rfl

private theorem chk_klMinTree875_t0_c1503 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1844 klMinTree875_t0_c1503 = true := rfl

private theorem chk_klMinTree875_t0_n1504 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 386 klMinTree875_t0_n1504 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1501 chk_klMinTree875_t0_c1502 chk_klMinTree875_t0_c1503

private theorem chk_klMinTree875_t0_c1505 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 629 klMinTree875_t0_c1505 = true := rfl

private theorem chk_klMinTree875_t0_c1506 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1358 klMinTree875_t0_c1506 = true := rfl

private theorem chk_klMinTree875_t0_c1507 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 2087 klMinTree875_t0_c1507 = true := rfl

private theorem chk_klMinTree875_t0_n1508 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 629 klMinTree875_t0_n1508 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1505 chk_klMinTree875_t0_c1506 chk_klMinTree875_t0_c1507

private theorem chk_klMinTree875_t0_n1509 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 143 klMinTree875_t0_n1509 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1500 chk_klMinTree875_t0_n1504 chk_klMinTree875_t0_n1508

private theorem chk_klMinTree875_t0_c1510 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 224 klMinTree875_t0_c1510 = true := rfl

private theorem chk_klMinTree875_t0_c1511 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 467 klMinTree875_t0_c1511 = true := rfl

private theorem chk_klMinTree875_t0_c1512 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1196 klMinTree875_t0_c1512 = true := rfl

private theorem chk_klMinTree875_t0_c1513 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1925 klMinTree875_t0_c1513 = true := rfl

private theorem chk_klMinTree875_t0_n1514 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 467 klMinTree875_t0_n1514 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1511 chk_klMinTree875_t0_c1512 chk_klMinTree875_t0_c1513

private theorem chk_klMinTree875_t0_c1515 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 710 klMinTree875_t0_c1515 = true := rfl

private theorem chk_klMinTree875_t0_n1516 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 224 klMinTree875_t0_n1516 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1510 chk_klMinTree875_t0_n1514 chk_klMinTree875_t0_c1515

private theorem chk_klMinTree875_t0_n1517 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 62 klMinTree875_t0_n1517 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1499 chk_klMinTree875_t0_n1509 chk_klMinTree875_t0_n1516

private theorem chk_klMinTree875_t0_p220 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 8 klMinTree875_t0_p220 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1470 chk_klMinTree875_t0_n1492 chk_klMinTree875_t0_n1517

private theorem chk_klMinTree875_t0_c1518 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 17 klMinTree875_t0_c1518 = true := rfl

private theorem chk_klMinTree875_t0_c1519 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 746 klMinTree875_t0_c1519 = true := rfl

private theorem chk_klMinTree875_t0_c1520 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1475 klMinTree875_t0_c1520 = true := rfl

private theorem chk_klMinTree875_t0_n1521 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 17 klMinTree875_t0_n1521 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1518 chk_klMinTree875_t0_c1519 chk_klMinTree875_t0_c1520

private theorem chk_klMinTree875_t0_c1522 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 260 klMinTree875_t0_c1522 = true := rfl

private theorem chk_klMinTree875_t0_c1523 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 989 klMinTree875_t0_c1523 = true := rfl

private theorem chk_klMinTree875_t0_c1524 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1718 klMinTree875_t0_c1524 = true := rfl

private theorem chk_klMinTree875_t0_n1525 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 260 klMinTree875_t0_n1525 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1522 chk_klMinTree875_t0_c1523 chk_klMinTree875_t0_c1524

private theorem chk_klMinTree875_t0_c1526 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 503 klMinTree875_t0_c1526 = true := rfl

private theorem chk_klMinTree875_t0_c1527 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1232 klMinTree875_t0_c1527 = true := rfl

private theorem chk_klMinTree875_t0_c1528 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1961 klMinTree875_t0_c1528 = true := rfl

private theorem chk_klMinTree875_t0_n1529 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 503 klMinTree875_t0_n1529 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1526 chk_klMinTree875_t0_c1527 chk_klMinTree875_t0_c1528

private theorem chk_klMinTree875_t0_n1530 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 17 klMinTree875_t0_n1530 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1521 chk_klMinTree875_t0_n1525 chk_klMinTree875_t0_n1529

private theorem chk_klMinTree875_t0_c1531 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 98 klMinTree875_t0_c1531 = true := rfl

private theorem chk_klMinTree875_t0_c1532 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 827 klMinTree875_t0_c1532 = true := rfl

private theorem chk_klMinTree875_t0_c1533 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1556 klMinTree875_t0_c1533 = true := rfl

private theorem chk_klMinTree875_t0_n1534 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 98 klMinTree875_t0_n1534 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1531 chk_klMinTree875_t0_c1532 chk_klMinTree875_t0_c1533

private theorem chk_klMinTree875_t0_c1535 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 341 klMinTree875_t0_c1535 = true := rfl

private theorem chk_klMinTree875_t0_c1536 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1070 klMinTree875_t0_c1536 = true := rfl

private theorem chk_klMinTree875_t0_c1537 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1799 klMinTree875_t0_c1537 = true := rfl

private theorem chk_klMinTree875_t0_n1538 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 341 klMinTree875_t0_n1538 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1535 chk_klMinTree875_t0_c1536 chk_klMinTree875_t0_c1537

private theorem chk_klMinTree875_t0_c1539 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 584 klMinTree875_t0_c1539 = true := rfl

private theorem chk_klMinTree875_t0_c1540 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1313 klMinTree875_t0_c1540 = true := rfl

private theorem chk_klMinTree875_t0_c1541 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 2042 klMinTree875_t0_c1541 = true := rfl

private theorem chk_klMinTree875_t0_n1542 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 584 klMinTree875_t0_n1542 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1539 chk_klMinTree875_t0_c1540 chk_klMinTree875_t0_c1541

private theorem chk_klMinTree875_t0_n1543 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 98 klMinTree875_t0_n1543 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1534 chk_klMinTree875_t0_n1538 chk_klMinTree875_t0_n1542

private theorem chk_klMinTree875_t0_c1544 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 179 klMinTree875_t0_c1544 = true := rfl

private theorem chk_klMinTree875_t0_c1545 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 422 klMinTree875_t0_c1545 = true := rfl

private theorem chk_klMinTree875_t0_c1546 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1151 klMinTree875_t0_c1546 = true := rfl

private theorem chk_klMinTree875_t0_c1547 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1880 klMinTree875_t0_c1547 = true := rfl

private theorem chk_klMinTree875_t0_n1548 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 422 klMinTree875_t0_n1548 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1545 chk_klMinTree875_t0_c1546 chk_klMinTree875_t0_c1547

private theorem chk_klMinTree875_t0_c1549 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 665 klMinTree875_t0_c1549 = true := rfl

private theorem chk_klMinTree875_t0_c1550 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1394 klMinTree875_t0_c1550 = true := rfl

private theorem chk_klMinTree875_t0_c1551 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 2123 klMinTree875_t0_c1551 = true := rfl

private theorem chk_klMinTree875_t0_n1552 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 665 klMinTree875_t0_n1552 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1549 chk_klMinTree875_t0_c1550 chk_klMinTree875_t0_c1551

private theorem chk_klMinTree875_t0_n1553 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 179 klMinTree875_t0_n1553 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1544 chk_klMinTree875_t0_n1548 chk_klMinTree875_t0_n1552

private theorem chk_klMinTree875_t0_n1554 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 17 klMinTree875_t0_n1554 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1530 chk_klMinTree875_t0_n1543 chk_klMinTree875_t0_n1553

private theorem chk_klMinTree875_t0_c1555 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 44 klMinTree875_t0_c1555 = true := rfl

private theorem chk_klMinTree875_t0_c1556 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 287 klMinTree875_t0_c1556 = true := rfl

private theorem chk_klMinTree875_t0_c1557 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1016 klMinTree875_t0_c1557 = true := rfl

private theorem chk_klMinTree875_t0_c1558 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1745 klMinTree875_t0_c1558 = true := rfl

private theorem chk_klMinTree875_t0_n1559 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 287 klMinTree875_t0_n1559 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1556 chk_klMinTree875_t0_c1557 chk_klMinTree875_t0_c1558

private theorem chk_klMinTree875_t0_c1560 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 530 klMinTree875_t0_c1560 = true := rfl

private theorem chk_klMinTree875_t0_n1561 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 44 klMinTree875_t0_n1561 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1555 chk_klMinTree875_t0_n1559 chk_klMinTree875_t0_c1560

private theorem chk_klMinTree875_t0_c1562 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 125 klMinTree875_t0_c1562 = true := rfl

private theorem chk_klMinTree875_t0_c1563 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 368 klMinTree875_t0_c1563 = true := rfl

private theorem chk_klMinTree875_t0_c1564 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 611 klMinTree875_t0_c1564 = true := rfl

private theorem chk_klMinTree875_t0_n1565 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 125 klMinTree875_t0_n1565 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1562 chk_klMinTree875_t0_c1563 chk_klMinTree875_t0_c1564

private theorem chk_klMinTree875_t0_c1566 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 206 klMinTree875_t0_c1566 = true := rfl

private theorem chk_klMinTree875_t0_c1567 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 449 klMinTree875_t0_c1567 = true := rfl

private theorem chk_klMinTree875_t0_c1568 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 692 klMinTree875_t0_c1568 = true := rfl

private theorem chk_klMinTree875_t0_n1569 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 206 klMinTree875_t0_n1569 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1566 chk_klMinTree875_t0_c1567 chk_klMinTree875_t0_c1568

private theorem chk_klMinTree875_t0_n1570 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 44 klMinTree875_t0_n1570 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1561 chk_klMinTree875_t0_n1565 chk_klMinTree875_t0_n1569

private theorem chk_klMinTree875_t0_c1571 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 71 klMinTree875_t0_c1571 = true := rfl

private theorem chk_klMinTree875_t0_c1572 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 314 klMinTree875_t0_c1572 = true := rfl

private theorem chk_klMinTree875_t0_c1573 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 557 klMinTree875_t0_c1573 = true := rfl

private theorem chk_klMinTree875_t0_n1574 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 71 klMinTree875_t0_n1574 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1571 chk_klMinTree875_t0_c1572 chk_klMinTree875_t0_c1573

private theorem chk_klMinTree875_t0_c1575 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 152 klMinTree875_t0_c1575 = true := rfl

private theorem chk_klMinTree875_t0_c1576 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 881 klMinTree875_t0_c1576 = true := rfl

private theorem chk_klMinTree875_t0_c1577 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1610 klMinTree875_t0_c1577 = true := rfl

private theorem chk_klMinTree875_t0_n1578 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 152 klMinTree875_t0_n1578 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1575 chk_klMinTree875_t0_c1576 chk_klMinTree875_t0_c1577

private theorem chk_klMinTree875_t0_c1579 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 395 klMinTree875_t0_c1579 = true := rfl

private theorem chk_klMinTree875_t0_c1580 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1124 klMinTree875_t0_c1580 = true := rfl

private theorem chk_klMinTree875_t0_c1581 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1853 klMinTree875_t0_c1581 = true := rfl

private theorem chk_klMinTree875_t0_n1582 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 395 klMinTree875_t0_n1582 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1579 chk_klMinTree875_t0_c1580 chk_klMinTree875_t0_c1581

private theorem chk_klMinTree875_t0_c1583 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 638 klMinTree875_t0_c1583 = true := rfl

private theorem chk_klMinTree875_t0_n1584 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 152 klMinTree875_t0_n1584 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1578 chk_klMinTree875_t0_n1582 chk_klMinTree875_t0_c1583

private theorem chk_klMinTree875_t0_c1585 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 233 klMinTree875_t0_c1585 = true := rfl

private theorem chk_klMinTree875_t0_c1586 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 476 klMinTree875_t0_c1586 = true := rfl

private theorem chk_klMinTree875_t0_c1587 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 719 klMinTree875_t0_c1587 = true := rfl

private theorem chk_klMinTree875_t0_n1588 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 233 klMinTree875_t0_n1588 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1585 chk_klMinTree875_t0_c1586 chk_klMinTree875_t0_c1587

private theorem chk_klMinTree875_t0_n1589 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 71 klMinTree875_t0_n1589 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1574 chk_klMinTree875_t0_n1584 chk_klMinTree875_t0_n1588

private theorem chk_klMinTree875_t0_p221 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 17 klMinTree875_t0_p221 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1554 chk_klMinTree875_t0_n1570 chk_klMinTree875_t0_n1589

private theorem chk_klMinTree875_t0_c1590 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 26 klMinTree875_t0_c1590 = true := rfl

private theorem chk_klMinTree875_t0_c1591 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 755 klMinTree875_t0_c1591 = true := rfl

private theorem chk_klMinTree875_t0_c1592 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1484 klMinTree875_t0_c1592 = true := rfl

private theorem chk_klMinTree875_t0_n1593 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 26 klMinTree875_t0_n1593 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1590 chk_klMinTree875_t0_c1591 chk_klMinTree875_t0_c1592

private theorem chk_klMinTree875_t0_c1594 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 269 klMinTree875_t0_c1594 = true := rfl

private theorem chk_klMinTree875_t0_c1595 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 512 klMinTree875_t0_c1595 = true := rfl

private theorem chk_klMinTree875_t0_c1596 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1241 klMinTree875_t0_c1596 = true := rfl

private theorem chk_klMinTree875_t0_c1597 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1970 klMinTree875_t0_c1597 = true := rfl

private theorem chk_klMinTree875_t0_n1598 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 512 klMinTree875_t0_n1598 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1595 chk_klMinTree875_t0_c1596 chk_klMinTree875_t0_c1597

private theorem chk_klMinTree875_t0_n1599 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 26 klMinTree875_t0_n1599 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1593 chk_klMinTree875_t0_c1594 chk_klMinTree875_t0_n1598

private theorem chk_klMinTree875_t0_c1600 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 107 klMinTree875_t0_c1600 = true := rfl

private theorem chk_klMinTree875_t0_c1601 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 836 klMinTree875_t0_c1601 = true := rfl

private theorem chk_klMinTree875_t0_c1602 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1565 klMinTree875_t0_c1602 = true := rfl

private theorem chk_klMinTree875_t0_n1603 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 107 klMinTree875_t0_n1603 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1600 chk_klMinTree875_t0_c1601 chk_klMinTree875_t0_c1602

private theorem chk_klMinTree875_t0_c1604 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 350 klMinTree875_t0_c1604 = true := rfl

private theorem chk_klMinTree875_t0_c1605 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 593 klMinTree875_t0_c1605 = true := rfl

private theorem chk_klMinTree875_t0_n1606 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 107 klMinTree875_t0_n1606 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1603 chk_klMinTree875_t0_c1604 chk_klMinTree875_t0_c1605

private theorem chk_klMinTree875_t0_c1607 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 188 klMinTree875_t0_c1607 = true := rfl

private theorem chk_klMinTree875_t0_c1608 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 431 klMinTree875_t0_c1608 = true := rfl

private theorem chk_klMinTree875_t0_c1609 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 674 klMinTree875_t0_c1609 = true := rfl

private theorem chk_klMinTree875_t0_c1610 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1403 klMinTree875_t0_c1610 = true := rfl

private theorem chk_klMinTree875_t0_c1611 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 2132 klMinTree875_t0_c1611 = true := rfl

private theorem chk_klMinTree875_t0_n1612 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 674 klMinTree875_t0_n1612 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1609 chk_klMinTree875_t0_c1610 chk_klMinTree875_t0_c1611

private theorem chk_klMinTree875_t0_n1613 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 188 klMinTree875_t0_n1613 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1607 chk_klMinTree875_t0_c1608 chk_klMinTree875_t0_n1612

private theorem chk_klMinTree875_t0_n1614 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 26 klMinTree875_t0_n1614 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1599 chk_klMinTree875_t0_n1606 chk_klMinTree875_t0_n1613

private theorem chk_klMinTree875_t0_c1615 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 53 klMinTree875_t0_c1615 = true := rfl

private theorem chk_klMinTree875_t0_c1616 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 782 klMinTree875_t0_c1616 = true := rfl

private theorem chk_klMinTree875_t0_c1617 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1511 klMinTree875_t0_c1617 = true := rfl

private theorem chk_klMinTree875_t0_n1618 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 53 klMinTree875_t0_n1618 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1615 chk_klMinTree875_t0_c1616 chk_klMinTree875_t0_c1617

private theorem chk_klMinTree875_t0_c1619 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 296 klMinTree875_t0_c1619 = true := rfl

private theorem chk_klMinTree875_t0_c1620 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1025 klMinTree875_t0_c1620 = true := rfl

private theorem chk_klMinTree875_t0_c1621 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1754 klMinTree875_t0_c1621 = true := rfl

private theorem chk_klMinTree875_t0_n1622 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 296 klMinTree875_t0_n1622 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1619 chk_klMinTree875_t0_c1620 chk_klMinTree875_t0_c1621

private theorem chk_klMinTree875_t0_c1623 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 539 klMinTree875_t0_c1623 = true := rfl

private theorem chk_klMinTree875_t0_n1624 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 53 klMinTree875_t0_n1624 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1618 chk_klMinTree875_t0_n1622 chk_klMinTree875_t0_c1623

private theorem chk_klMinTree875_t0_c1625 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 134 klMinTree875_t0_c1625 = true := rfl

private theorem chk_klMinTree875_t0_c1626 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 863 klMinTree875_t0_c1626 = true := rfl

private theorem chk_klMinTree875_t0_c1627 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1592 klMinTree875_t0_c1627 = true := rfl

private theorem chk_klMinTree875_t0_n1628 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 134 klMinTree875_t0_n1628 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1625 chk_klMinTree875_t0_c1626 chk_klMinTree875_t0_c1627

private theorem chk_klMinTree875_t0_c1629 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 377 klMinTree875_t0_c1629 = true := rfl

private theorem chk_klMinTree875_t0_c1630 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1106 klMinTree875_t0_c1630 = true := rfl

private theorem chk_klMinTree875_t0_c1631 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1835 klMinTree875_t0_c1631 = true := rfl

private theorem chk_klMinTree875_t0_n1632 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 377 klMinTree875_t0_n1632 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1629 chk_klMinTree875_t0_c1630 chk_klMinTree875_t0_c1631

private theorem chk_klMinTree875_t0_c1633 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 620 klMinTree875_t0_c1633 = true := rfl

private theorem chk_klMinTree875_t0_c1634 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1349 klMinTree875_t0_c1634 = true := rfl

private theorem chk_klMinTree875_t0_c1635 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 2078 klMinTree875_t0_c1635 = true := rfl

private theorem chk_klMinTree875_t0_n1636 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 620 klMinTree875_t0_n1636 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1633 chk_klMinTree875_t0_c1634 chk_klMinTree875_t0_c1635

private theorem chk_klMinTree875_t0_n1637 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 134 klMinTree875_t0_n1637 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1628 chk_klMinTree875_t0_n1632 chk_klMinTree875_t0_n1636

private theorem chk_klMinTree875_t0_c1638 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 215 klMinTree875_t0_c1638 = true := rfl

private theorem chk_klMinTree875_t0_c1639 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 944 klMinTree875_t0_c1639 = true := rfl

private theorem chk_klMinTree875_t0_c1640 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1673 klMinTree875_t0_c1640 = true := rfl

private theorem chk_klMinTree875_t0_n1641 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 215 klMinTree875_t0_n1641 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1638 chk_klMinTree875_t0_c1639 chk_klMinTree875_t0_c1640

private theorem chk_klMinTree875_t0_c1642 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 458 klMinTree875_t0_c1642 = true := rfl

private theorem chk_klMinTree875_t0_c1643 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1187 klMinTree875_t0_c1643 = true := rfl

private theorem chk_klMinTree875_t0_c1644 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1916 klMinTree875_t0_c1644 = true := rfl

private theorem chk_klMinTree875_t0_n1645 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 458 klMinTree875_t0_n1645 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1642 chk_klMinTree875_t0_c1643 chk_klMinTree875_t0_c1644

private theorem chk_klMinTree875_t0_c1646 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 701 klMinTree875_t0_c1646 = true := rfl

private theorem chk_klMinTree875_t0_n1647 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 215 klMinTree875_t0_n1647 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1641 chk_klMinTree875_t0_n1645 chk_klMinTree875_t0_c1646

private theorem chk_klMinTree875_t0_n1648 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 53 klMinTree875_t0_n1648 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1624 chk_klMinTree875_t0_n1637 chk_klMinTree875_t0_n1647

private theorem chk_klMinTree875_t0_c1649 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 80 klMinTree875_t0_c1649 = true := rfl

private theorem chk_klMinTree875_t0_c1650 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 809 klMinTree875_t0_c1650 = true := rfl

private theorem chk_klMinTree875_t0_c1651 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1538 klMinTree875_t0_c1651 = true := rfl

private theorem chk_klMinTree875_t0_n1652 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 80 klMinTree875_t0_n1652 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1649 chk_klMinTree875_t0_c1650 chk_klMinTree875_t0_c1651

private theorem chk_klMinTree875_t0_c1653 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 323 klMinTree875_t0_c1653 = true := rfl

private theorem chk_klMinTree875_t0_c1654 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 566 klMinTree875_t0_c1654 = true := rfl

private theorem chk_klMinTree875_t0_c1655 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1295 klMinTree875_t0_c1655 = true := rfl

private theorem chk_klMinTree875_t0_c1656 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 2024 klMinTree875_t0_c1656 = true := rfl

private theorem chk_klMinTree875_t0_n1657 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 566 klMinTree875_t0_n1657 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1654 chk_klMinTree875_t0_c1655 chk_klMinTree875_t0_c1656

private theorem chk_klMinTree875_t0_n1658 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 80 klMinTree875_t0_n1658 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1652 chk_klMinTree875_t0_c1653 chk_klMinTree875_t0_n1657

private theorem chk_klMinTree875_t0_c1659 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 161 klMinTree875_t0_c1659 = true := rfl

private theorem chk_klMinTree875_t0_c1660 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 404 klMinTree875_t0_c1660 = true := rfl

private theorem chk_klMinTree875_t0_c1661 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1133 klMinTree875_t0_c1661 = true := rfl

private theorem chk_klMinTree875_t0_c1662 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1862 klMinTree875_t0_c1662 = true := rfl

private theorem chk_klMinTree875_t0_n1663 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 404 klMinTree875_t0_n1663 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1660 chk_klMinTree875_t0_c1661 chk_klMinTree875_t0_c1662

private theorem chk_klMinTree875_t0_c1664 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 647 klMinTree875_t0_c1664 = true := rfl

private theorem chk_klMinTree875_t0_n1665 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 161 klMinTree875_t0_n1665 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1659 chk_klMinTree875_t0_n1663 chk_klMinTree875_t0_c1664

private theorem chk_klMinTree875_t0_c1666 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 242 klMinTree875_t0_c1666 = true := rfl

private theorem chk_klMinTree875_t0_c1667 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 971 klMinTree875_t0_c1667 = true := rfl

private theorem chk_klMinTree875_t0_c1668 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1700 klMinTree875_t0_c1668 = true := rfl

private theorem chk_klMinTree875_t0_n1669 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 242 klMinTree875_t0_n1669 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1666 chk_klMinTree875_t0_c1667 chk_klMinTree875_t0_c1668

private theorem chk_klMinTree875_t0_c1670 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 485 klMinTree875_t0_c1670 = true := rfl

private theorem chk_klMinTree875_t0_c1671 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 728 klMinTree875_t0_c1671 = true := rfl

private theorem chk_klMinTree875_t0_n1672 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 242 klMinTree875_t0_n1672 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1669 chk_klMinTree875_t0_c1670 chk_klMinTree875_t0_c1671

private theorem chk_klMinTree875_t0_n1673 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 80 klMinTree875_t0_n1673 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1658 chk_klMinTree875_t0_n1665 chk_klMinTree875_t0_n1672

private theorem chk_klMinTree875_t0_p222 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 26 klMinTree875_t0_p222 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1614 chk_klMinTree875_t0_n1648 chk_klMinTree875_t0_n1673

/-- Verified `klMinCheckSub0` certificate shard `ZeroG` (`58,625` leaves). -/
theorem klMinTree875_checkZeroG :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 8 klMinTree875_t0_p220 = true ∧
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 17 klMinTree875_t0_p221 = true ∧
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 26 klMinTree875_t0_p222 = true :=
  ⟨chk_klMinTree875_t0_p220, chk_klMinTree875_t0_p221, chk_klMinTree875_t0_p222⟩

end
