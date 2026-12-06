module

public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeZero
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeTwo

/-!
# Krasikov–Lagarias `γ = 22/25 = 0.880` Check Shard `ZeroG`

Kernel-verified `klMinCheckSub0` leaf-inequality shard covering `2` depth-3 subtrees
(`p110`, `p111`; `58,482` leaves) of `klMinTree880_t0`.
-/

@[expose] public section

private theorem chk_klMinTree880_t0_b1_c366 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 4 klMinTree880_t0_b1_c366 = true := rfl

private theorem chk_klMinTree880_t0_b1_c367 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 733 klMinTree880_t0_b1_c367 = true := rfl

private theorem chk_klMinTree880_t0_b1_c368 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1462 klMinTree880_t0_b1_c368 = true := rfl

private theorem chk_klMinTree880_t0_b1_n369 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 4 klMinTree880_t0_b1_n369 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c366 chk_klMinTree880_t0_b1_c367 chk_klMinTree880_t0_b1_c368

private theorem chk_klMinTree880_t0_b1_c370 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 247 klMinTree880_t0_b1_c370 = true := rfl

private theorem chk_klMinTree880_t0_b1_c371 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 976 klMinTree880_t0_b1_c371 = true := rfl

private theorem chk_klMinTree880_t0_b1_c372 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1705 klMinTree880_t0_b1_c372 = true := rfl

private theorem chk_klMinTree880_t0_b1_n373 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 247 klMinTree880_t0_b1_n373 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c370 chk_klMinTree880_t0_b1_c371 chk_klMinTree880_t0_b1_c372

private theorem chk_klMinTree880_t0_b1_c374 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 490 klMinTree880_t0_b1_c374 = true := rfl

private theorem chk_klMinTree880_t0_b1_c375 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1219 klMinTree880_t0_b1_c375 = true := rfl

private theorem chk_klMinTree880_t0_b1_c376 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1948 klMinTree880_t0_b1_c376 = true := rfl

private theorem chk_klMinTree880_t0_b1_n377 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 490 klMinTree880_t0_b1_n377 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c374 chk_klMinTree880_t0_b1_c375 chk_klMinTree880_t0_b1_c376

private theorem chk_klMinTree880_t0_b1_n378 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 4 klMinTree880_t0_b1_n378 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n369 chk_klMinTree880_t0_b1_n373 chk_klMinTree880_t0_b1_n377

private theorem chk_klMinTree880_t0_b1_c379 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 85 klMinTree880_t0_b1_c379 = true := rfl

private theorem chk_klMinTree880_t0_b1_c380 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 814 klMinTree880_t0_b1_c380 = true := rfl

private theorem chk_klMinTree880_t0_b1_c381 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1543 klMinTree880_t0_b1_c381 = true := rfl

private theorem chk_klMinTree880_t0_b1_n382 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 85 klMinTree880_t0_b1_n382 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c379 chk_klMinTree880_t0_b1_c380 chk_klMinTree880_t0_b1_c381

private theorem chk_klMinTree880_t0_b1_c383 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 328 klMinTree880_t0_b1_c383 = true := rfl

private theorem chk_klMinTree880_t0_b1_c384 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1057 klMinTree880_t0_b1_c384 = true := rfl

private theorem chk_klMinTree880_t0_b1_c385 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1786 klMinTree880_t0_b1_c385 = true := rfl

private theorem chk_klMinTree880_t0_b1_n386 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 328 klMinTree880_t0_b1_n386 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c383 chk_klMinTree880_t0_b1_c384 chk_klMinTree880_t0_b1_c385

private theorem chk_klMinTree880_t0_b1_c387 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 571 klMinTree880_t0_b1_c387 = true := rfl

private theorem chk_klMinTree880_t0_b1_c388 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1300 klMinTree880_t0_b1_c388 = true := rfl

private theorem chk_klMinTree880_t0_b1_c389 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2029 klMinTree880_t0_b1_c389 = true := rfl

private theorem chk_klMinTree880_t0_b1_n390 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 571 klMinTree880_t0_b1_n390 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c387 chk_klMinTree880_t0_b1_c388 chk_klMinTree880_t0_b1_c389

private theorem chk_klMinTree880_t0_b1_n391 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 85 klMinTree880_t0_b1_n391 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n382 chk_klMinTree880_t0_b1_n386 chk_klMinTree880_t0_b1_n390

private theorem chk_klMinTree880_t0_b1_c392 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 166 klMinTree880_t0_b1_c392 = true := rfl

private theorem chk_klMinTree880_t0_b1_c393 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 895 klMinTree880_t0_b1_c393 = true := rfl

private theorem chk_klMinTree880_t0_b1_c394 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1624 klMinTree880_t0_b1_c394 = true := rfl

private theorem chk_klMinTree880_t0_b1_n395 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 166 klMinTree880_t0_b1_n395 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c392 chk_klMinTree880_t0_b1_c393 chk_klMinTree880_t0_b1_c394

private theorem chk_klMinTree880_t0_b1_c396 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 409 klMinTree880_t0_b1_c396 = true := rfl

private theorem chk_klMinTree880_t0_b1_c397 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1138 klMinTree880_t0_b1_c397 = true := rfl

private theorem chk_klMinTree880_t0_b1_c398 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1867 klMinTree880_t0_b1_c398 = true := rfl

private theorem chk_klMinTree880_t0_b1_n399 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 409 klMinTree880_t0_b1_n399 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c396 chk_klMinTree880_t0_b1_c397 chk_klMinTree880_t0_b1_c398

private theorem chk_klMinTree880_t0_b1_c400 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 652 klMinTree880_t0_b1_c400 = true := rfl

private theorem chk_klMinTree880_t0_b1_c401 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1381 klMinTree880_t0_b1_c401 = true := rfl

private theorem chk_klMinTree880_t0_b1_c402 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2110 klMinTree880_t0_b1_c402 = true := rfl

private theorem chk_klMinTree880_t0_b1_n403 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 652 klMinTree880_t0_b1_n403 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c400 chk_klMinTree880_t0_b1_c401 chk_klMinTree880_t0_b1_c402

private theorem chk_klMinTree880_t0_b1_n404 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 166 klMinTree880_t0_b1_n404 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n395 chk_klMinTree880_t0_b1_n399 chk_klMinTree880_t0_b1_n403

private theorem chk_klMinTree880_t0_b1_n405 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 4 klMinTree880_t0_b1_n405 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n378 chk_klMinTree880_t0_b1_n391 chk_klMinTree880_t0_b1_n404

private theorem chk_klMinTree880_t0_b1_c406 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 31 klMinTree880_t0_b1_c406 = true := rfl

private theorem chk_klMinTree880_t0_b1_c407 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 760 klMinTree880_t0_b1_c407 = true := rfl

private theorem chk_klMinTree880_t0_b1_c408 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1489 klMinTree880_t0_b1_c408 = true := rfl

private theorem chk_klMinTree880_t0_b1_n409 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 31 klMinTree880_t0_b1_n409 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c406 chk_klMinTree880_t0_b1_c407 chk_klMinTree880_t0_b1_c408

private theorem chk_klMinTree880_t0_b1_c410 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 274 klMinTree880_t0_b1_c410 = true := rfl

private theorem chk_klMinTree880_t0_b1_c411 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1003 klMinTree880_t0_b1_c411 = true := rfl

private theorem chk_klMinTree880_t0_b1_c412 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1732 klMinTree880_t0_b1_c412 = true := rfl

private theorem chk_klMinTree880_t0_b1_n413 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 274 klMinTree880_t0_b1_n413 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c410 chk_klMinTree880_t0_b1_c411 chk_klMinTree880_t0_b1_c412

private theorem chk_klMinTree880_t0_b1_c414 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 517 klMinTree880_t0_b1_c414 = true := rfl

private theorem chk_klMinTree880_t0_b1_c415 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1246 klMinTree880_t0_b1_c415 = true := rfl

private theorem chk_klMinTree880_t0_b1_c416 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1975 klMinTree880_t0_b1_c416 = true := rfl

private theorem chk_klMinTree880_t0_b1_n417 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 517 klMinTree880_t0_b1_n417 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c414 chk_klMinTree880_t0_b1_c415 chk_klMinTree880_t0_b1_c416

private theorem chk_klMinTree880_t0_b1_n418 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 31 klMinTree880_t0_b1_n418 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n409 chk_klMinTree880_t0_b1_n413 chk_klMinTree880_t0_b1_n417

private theorem chk_klMinTree880_t0_b1_c419 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 112 klMinTree880_t0_b1_c419 = true := rfl

private theorem chk_klMinTree880_t0_b1_c420 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 841 klMinTree880_t0_b1_c420 = true := rfl

private theorem chk_klMinTree880_t0_b1_c421 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1570 klMinTree880_t0_b1_c421 = true := rfl

private theorem chk_klMinTree880_t0_b1_n422 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 112 klMinTree880_t0_b1_n422 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c419 chk_klMinTree880_t0_b1_c420 chk_klMinTree880_t0_b1_c421

private theorem chk_klMinTree880_t0_b1_c423 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 355 klMinTree880_t0_b1_c423 = true := rfl

private theorem chk_klMinTree880_t0_b1_c424 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1084 klMinTree880_t0_b1_c424 = true := rfl

private theorem chk_klMinTree880_t0_b1_c425 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1813 klMinTree880_t0_b1_c425 = true := rfl

private theorem chk_klMinTree880_t0_b1_n426 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 355 klMinTree880_t0_b1_n426 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c423 chk_klMinTree880_t0_b1_c424 chk_klMinTree880_t0_b1_c425

private theorem chk_klMinTree880_t0_b1_c427 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 598 klMinTree880_t0_b1_c427 = true := rfl

private theorem chk_klMinTree880_t0_b1_c428 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1327 klMinTree880_t0_b1_c428 = true := rfl

private theorem chk_klMinTree880_t0_b1_c429 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2056 klMinTree880_t0_b1_c429 = true := rfl

private theorem chk_klMinTree880_t0_b1_n430 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 598 klMinTree880_t0_b1_n430 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c427 chk_klMinTree880_t0_b1_c428 chk_klMinTree880_t0_b1_c429

private theorem chk_klMinTree880_t0_b1_n431 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 112 klMinTree880_t0_b1_n431 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n422 chk_klMinTree880_t0_b1_n426 chk_klMinTree880_t0_b1_n430

private theorem chk_klMinTree880_t0_b1_c432 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 193 klMinTree880_t0_b1_c432 = true := rfl

private theorem chk_klMinTree880_t0_b1_c433 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 922 klMinTree880_t0_b1_c433 = true := rfl

private theorem chk_klMinTree880_t0_b1_c434 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1651 klMinTree880_t0_b1_c434 = true := rfl

private theorem chk_klMinTree880_t0_b1_n435 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 193 klMinTree880_t0_b1_n435 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c432 chk_klMinTree880_t0_b1_c433 chk_klMinTree880_t0_b1_c434

private theorem chk_klMinTree880_t0_b1_c436 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 436 klMinTree880_t0_b1_c436 = true := rfl

private theorem chk_klMinTree880_t0_b1_c437 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1165 klMinTree880_t0_b1_c437 = true := rfl

private theorem chk_klMinTree880_t0_b1_c438 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1894 klMinTree880_t0_b1_c438 = true := rfl

private theorem chk_klMinTree880_t0_b1_n439 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 436 klMinTree880_t0_b1_n439 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c436 chk_klMinTree880_t0_b1_c437 chk_klMinTree880_t0_b1_c438

private theorem chk_klMinTree880_t0_b1_c440 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 679 klMinTree880_t0_b1_c440 = true := rfl

private theorem chk_klMinTree880_t0_b1_c441 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1408 klMinTree880_t0_b1_c441 = true := rfl

private theorem chk_klMinTree880_t0_b1_c442 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2137 klMinTree880_t0_b1_c442 = true := rfl

private theorem chk_klMinTree880_t0_b1_n443 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 679 klMinTree880_t0_b1_n443 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c440 chk_klMinTree880_t0_b1_c441 chk_klMinTree880_t0_b1_c442

private theorem chk_klMinTree880_t0_b1_n444 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 193 klMinTree880_t0_b1_n444 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n435 chk_klMinTree880_t0_b1_n439 chk_klMinTree880_t0_b1_n443

private theorem chk_klMinTree880_t0_b1_n445 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 31 klMinTree880_t0_b1_n445 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n418 chk_klMinTree880_t0_b1_n431 chk_klMinTree880_t0_b1_n444

private theorem chk_klMinTree880_t0_b1_c446 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 58 klMinTree880_t0_b1_c446 = true := rfl

private theorem chk_klMinTree880_t0_b1_c447 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 787 klMinTree880_t0_b1_c447 = true := rfl

private theorem chk_klMinTree880_t0_b1_c448 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1516 klMinTree880_t0_b1_c448 = true := rfl

private theorem chk_klMinTree880_t0_b1_n449 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 58 klMinTree880_t0_b1_n449 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c446 chk_klMinTree880_t0_b1_c447 chk_klMinTree880_t0_b1_c448

private theorem chk_klMinTree880_t0_b1_c450 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 301 klMinTree880_t0_b1_c450 = true := rfl

private theorem chk_klMinTree880_t0_b1_c451 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1030 klMinTree880_t0_b1_c451 = true := rfl

private theorem chk_klMinTree880_t0_b1_c452 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1759 klMinTree880_t0_b1_c452 = true := rfl

private theorem chk_klMinTree880_t0_b1_n453 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 301 klMinTree880_t0_b1_n453 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c450 chk_klMinTree880_t0_b1_c451 chk_klMinTree880_t0_b1_c452

private theorem chk_klMinTree880_t0_b1_c454 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 544 klMinTree880_t0_b1_c454 = true := rfl

private theorem chk_klMinTree880_t0_b1_c455 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1273 klMinTree880_t0_b1_c455 = true := rfl

private theorem chk_klMinTree880_t0_b1_c456 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2002 klMinTree880_t0_b1_c456 = true := rfl

private theorem chk_klMinTree880_t0_b1_n457 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 544 klMinTree880_t0_b1_n457 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c454 chk_klMinTree880_t0_b1_c455 chk_klMinTree880_t0_b1_c456

private theorem chk_klMinTree880_t0_b1_n458 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 58 klMinTree880_t0_b1_n458 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n449 chk_klMinTree880_t0_b1_n453 chk_klMinTree880_t0_b1_n457

private theorem chk_klMinTree880_t0_b1_c459 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 139 klMinTree880_t0_b1_c459 = true := rfl

private theorem chk_klMinTree880_t0_b1_c460 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 868 klMinTree880_t0_b1_c460 = true := rfl

private theorem chk_klMinTree880_t0_b1_c461 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1597 klMinTree880_t0_b1_c461 = true := rfl

private theorem chk_klMinTree880_t0_b1_n462 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 139 klMinTree880_t0_b1_n462 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c459 chk_klMinTree880_t0_b1_c460 chk_klMinTree880_t0_b1_c461

private theorem chk_klMinTree880_t0_b1_c463 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 382 klMinTree880_t0_b1_c463 = true := rfl

private theorem chk_klMinTree880_t0_b1_c464 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1111 klMinTree880_t0_b1_c464 = true := rfl

private theorem chk_klMinTree880_t0_b1_c465 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1840 klMinTree880_t0_b1_c465 = true := rfl

private theorem chk_klMinTree880_t0_b1_n466 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 382 klMinTree880_t0_b1_n466 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c463 chk_klMinTree880_t0_b1_c464 chk_klMinTree880_t0_b1_c465

private theorem chk_klMinTree880_t0_b1_c467 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 625 klMinTree880_t0_b1_c467 = true := rfl

private theorem chk_klMinTree880_t0_b1_c468 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1354 klMinTree880_t0_b1_c468 = true := rfl

private theorem chk_klMinTree880_t0_b1_c469 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2083 klMinTree880_t0_b1_c469 = true := rfl

private theorem chk_klMinTree880_t0_b1_n470 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 625 klMinTree880_t0_b1_n470 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c467 chk_klMinTree880_t0_b1_c468 chk_klMinTree880_t0_b1_c469

private theorem chk_klMinTree880_t0_b1_n471 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 139 klMinTree880_t0_b1_n471 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n462 chk_klMinTree880_t0_b1_n466 chk_klMinTree880_t0_b1_n470

private theorem chk_klMinTree880_t0_b1_c472 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 220 klMinTree880_t0_b1_c472 = true := rfl

private theorem chk_klMinTree880_t0_b1_c473 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 949 klMinTree880_t0_b1_c473 = true := rfl

private theorem chk_klMinTree880_t0_b1_c474 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1678 klMinTree880_t0_b1_c474 = true := rfl

private theorem chk_klMinTree880_t0_b1_n475 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 220 klMinTree880_t0_b1_n475 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c472 chk_klMinTree880_t0_b1_c473 chk_klMinTree880_t0_b1_c474

private theorem chk_klMinTree880_t0_b1_c476 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 463 klMinTree880_t0_b1_c476 = true := rfl

private theorem chk_klMinTree880_t0_b1_c477 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1192 klMinTree880_t0_b1_c477 = true := rfl

private theorem chk_klMinTree880_t0_b1_c478 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1921 klMinTree880_t0_b1_c478 = true := rfl

private theorem chk_klMinTree880_t0_b1_n479 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 463 klMinTree880_t0_b1_n479 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c476 chk_klMinTree880_t0_b1_c477 chk_klMinTree880_t0_b1_c478

private theorem chk_klMinTree880_t0_b1_c480 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 706 klMinTree880_t0_b1_c480 = true := rfl

private theorem chk_klMinTree880_t0_b1_c481 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1435 klMinTree880_t0_b1_c481 = true := rfl

private theorem chk_klMinTree880_t0_b1_c482 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2164 klMinTree880_t0_b1_c482 = true := rfl

private theorem chk_klMinTree880_t0_b1_n483 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 706 klMinTree880_t0_b1_n483 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c480 chk_klMinTree880_t0_b1_c481 chk_klMinTree880_t0_b1_c482

private theorem chk_klMinTree880_t0_b1_n484 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 220 klMinTree880_t0_b1_n484 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n475 chk_klMinTree880_t0_b1_n479 chk_klMinTree880_t0_b1_n483

private theorem chk_klMinTree880_t0_b1_n485 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 58 klMinTree880_t0_b1_n485 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n458 chk_klMinTree880_t0_b1_n471 chk_klMinTree880_t0_b1_n484

private theorem chk_klMinTree880_t0_p110 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 4 klMinTree880_t0_p110 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n405 chk_klMinTree880_t0_b1_n445 chk_klMinTree880_t0_b1_n485

private theorem chk_klMinTree880_t0_b1_c486 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 13 klMinTree880_t0_b1_c486 = true := rfl

private theorem chk_klMinTree880_t0_b1_c487 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 742 klMinTree880_t0_b1_c487 = true := rfl

private theorem chk_klMinTree880_t0_b1_c488 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1471 klMinTree880_t0_b1_c488 = true := rfl

private theorem chk_klMinTree880_t0_b1_n489 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 13 klMinTree880_t0_b1_n489 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c486 chk_klMinTree880_t0_b1_c487 chk_klMinTree880_t0_b1_c488

private theorem chk_klMinTree880_t0_b1_c490 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 256 klMinTree880_t0_b1_c490 = true := rfl

private theorem chk_klMinTree880_t0_b1_c491 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 985 klMinTree880_t0_b1_c491 = true := rfl

private theorem chk_klMinTree880_t0_b1_c492 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1714 klMinTree880_t0_b1_c492 = true := rfl

private theorem chk_klMinTree880_t0_b1_n493 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 256 klMinTree880_t0_b1_n493 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c490 chk_klMinTree880_t0_b1_c491 chk_klMinTree880_t0_b1_c492

private theorem chk_klMinTree880_t0_b1_c494 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 499 klMinTree880_t0_b1_c494 = true := rfl

private theorem chk_klMinTree880_t0_b1_c495 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1228 klMinTree880_t0_b1_c495 = true := rfl

private theorem chk_klMinTree880_t0_b1_c496 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1957 klMinTree880_t0_b1_c496 = true := rfl

private theorem chk_klMinTree880_t0_b1_n497 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 499 klMinTree880_t0_b1_n497 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c494 chk_klMinTree880_t0_b1_c495 chk_klMinTree880_t0_b1_c496

private theorem chk_klMinTree880_t0_b1_n498 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 13 klMinTree880_t0_b1_n498 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n489 chk_klMinTree880_t0_b1_n493 chk_klMinTree880_t0_b1_n497

private theorem chk_klMinTree880_t0_b1_c499 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 94 klMinTree880_t0_b1_c499 = true := rfl

private theorem chk_klMinTree880_t0_b1_c500 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 823 klMinTree880_t0_b1_c500 = true := rfl

private theorem chk_klMinTree880_t0_b1_c501 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1552 klMinTree880_t0_b1_c501 = true := rfl

private theorem chk_klMinTree880_t0_b1_n502 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 94 klMinTree880_t0_b1_n502 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c499 chk_klMinTree880_t0_b1_c500 chk_klMinTree880_t0_b1_c501

private theorem chk_klMinTree880_t0_b1_c503 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 337 klMinTree880_t0_b1_c503 = true := rfl

private theorem chk_klMinTree880_t0_b1_c504 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1066 klMinTree880_t0_b1_c504 = true := rfl

private theorem chk_klMinTree880_t0_b1_c505 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1795 klMinTree880_t0_b1_c505 = true := rfl

private theorem chk_klMinTree880_t0_b1_n506 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 337 klMinTree880_t0_b1_n506 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c503 chk_klMinTree880_t0_b1_c504 chk_klMinTree880_t0_b1_c505

private theorem chk_klMinTree880_t0_b1_c507 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 580 klMinTree880_t0_b1_c507 = true := rfl

private theorem chk_klMinTree880_t0_b1_c508 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1309 klMinTree880_t0_b1_c508 = true := rfl

private theorem chk_klMinTree880_t0_b1_c509 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2038 klMinTree880_t0_b1_c509 = true := rfl

private theorem chk_klMinTree880_t0_b1_n510 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 580 klMinTree880_t0_b1_n510 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c507 chk_klMinTree880_t0_b1_c508 chk_klMinTree880_t0_b1_c509

private theorem chk_klMinTree880_t0_b1_n511 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 94 klMinTree880_t0_b1_n511 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n502 chk_klMinTree880_t0_b1_n506 chk_klMinTree880_t0_b1_n510

private theorem chk_klMinTree880_t0_b1_c512 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 175 klMinTree880_t0_b1_c512 = true := rfl

private theorem chk_klMinTree880_t0_b1_c513 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 2362 klMinTree880_t0_b1_c513 = true := rfl

private theorem chk_klMinTree880_t0_b1_c514 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 4549 klMinTree880_t0_b1_c514 = true := rfl

private theorem chk_klMinTree880_t0_b1_n515 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 175 klMinTree880_t0_b1_n515 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c512 chk_klMinTree880_t0_b1_c513 chk_klMinTree880_t0_b1_c514

private theorem chk_klMinTree880_t0_b1_c516 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 904 klMinTree880_t0_b1_c516 = true := rfl

private theorem chk_klMinTree880_t0_b1_c517 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1633 klMinTree880_t0_b1_c517 = true := rfl

private theorem chk_klMinTree880_t0_b1_n518 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 175 klMinTree880_t0_b1_n518 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n515 chk_klMinTree880_t0_b1_c516 chk_klMinTree880_t0_b1_c517

private theorem chk_klMinTree880_t0_b1_c519 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 418 klMinTree880_t0_b1_c519 = true := rfl

private theorem chk_klMinTree880_t0_b1_c520 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1147 klMinTree880_t0_b1_c520 = true := rfl

private theorem chk_klMinTree880_t0_b1_c521 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1876 klMinTree880_t0_b1_c521 = true := rfl

private theorem chk_klMinTree880_t0_b1_n522 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 418 klMinTree880_t0_b1_n522 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c519 chk_klMinTree880_t0_b1_c520 chk_klMinTree880_t0_b1_c521

private theorem chk_klMinTree880_t0_b1_c523 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 661 klMinTree880_t0_b1_c523 = true := rfl

private theorem chk_klMinTree880_t0_b1_c524 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1390 klMinTree880_t0_b1_c524 = true := rfl

private theorem chk_klMinTree880_t0_b1_c525 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2119 klMinTree880_t0_b1_c525 = true := rfl

private theorem chk_klMinTree880_t0_b1_n526 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 661 klMinTree880_t0_b1_n526 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c523 chk_klMinTree880_t0_b1_c524 chk_klMinTree880_t0_b1_c525

private theorem chk_klMinTree880_t0_b1_n527 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 175 klMinTree880_t0_b1_n527 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n518 chk_klMinTree880_t0_b1_n522 chk_klMinTree880_t0_b1_n526

private theorem chk_klMinTree880_t0_b1_n528 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 13 klMinTree880_t0_b1_n528 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n498 chk_klMinTree880_t0_b1_n511 chk_klMinTree880_t0_b1_n527

private theorem chk_klMinTree880_t0_b1_c529 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 40 klMinTree880_t0_b1_c529 = true := rfl

private theorem chk_klMinTree880_t0_b1_c530 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 769 klMinTree880_t0_b1_c530 = true := rfl

private theorem chk_klMinTree880_t0_b1_c531 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1498 klMinTree880_t0_b1_c531 = true := rfl

private theorem chk_klMinTree880_t0_b1_n532 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 40 klMinTree880_t0_b1_n532 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c529 chk_klMinTree880_t0_b1_c530 chk_klMinTree880_t0_b1_c531

private theorem chk_klMinTree880_t0_b1_c533 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 283 klMinTree880_t0_b1_c533 = true := rfl

private theorem chk_klMinTree880_t0_b1_c534 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1012 klMinTree880_t0_b1_c534 = true := rfl

private theorem chk_klMinTree880_t0_b1_c535 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1741 klMinTree880_t0_b1_c535 = true := rfl

private theorem chk_klMinTree880_t0_b1_n536 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 283 klMinTree880_t0_b1_n536 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c533 chk_klMinTree880_t0_b1_c534 chk_klMinTree880_t0_b1_c535

private theorem chk_klMinTree880_t0_b1_c537 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 526 klMinTree880_t0_b1_c537 = true := rfl

private theorem chk_klMinTree880_t0_b1_c538 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1255 klMinTree880_t0_b1_c538 = true := rfl

private theorem chk_klMinTree880_t0_b1_c539 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1984 klMinTree880_t0_b1_c539 = true := rfl

private theorem chk_klMinTree880_t0_b1_n540 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 526 klMinTree880_t0_b1_n540 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c537 chk_klMinTree880_t0_b1_c538 chk_klMinTree880_t0_b1_c539

private theorem chk_klMinTree880_t0_b1_n541 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 40 klMinTree880_t0_b1_n541 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n532 chk_klMinTree880_t0_b1_n536 chk_klMinTree880_t0_b1_n540

private theorem chk_klMinTree880_t0_b1_c542 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 121 klMinTree880_t0_b1_c542 = true := rfl

private theorem chk_klMinTree880_t0_b1_c543 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 850 klMinTree880_t0_b1_c543 = true := rfl

private theorem chk_klMinTree880_t0_b1_c544 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 3037 klMinTree880_t0_b1_c544 = true := rfl

private theorem chk_klMinTree880_t0_b1_c545 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 5224 klMinTree880_t0_b1_c545 = true := rfl

private theorem chk_klMinTree880_t0_b1_n546 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 850 klMinTree880_t0_b1_n546 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c543 chk_klMinTree880_t0_b1_c544 chk_klMinTree880_t0_b1_c545

private theorem chk_klMinTree880_t0_b1_c547 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1579 klMinTree880_t0_b1_c547 = true := rfl

private theorem chk_klMinTree880_t0_b1_n548 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 121 klMinTree880_t0_b1_n548 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c542 chk_klMinTree880_t0_b1_n546 chk_klMinTree880_t0_b1_c547

private theorem chk_klMinTree880_t0_b1_c549 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 364 klMinTree880_t0_b1_c549 = true := rfl

private theorem chk_klMinTree880_t0_b1_c550 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1093 klMinTree880_t0_b1_c550 = true := rfl

private theorem chk_klMinTree880_t0_b1_c551 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1822 klMinTree880_t0_b1_c551 = true := rfl

private theorem chk_klMinTree880_t0_b1_n552 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 364 klMinTree880_t0_b1_n552 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c549 chk_klMinTree880_t0_b1_c550 chk_klMinTree880_t0_b1_c551

private theorem chk_klMinTree880_t0_b1_c553 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 607 klMinTree880_t0_b1_c553 = true := rfl

private theorem chk_klMinTree880_t0_b1_c554 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1336 klMinTree880_t0_b1_c554 = true := rfl

private theorem chk_klMinTree880_t0_b1_c555 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2065 klMinTree880_t0_b1_c555 = true := rfl

private theorem chk_klMinTree880_t0_b1_n556 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 607 klMinTree880_t0_b1_n556 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c553 chk_klMinTree880_t0_b1_c554 chk_klMinTree880_t0_b1_c555

private theorem chk_klMinTree880_t0_b1_n557 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 121 klMinTree880_t0_b1_n557 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n548 chk_klMinTree880_t0_b1_n552 chk_klMinTree880_t0_b1_n556

private theorem chk_klMinTree880_t0_b1_c558 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 202 klMinTree880_t0_b1_c558 = true := rfl

private theorem chk_klMinTree880_t0_b1_c559 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 931 klMinTree880_t0_b1_c559 = true := rfl

private theorem chk_klMinTree880_t0_b1_c560 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1660 klMinTree880_t0_b1_c560 = true := rfl

private theorem chk_klMinTree880_t0_b1_n561 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 202 klMinTree880_t0_b1_n561 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c558 chk_klMinTree880_t0_b1_c559 chk_klMinTree880_t0_b1_c560

private theorem chk_klMinTree880_t0_b1_c562 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 445 klMinTree880_t0_b1_c562 = true := rfl

private theorem chk_klMinTree880_t0_b1_c563 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1174 klMinTree880_t0_b1_c563 = true := rfl

private theorem chk_klMinTree880_t0_b1_c564 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1903 klMinTree880_t0_b1_c564 = true := rfl

private theorem chk_klMinTree880_t0_b1_n565 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 445 klMinTree880_t0_b1_n565 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c562 chk_klMinTree880_t0_b1_c563 chk_klMinTree880_t0_b1_c564

private theorem chk_klMinTree880_t0_b1_c566 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 688 klMinTree880_t0_b1_c566 = true := rfl

private theorem chk_klMinTree880_t0_b1_c567 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1417 klMinTree880_t0_b1_c567 = true := rfl

private theorem chk_klMinTree880_t0_b1_c568 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2146 klMinTree880_t0_b1_c568 = true := rfl

private theorem chk_klMinTree880_t0_b1_n569 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 688 klMinTree880_t0_b1_n569 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c566 chk_klMinTree880_t0_b1_c567 chk_klMinTree880_t0_b1_c568

private theorem chk_klMinTree880_t0_b1_n570 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 202 klMinTree880_t0_b1_n570 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n561 chk_klMinTree880_t0_b1_n565 chk_klMinTree880_t0_b1_n569

private theorem chk_klMinTree880_t0_b1_n571 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 40 klMinTree880_t0_b1_n571 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n541 chk_klMinTree880_t0_b1_n557 chk_klMinTree880_t0_b1_n570

private theorem chk_klMinTree880_t0_b1_c572 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 67 klMinTree880_t0_b1_c572 = true := rfl

private theorem chk_klMinTree880_t0_b1_c573 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 796 klMinTree880_t0_b1_c573 = true := rfl

private theorem chk_klMinTree880_t0_b1_c574 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1525 klMinTree880_t0_b1_c574 = true := rfl

private theorem chk_klMinTree880_t0_b1_n575 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 67 klMinTree880_t0_b1_n575 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c572 chk_klMinTree880_t0_b1_c573 chk_klMinTree880_t0_b1_c574

private theorem chk_klMinTree880_t0_b1_c576 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 310 klMinTree880_t0_b1_c576 = true := rfl

private theorem chk_klMinTree880_t0_b1_c577 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1039 klMinTree880_t0_b1_c577 = true := rfl

private theorem chk_klMinTree880_t0_b1_c578 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1768 klMinTree880_t0_b1_c578 = true := rfl

private theorem chk_klMinTree880_t0_b1_n579 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 310 klMinTree880_t0_b1_n579 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c576 chk_klMinTree880_t0_b1_c577 chk_klMinTree880_t0_b1_c578

private theorem chk_klMinTree880_t0_b1_c580 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 553 klMinTree880_t0_b1_c580 = true := rfl

private theorem chk_klMinTree880_t0_b1_c581 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1282 klMinTree880_t0_b1_c581 = true := rfl

private theorem chk_klMinTree880_t0_b1_c582 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2011 klMinTree880_t0_b1_c582 = true := rfl

private theorem chk_klMinTree880_t0_b1_n583 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 553 klMinTree880_t0_b1_n583 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c580 chk_klMinTree880_t0_b1_c581 chk_klMinTree880_t0_b1_c582

private theorem chk_klMinTree880_t0_b1_n584 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 67 klMinTree880_t0_b1_n584 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n575 chk_klMinTree880_t0_b1_n579 chk_klMinTree880_t0_b1_n583

private theorem chk_klMinTree880_t0_b1_c585 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 148 klMinTree880_t0_b1_c585 = true := rfl

private theorem chk_klMinTree880_t0_b1_c586 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 877 klMinTree880_t0_b1_c586 = true := rfl

private theorem chk_klMinTree880_t0_b1_c587 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1606 klMinTree880_t0_b1_c587 = true := rfl

private theorem chk_klMinTree880_t0_b1_n588 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 148 klMinTree880_t0_b1_n588 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c585 chk_klMinTree880_t0_b1_c586 chk_klMinTree880_t0_b1_c587

private theorem chk_klMinTree880_t0_b1_c589 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 391 klMinTree880_t0_b1_c589 = true := rfl

private theorem chk_klMinTree880_t0_b1_c590 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1120 klMinTree880_t0_b1_c590 = true := rfl

private theorem chk_klMinTree880_t0_b1_c591 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1849 klMinTree880_t0_b1_c591 = true := rfl

private theorem chk_klMinTree880_t0_b1_n592 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 391 klMinTree880_t0_b1_n592 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c589 chk_klMinTree880_t0_b1_c590 chk_klMinTree880_t0_b1_c591

private theorem chk_klMinTree880_t0_b1_c593 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 634 klMinTree880_t0_b1_c593 = true := rfl

private theorem chk_klMinTree880_t0_b1_c594 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1363 klMinTree880_t0_b1_c594 = true := rfl

private theorem chk_klMinTree880_t0_b1_c595 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2092 klMinTree880_t0_b1_c595 = true := rfl

private theorem chk_klMinTree880_t0_b1_n596 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 634 klMinTree880_t0_b1_n596 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c593 chk_klMinTree880_t0_b1_c594 chk_klMinTree880_t0_b1_c595

private theorem chk_klMinTree880_t0_b1_n597 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 148 klMinTree880_t0_b1_n597 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n588 chk_klMinTree880_t0_b1_n592 chk_klMinTree880_t0_b1_n596

private theorem chk_klMinTree880_t0_b1_c598 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 229 klMinTree880_t0_b1_c598 = true := rfl

private theorem chk_klMinTree880_t0_b1_c599 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 958 klMinTree880_t0_b1_c599 = true := rfl

private theorem chk_klMinTree880_t0_b1_c600 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1687 klMinTree880_t0_b1_c600 = true := rfl

private theorem chk_klMinTree880_t0_b1_n601 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 229 klMinTree880_t0_b1_n601 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c598 chk_klMinTree880_t0_b1_c599 chk_klMinTree880_t0_b1_c600

private theorem chk_klMinTree880_t0_b1_c602 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 472 klMinTree880_t0_b1_c602 = true := rfl

private theorem chk_klMinTree880_t0_b1_c603 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1201 klMinTree880_t0_b1_c603 = true := rfl

private theorem chk_klMinTree880_t0_b1_c604 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1930 klMinTree880_t0_b1_c604 = true := rfl

private theorem chk_klMinTree880_t0_b1_n605 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 472 klMinTree880_t0_b1_n605 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c602 chk_klMinTree880_t0_b1_c603 chk_klMinTree880_t0_b1_c604

private theorem chk_klMinTree880_t0_b1_c606 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 715 klMinTree880_t0_b1_c606 = true := rfl

private theorem chk_klMinTree880_t0_b1_c607 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1444 klMinTree880_t0_b1_c607 = true := rfl

private theorem chk_klMinTree880_t0_b1_c608 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2173 klMinTree880_t0_b1_c608 = true := rfl

private theorem chk_klMinTree880_t0_b1_n609 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 715 klMinTree880_t0_b1_n609 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c606 chk_klMinTree880_t0_b1_c607 chk_klMinTree880_t0_b1_c608

private theorem chk_klMinTree880_t0_b1_n610 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 229 klMinTree880_t0_b1_n610 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n601 chk_klMinTree880_t0_b1_n605 chk_klMinTree880_t0_b1_n609

private theorem chk_klMinTree880_t0_b1_n611 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 67 klMinTree880_t0_b1_n611 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n584 chk_klMinTree880_t0_b1_n597 chk_klMinTree880_t0_b1_n610

private theorem chk_klMinTree880_t0_p111 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 13 klMinTree880_t0_p111 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n528 chk_klMinTree880_t0_b1_n571 chk_klMinTree880_t0_b1_n611

/-- Verified `klMinCheckSub0` certificate shard `ZeroG` (`58,482` leaves). -/
theorem klMinTree880_checkZeroG :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 4 klMinTree880_t0_p110 = true ∧
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 13 klMinTree880_t0_p111 = true :=
  ⟨chk_klMinTree880_t0_p110, chk_klMinTree880_t0_p111⟩

end
