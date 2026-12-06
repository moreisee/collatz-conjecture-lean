module

public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightySevenFiveTreeZero
public import Collatz.KrasikovLagariasEightySevenFiveTreeTwo

/-!
# Krasikov–Lagarias `γ = 7/8` (`0.875`) Check Shard `TwoC`

Kernel-verified `klMinCheckSub2` leaf-inequality shard covering `4` depth-3 subtrees
(`p022`, `p100`, `p101`, `p102`; `69,850` leaves) of `klMinTree875_t2`.
-/

@[expose] public section

private theorem chk_klMinTree875_t2_c369 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 24 klMinTree875_t2_c369 = true := rfl

private theorem chk_klMinTree875_t2_c370 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 267 klMinTree875_t2_c370 = true := rfl

private theorem chk_klMinTree875_t2_c371 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 510 klMinTree875_t2_c371 = true := rfl

private theorem chk_klMinTree875_t2_n372 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 24 klMinTree875_t2_n372 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c369 chk_klMinTree875_t2_c370 chk_klMinTree875_t2_c371

private theorem chk_klMinTree875_t2_c373 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 105 klMinTree875_t2_c373 = true := rfl

private theorem chk_klMinTree875_t2_c374 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 348 klMinTree875_t2_c374 = true := rfl

private theorem chk_klMinTree875_t2_c375 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 591 klMinTree875_t2_c375 = true := rfl

private theorem chk_klMinTree875_t2_n376 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 105 klMinTree875_t2_n376 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c373 chk_klMinTree875_t2_c374 chk_klMinTree875_t2_c375

private theorem chk_klMinTree875_t2_c377 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 186 klMinTree875_t2_c377 = true := rfl

private theorem chk_klMinTree875_t2_c378 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 429 klMinTree875_t2_c378 = true := rfl

private theorem chk_klMinTree875_t2_c379 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 672 klMinTree875_t2_c379 = true := rfl

private theorem chk_klMinTree875_t2_n380 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 186 klMinTree875_t2_n380 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c377 chk_klMinTree875_t2_c378 chk_klMinTree875_t2_c379

private theorem chk_klMinTree875_t2_n381 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 24 klMinTree875_t2_n381 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n372 chk_klMinTree875_t2_n376 chk_klMinTree875_t2_n380

private theorem chk_klMinTree875_t2_c382 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 51 klMinTree875_t2_c382 = true := rfl

private theorem chk_klMinTree875_t2_c383 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 294 klMinTree875_t2_c383 = true := rfl

private theorem chk_klMinTree875_t2_c384 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 537 klMinTree875_t2_c384 = true := rfl

private theorem chk_klMinTree875_t2_n385 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 51 klMinTree875_t2_n385 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c382 chk_klMinTree875_t2_c383 chk_klMinTree875_t2_c384

private theorem chk_klMinTree875_t2_c386 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 132 klMinTree875_t2_c386 = true := rfl

private theorem chk_klMinTree875_t2_c387 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 375 klMinTree875_t2_c387 = true := rfl

private theorem chk_klMinTree875_t2_c388 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 618 klMinTree875_t2_c388 = true := rfl

private theorem chk_klMinTree875_t2_c389 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1347 klMinTree875_t2_c389 = true := rfl

private theorem chk_klMinTree875_t2_c390 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2076 klMinTree875_t2_c390 = true := rfl

private theorem chk_klMinTree875_t2_n391 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 618 klMinTree875_t2_n391 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c388 chk_klMinTree875_t2_c389 chk_klMinTree875_t2_c390

private theorem chk_klMinTree875_t2_n392 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 132 klMinTree875_t2_n392 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c386 chk_klMinTree875_t2_c387 chk_klMinTree875_t2_n391

private theorem chk_klMinTree875_t2_c393 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 213 klMinTree875_t2_c393 = true := rfl

private theorem chk_klMinTree875_t2_c394 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 456 klMinTree875_t2_c394 = true := rfl

private theorem chk_klMinTree875_t2_c395 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 699 klMinTree875_t2_c395 = true := rfl

private theorem chk_klMinTree875_t2_n396 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 213 klMinTree875_t2_n396 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c393 chk_klMinTree875_t2_c394 chk_klMinTree875_t2_c395

private theorem chk_klMinTree875_t2_n397 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 51 klMinTree875_t2_n397 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n385 chk_klMinTree875_t2_n392 chk_klMinTree875_t2_n396

private theorem chk_klMinTree875_t2_c398 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 78 klMinTree875_t2_c398 = true := rfl

private theorem chk_klMinTree875_t2_c399 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 321 klMinTree875_t2_c399 = true := rfl

private theorem chk_klMinTree875_t2_c400 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 564 klMinTree875_t2_c400 = true := rfl

private theorem chk_klMinTree875_t2_n401 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 78 klMinTree875_t2_n401 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c398 chk_klMinTree875_t2_c399 chk_klMinTree875_t2_c400

private theorem chk_klMinTree875_t2_c402 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 159 klMinTree875_t2_c402 = true := rfl

private theorem chk_klMinTree875_t2_c403 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 402 klMinTree875_t2_c403 = true := rfl

private theorem chk_klMinTree875_t2_c404 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 645 klMinTree875_t2_c404 = true := rfl

private theorem chk_klMinTree875_t2_n405 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 159 klMinTree875_t2_n405 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c402 chk_klMinTree875_t2_c403 chk_klMinTree875_t2_c404

private theorem chk_klMinTree875_t2_c406 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 240 klMinTree875_t2_c406 = true := rfl

private theorem chk_klMinTree875_t2_c407 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 483 klMinTree875_t2_c407 = true := rfl

private theorem chk_klMinTree875_t2_c408 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 726 klMinTree875_t2_c408 = true := rfl

private theorem chk_klMinTree875_t2_n409 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 240 klMinTree875_t2_n409 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c406 chk_klMinTree875_t2_c407 chk_klMinTree875_t2_c408

private theorem chk_klMinTree875_t2_n410 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 78 klMinTree875_t2_n410 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n401 chk_klMinTree875_t2_n405 chk_klMinTree875_t2_n409

private theorem chk_klMinTree875_t2_p022 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 24 klMinTree875_t2_p022 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n381 chk_klMinTree875_t2_n397 chk_klMinTree875_t2_n410

private theorem chk_klMinTree875_t2_c411 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1 klMinTree875_t2_c411 = true := rfl

private theorem chk_klMinTree875_t2_c412 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 730 klMinTree875_t2_c412 = true := rfl

private theorem chk_klMinTree875_t2_c413 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1459 klMinTree875_t2_c413 = true := rfl

private theorem chk_klMinTree875_t2_n414 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 1 klMinTree875_t2_n414 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c411 chk_klMinTree875_t2_c412 chk_klMinTree875_t2_c413

private theorem chk_klMinTree875_t2_c415 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 244 klMinTree875_t2_c415 = true := rfl

private theorem chk_klMinTree875_t2_c416 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 487 klMinTree875_t2_c416 = true := rfl

private theorem chk_klMinTree875_t2_n417 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 1 klMinTree875_t2_n417 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n414 chk_klMinTree875_t2_c415 chk_klMinTree875_t2_c416

private theorem chk_klMinTree875_t2_c418 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 82 klMinTree875_t2_c418 = true := rfl

private theorem chk_klMinTree875_t2_c419 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 325 klMinTree875_t2_c419 = true := rfl

private theorem chk_klMinTree875_t2_c420 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 568 klMinTree875_t2_c420 = true := rfl

private theorem chk_klMinTree875_t2_c421 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1297 klMinTree875_t2_c421 = true := rfl

private theorem chk_klMinTree875_t2_c422 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2026 klMinTree875_t2_c422 = true := rfl

private theorem chk_klMinTree875_t2_n423 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 568 klMinTree875_t2_n423 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c420 chk_klMinTree875_t2_c421 chk_klMinTree875_t2_c422

private theorem chk_klMinTree875_t2_n424 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 82 klMinTree875_t2_n424 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c418 chk_klMinTree875_t2_c419 chk_klMinTree875_t2_n423

private theorem chk_klMinTree875_t2_c425 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 163 klMinTree875_t2_c425 = true := rfl

private theorem chk_klMinTree875_t2_c426 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 406 klMinTree875_t2_c426 = true := rfl

private theorem chk_klMinTree875_t2_c427 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 649 klMinTree875_t2_c427 = true := rfl

private theorem chk_klMinTree875_t2_n428 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 163 klMinTree875_t2_n428 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c425 chk_klMinTree875_t2_c426 chk_klMinTree875_t2_c427

private theorem chk_klMinTree875_t2_n429 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 1 klMinTree875_t2_n429 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n417 chk_klMinTree875_t2_n424 chk_klMinTree875_t2_n428

private theorem chk_klMinTree875_t2_c430 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 28 klMinTree875_t2_c430 = true := rfl

private theorem chk_klMinTree875_t2_c431 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 757 klMinTree875_t2_c431 = true := rfl

private theorem chk_klMinTree875_t2_c432 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1486 klMinTree875_t2_c432 = true := rfl

private theorem chk_klMinTree875_t2_n433 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 28 klMinTree875_t2_n433 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c430 chk_klMinTree875_t2_c431 chk_klMinTree875_t2_c432

private theorem chk_klMinTree875_t2_c434 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 271 klMinTree875_t2_c434 = true := rfl

private theorem chk_klMinTree875_t2_c435 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 514 klMinTree875_t2_c435 = true := rfl

private theorem chk_klMinTree875_t2_c436 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1243 klMinTree875_t2_c436 = true := rfl

private theorem chk_klMinTree875_t2_c437 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1972 klMinTree875_t2_c437 = true := rfl

private theorem chk_klMinTree875_t2_n438 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 514 klMinTree875_t2_n438 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c435 chk_klMinTree875_t2_c436 chk_klMinTree875_t2_c437

private theorem chk_klMinTree875_t2_n439 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 28 klMinTree875_t2_n439 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n433 chk_klMinTree875_t2_c434 chk_klMinTree875_t2_n438

private theorem chk_klMinTree875_t2_c440 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 109 klMinTree875_t2_c440 = true := rfl

private theorem chk_klMinTree875_t2_c441 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 352 klMinTree875_t2_c441 = true := rfl

private theorem chk_klMinTree875_t2_c442 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 595 klMinTree875_t2_c442 = true := rfl

private theorem chk_klMinTree875_t2_c443 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1324 klMinTree875_t2_c443 = true := rfl

private theorem chk_klMinTree875_t2_c444 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2053 klMinTree875_t2_c444 = true := rfl

private theorem chk_klMinTree875_t2_n445 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 595 klMinTree875_t2_n445 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c442 chk_klMinTree875_t2_c443 chk_klMinTree875_t2_c444

private theorem chk_klMinTree875_t2_n446 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 109 klMinTree875_t2_n446 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c440 chk_klMinTree875_t2_c441 chk_klMinTree875_t2_n445

private theorem chk_klMinTree875_t2_c447 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 190 klMinTree875_t2_c447 = true := rfl

private theorem chk_klMinTree875_t2_c448 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 433 klMinTree875_t2_c448 = true := rfl

private theorem chk_klMinTree875_t2_c449 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 676 klMinTree875_t2_c449 = true := rfl

private theorem chk_klMinTree875_t2_c450 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1405 klMinTree875_t2_c450 = true := rfl

private theorem chk_klMinTree875_t2_c451 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2134 klMinTree875_t2_c451 = true := rfl

private theorem chk_klMinTree875_t2_n452 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 676 klMinTree875_t2_n452 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c449 chk_klMinTree875_t2_c450 chk_klMinTree875_t2_c451

private theorem chk_klMinTree875_t2_n453 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 190 klMinTree875_t2_n453 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c447 chk_klMinTree875_t2_c448 chk_klMinTree875_t2_n452

private theorem chk_klMinTree875_t2_n454 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 28 klMinTree875_t2_n454 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n439 chk_klMinTree875_t2_n446 chk_klMinTree875_t2_n453

private theorem chk_klMinTree875_t2_c455 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 55 klMinTree875_t2_c455 = true := rfl

private theorem chk_klMinTree875_t2_c456 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 298 klMinTree875_t2_c456 = true := rfl

private theorem chk_klMinTree875_t2_c457 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1027 klMinTree875_t2_c457 = true := rfl

private theorem chk_klMinTree875_t2_c458 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1756 klMinTree875_t2_c458 = true := rfl

private theorem chk_klMinTree875_t2_n459 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 298 klMinTree875_t2_n459 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c456 chk_klMinTree875_t2_c457 chk_klMinTree875_t2_c458

private theorem chk_klMinTree875_t2_c460 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 541 klMinTree875_t2_c460 = true := rfl

private theorem chk_klMinTree875_t2_n461 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 55 klMinTree875_t2_n461 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c455 chk_klMinTree875_t2_n459 chk_klMinTree875_t2_c460

private theorem chk_klMinTree875_t2_c462 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 136 klMinTree875_t2_c462 = true := rfl

private theorem chk_klMinTree875_t2_c463 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 379 klMinTree875_t2_c463 = true := rfl

private theorem chk_klMinTree875_t2_c464 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 622 klMinTree875_t2_c464 = true := rfl

private theorem chk_klMinTree875_t2_n465 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 136 klMinTree875_t2_n465 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c462 chk_klMinTree875_t2_c463 chk_klMinTree875_t2_c464

private theorem chk_klMinTree875_t2_c466 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 217 klMinTree875_t2_c466 = true := rfl

private theorem chk_klMinTree875_t2_c467 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 946 klMinTree875_t2_c467 = true := rfl

private theorem chk_klMinTree875_t2_c468 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1675 klMinTree875_t2_c468 = true := rfl

private theorem chk_klMinTree875_t2_n469 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 217 klMinTree875_t2_n469 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c466 chk_klMinTree875_t2_c467 chk_klMinTree875_t2_c468

private theorem chk_klMinTree875_t2_c470 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 460 klMinTree875_t2_c470 = true := rfl

private theorem chk_klMinTree875_t2_c471 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1189 klMinTree875_t2_c471 = true := rfl

private theorem chk_klMinTree875_t2_c472 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1918 klMinTree875_t2_c472 = true := rfl

private theorem chk_klMinTree875_t2_n473 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 460 klMinTree875_t2_n473 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c470 chk_klMinTree875_t2_c471 chk_klMinTree875_t2_c472

private theorem chk_klMinTree875_t2_c474 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 703 klMinTree875_t2_c474 = true := rfl

private theorem chk_klMinTree875_t2_n475 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 217 klMinTree875_t2_n475 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n469 chk_klMinTree875_t2_n473 chk_klMinTree875_t2_c474

private theorem chk_klMinTree875_t2_n476 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 55 klMinTree875_t2_n476 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n461 chk_klMinTree875_t2_n465 chk_klMinTree875_t2_n475

private theorem chk_klMinTree875_t2_p100 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 1 klMinTree875_t2_p100 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n429 chk_klMinTree875_t2_n454 chk_klMinTree875_t2_n476

private theorem chk_klMinTree875_t2_c477 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 10 klMinTree875_t2_c477 = true := rfl

private theorem chk_klMinTree875_t2_c478 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 253 klMinTree875_t2_c478 = true := rfl

private theorem chk_klMinTree875_t2_c479 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 496 klMinTree875_t2_c479 = true := rfl

private theorem chk_klMinTree875_t2_c480 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1225 klMinTree875_t2_c480 = true := rfl

private theorem chk_klMinTree875_t2_c481 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1954 klMinTree875_t2_c481 = true := rfl

private theorem chk_klMinTree875_t2_n482 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 496 klMinTree875_t2_n482 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c479 chk_klMinTree875_t2_c480 chk_klMinTree875_t2_c481

private theorem chk_klMinTree875_t2_n483 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 10 klMinTree875_t2_n483 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c477 chk_klMinTree875_t2_c478 chk_klMinTree875_t2_n482

private theorem chk_klMinTree875_t2_c484 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 91 klMinTree875_t2_c484 = true := rfl

private theorem chk_klMinTree875_t2_c485 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 820 klMinTree875_t2_c485 = true := rfl

private theorem chk_klMinTree875_t2_c486 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1549 klMinTree875_t2_c486 = true := rfl

private theorem chk_klMinTree875_t2_n487 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 91 klMinTree875_t2_n487 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c484 chk_klMinTree875_t2_c485 chk_klMinTree875_t2_c486

private theorem chk_klMinTree875_t2_c488 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 334 klMinTree875_t2_c488 = true := rfl

private theorem chk_klMinTree875_t2_c489 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 577 klMinTree875_t2_c489 = true := rfl

private theorem chk_klMinTree875_t2_n490 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 91 klMinTree875_t2_n490 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n487 chk_klMinTree875_t2_c488 chk_klMinTree875_t2_c489

private theorem chk_klMinTree875_t2_c491 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 172 klMinTree875_t2_c491 = true := rfl

private theorem chk_klMinTree875_t2_c492 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 901 klMinTree875_t2_c492 = true := rfl

private theorem chk_klMinTree875_t2_c493 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1630 klMinTree875_t2_c493 = true := rfl

private theorem chk_klMinTree875_t2_n494 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 172 klMinTree875_t2_n494 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c491 chk_klMinTree875_t2_c492 chk_klMinTree875_t2_c493

private theorem chk_klMinTree875_t2_c495 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 415 klMinTree875_t2_c495 = true := rfl

private theorem chk_klMinTree875_t2_c496 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 658 klMinTree875_t2_c496 = true := rfl

private theorem chk_klMinTree875_t2_n497 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 172 klMinTree875_t2_n497 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n494 chk_klMinTree875_t2_c495 chk_klMinTree875_t2_c496

private theorem chk_klMinTree875_t2_n498 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 10 klMinTree875_t2_n498 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n483 chk_klMinTree875_t2_n490 chk_klMinTree875_t2_n497

private theorem chk_klMinTree875_t2_c499 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 37 klMinTree875_t2_c499 = true := rfl

private theorem chk_klMinTree875_t2_c500 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 766 klMinTree875_t2_c500 = true := rfl

private theorem chk_klMinTree875_t2_c501 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1495 klMinTree875_t2_c501 = true := rfl

private theorem chk_klMinTree875_t2_n502 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 37 klMinTree875_t2_n502 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c499 chk_klMinTree875_t2_c500 chk_klMinTree875_t2_c501

private theorem chk_klMinTree875_t2_c503 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 280 klMinTree875_t2_c503 = true := rfl

private theorem chk_klMinTree875_t2_c504 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1009 klMinTree875_t2_c504 = true := rfl

private theorem chk_klMinTree875_t2_c505 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1738 klMinTree875_t2_c505 = true := rfl

private theorem chk_klMinTree875_t2_n506 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 280 klMinTree875_t2_n506 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c503 chk_klMinTree875_t2_c504 chk_klMinTree875_t2_c505

private theorem chk_klMinTree875_t2_c507 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 523 klMinTree875_t2_c507 = true := rfl

private theorem chk_klMinTree875_t2_n508 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 37 klMinTree875_t2_n508 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n502 chk_klMinTree875_t2_n506 chk_klMinTree875_t2_c507

private theorem chk_klMinTree875_t2_c509 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 118 klMinTree875_t2_c509 = true := rfl

private theorem chk_klMinTree875_t2_c510 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 847 klMinTree875_t2_c510 = true := rfl

private theorem chk_klMinTree875_t2_c511 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1576 klMinTree875_t2_c511 = true := rfl

private theorem chk_klMinTree875_t2_n512 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 118 klMinTree875_t2_n512 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c509 chk_klMinTree875_t2_c510 chk_klMinTree875_t2_c511

private theorem chk_klMinTree875_t2_c513 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 361 klMinTree875_t2_c513 = true := rfl

private theorem chk_klMinTree875_t2_c514 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 604 klMinTree875_t2_c514 = true := rfl

private theorem chk_klMinTree875_t2_n515 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 118 klMinTree875_t2_n515 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n512 chk_klMinTree875_t2_c513 chk_klMinTree875_t2_c514

private theorem chk_klMinTree875_t2_c516 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 199 klMinTree875_t2_c516 = true := rfl

private theorem chk_klMinTree875_t2_c517 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 928 klMinTree875_t2_c517 = true := rfl

private theorem chk_klMinTree875_t2_c518 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1657 klMinTree875_t2_c518 = true := rfl

private theorem chk_klMinTree875_t2_n519 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 199 klMinTree875_t2_n519 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c516 chk_klMinTree875_t2_c517 chk_klMinTree875_t2_c518

private theorem chk_klMinTree875_t2_c520 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 442 klMinTree875_t2_c520 = true := rfl

private theorem chk_klMinTree875_t2_c521 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 685 klMinTree875_t2_c521 = true := rfl

private theorem chk_klMinTree875_t2_n522 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 199 klMinTree875_t2_n522 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n519 chk_klMinTree875_t2_c520 chk_klMinTree875_t2_c521

private theorem chk_klMinTree875_t2_n523 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 37 klMinTree875_t2_n523 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n508 chk_klMinTree875_t2_n515 chk_klMinTree875_t2_n522

private theorem chk_klMinTree875_t2_c524 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 64 klMinTree875_t2_c524 = true := rfl

private theorem chk_klMinTree875_t2_c525 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 793 klMinTree875_t2_c525 = true := rfl

private theorem chk_klMinTree875_t2_c526 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1522 klMinTree875_t2_c526 = true := rfl

private theorem chk_klMinTree875_t2_n527 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 64 klMinTree875_t2_n527 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c524 chk_klMinTree875_t2_c525 chk_klMinTree875_t2_c526

private theorem chk_klMinTree875_t2_c528 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 307 klMinTree875_t2_c528 = true := rfl

private theorem chk_klMinTree875_t2_c529 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1036 klMinTree875_t2_c529 = true := rfl

private theorem chk_klMinTree875_t2_c530 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1765 klMinTree875_t2_c530 = true := rfl

private theorem chk_klMinTree875_t2_n531 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 307 klMinTree875_t2_n531 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c528 chk_klMinTree875_t2_c529 chk_klMinTree875_t2_c530

private theorem chk_klMinTree875_t2_c532 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 550 klMinTree875_t2_c532 = true := rfl

private theorem chk_klMinTree875_t2_c533 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1279 klMinTree875_t2_c533 = true := rfl

private theorem chk_klMinTree875_t2_c534 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2008 klMinTree875_t2_c534 = true := rfl

private theorem chk_klMinTree875_t2_n535 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 550 klMinTree875_t2_n535 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c532 chk_klMinTree875_t2_c533 chk_klMinTree875_t2_c534

private theorem chk_klMinTree875_t2_n536 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 64 klMinTree875_t2_n536 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n527 chk_klMinTree875_t2_n531 chk_klMinTree875_t2_n535

private theorem chk_klMinTree875_t2_c537 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 145 klMinTree875_t2_c537 = true := rfl

private theorem chk_klMinTree875_t2_c538 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 874 klMinTree875_t2_c538 = true := rfl

private theorem chk_klMinTree875_t2_c539 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1603 klMinTree875_t2_c539 = true := rfl

private theorem chk_klMinTree875_t2_n540 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 145 klMinTree875_t2_n540 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c537 chk_klMinTree875_t2_c538 chk_klMinTree875_t2_c539

private theorem chk_klMinTree875_t2_c541 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 388 klMinTree875_t2_c541 = true := rfl

private theorem chk_klMinTree875_t2_c542 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1117 klMinTree875_t2_c542 = true := rfl

private theorem chk_klMinTree875_t2_c543 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1846 klMinTree875_t2_c543 = true := rfl

private theorem chk_klMinTree875_t2_n544 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 388 klMinTree875_t2_n544 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c541 chk_klMinTree875_t2_c542 chk_klMinTree875_t2_c543

private theorem chk_klMinTree875_t2_c545 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 631 klMinTree875_t2_c545 = true := rfl

private theorem chk_klMinTree875_t2_c546 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1360 klMinTree875_t2_c546 = true := rfl

private theorem chk_klMinTree875_t2_c547 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2089 klMinTree875_t2_c547 = true := rfl

private theorem chk_klMinTree875_t2_n548 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 631 klMinTree875_t2_n548 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c545 chk_klMinTree875_t2_c546 chk_klMinTree875_t2_c547

private theorem chk_klMinTree875_t2_n549 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 145 klMinTree875_t2_n549 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n540 chk_klMinTree875_t2_n544 chk_klMinTree875_t2_n548

private theorem chk_klMinTree875_t2_c550 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 226 klMinTree875_t2_c550 = true := rfl

private theorem chk_klMinTree875_t2_c551 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 469 klMinTree875_t2_c551 = true := rfl

private theorem chk_klMinTree875_t2_c552 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1198 klMinTree875_t2_c552 = true := rfl

private theorem chk_klMinTree875_t2_c553 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1927 klMinTree875_t2_c553 = true := rfl

private theorem chk_klMinTree875_t2_n554 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 469 klMinTree875_t2_n554 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c551 chk_klMinTree875_t2_c552 chk_klMinTree875_t2_c553

private theorem chk_klMinTree875_t2_c555 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 712 klMinTree875_t2_c555 = true := rfl

private theorem chk_klMinTree875_t2_n556 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 226 klMinTree875_t2_n556 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c550 chk_klMinTree875_t2_n554 chk_klMinTree875_t2_c555

private theorem chk_klMinTree875_t2_n557 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 64 klMinTree875_t2_n557 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n536 chk_klMinTree875_t2_n549 chk_klMinTree875_t2_n556

private theorem chk_klMinTree875_t2_p101 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 10 klMinTree875_t2_p101 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n498 chk_klMinTree875_t2_n523 chk_klMinTree875_t2_n557

private theorem chk_klMinTree875_t2_c558 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 19 klMinTree875_t2_c558 = true := rfl

private theorem chk_klMinTree875_t2_c559 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 748 klMinTree875_t2_c559 = true := rfl

private theorem chk_klMinTree875_t2_c560 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1477 klMinTree875_t2_c560 = true := rfl

private theorem chk_klMinTree875_t2_n561 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 19 klMinTree875_t2_n561 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c558 chk_klMinTree875_t2_c559 chk_klMinTree875_t2_c560

private theorem chk_klMinTree875_t2_c562 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 262 klMinTree875_t2_c562 = true := rfl

private theorem chk_klMinTree875_t2_c563 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 991 klMinTree875_t2_c563 = true := rfl

private theorem chk_klMinTree875_t2_c564 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1720 klMinTree875_t2_c564 = true := rfl

private theorem chk_klMinTree875_t2_n565 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 262 klMinTree875_t2_n565 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c562 chk_klMinTree875_t2_c563 chk_klMinTree875_t2_c564

private theorem chk_klMinTree875_t2_c566 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 505 klMinTree875_t2_c566 = true := rfl

private theorem chk_klMinTree875_t2_c567 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1234 klMinTree875_t2_c567 = true := rfl

private theorem chk_klMinTree875_t2_c568 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1963 klMinTree875_t2_c568 = true := rfl

private theorem chk_klMinTree875_t2_n569 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 505 klMinTree875_t2_n569 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c566 chk_klMinTree875_t2_c567 chk_klMinTree875_t2_c568

private theorem chk_klMinTree875_t2_n570 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 19 klMinTree875_t2_n570 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n561 chk_klMinTree875_t2_n565 chk_klMinTree875_t2_n569

private theorem chk_klMinTree875_t2_c571 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 100 klMinTree875_t2_c571 = true := rfl

private theorem chk_klMinTree875_t2_c572 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 343 klMinTree875_t2_c572 = true := rfl

private theorem chk_klMinTree875_t2_c573 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 586 klMinTree875_t2_c573 = true := rfl

private theorem chk_klMinTree875_t2_n574 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 100 klMinTree875_t2_n574 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c571 chk_klMinTree875_t2_c572 chk_klMinTree875_t2_c573

private theorem chk_klMinTree875_t2_c575 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 181 klMinTree875_t2_c575 = true := rfl

private theorem chk_klMinTree875_t2_c576 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 424 klMinTree875_t2_c576 = true := rfl

private theorem chk_klMinTree875_t2_c577 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 667 klMinTree875_t2_c577 = true := rfl

private theorem chk_klMinTree875_t2_n578 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 181 klMinTree875_t2_n578 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c575 chk_klMinTree875_t2_c576 chk_klMinTree875_t2_c577

private theorem chk_klMinTree875_t2_n579 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 19 klMinTree875_t2_n579 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n570 chk_klMinTree875_t2_n574 chk_klMinTree875_t2_n578

private theorem chk_klMinTree875_t2_c580 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 46 klMinTree875_t2_c580 = true := rfl

private theorem chk_klMinTree875_t2_c581 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 775 klMinTree875_t2_c581 = true := rfl

private theorem chk_klMinTree875_t2_c582 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1504 klMinTree875_t2_c582 = true := rfl

private theorem chk_klMinTree875_t2_n583 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 46 klMinTree875_t2_n583 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c580 chk_klMinTree875_t2_c581 chk_klMinTree875_t2_c582

private theorem chk_klMinTree875_t2_c584 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 289 klMinTree875_t2_c584 = true := rfl

private theorem chk_klMinTree875_t2_c585 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 532 klMinTree875_t2_c585 = true := rfl

private theorem chk_klMinTree875_t2_n586 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 46 klMinTree875_t2_n586 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n583 chk_klMinTree875_t2_c584 chk_klMinTree875_t2_c585

private theorem chk_klMinTree875_t2_c587 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 127 klMinTree875_t2_c587 = true := rfl

private theorem chk_klMinTree875_t2_c588 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 856 klMinTree875_t2_c588 = true := rfl

private theorem chk_klMinTree875_t2_c589 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1585 klMinTree875_t2_c589 = true := rfl

private theorem chk_klMinTree875_t2_n590 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 127 klMinTree875_t2_n590 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c587 chk_klMinTree875_t2_c588 chk_klMinTree875_t2_c589

private theorem chk_klMinTree875_t2_c591 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 370 klMinTree875_t2_c591 = true := rfl

private theorem chk_klMinTree875_t2_c592 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 613 klMinTree875_t2_c592 = true := rfl

private theorem chk_klMinTree875_t2_n593 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 127 klMinTree875_t2_n593 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n590 chk_klMinTree875_t2_c591 chk_klMinTree875_t2_c592

private theorem chk_klMinTree875_t2_c594 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 208 klMinTree875_t2_c594 = true := rfl

private theorem chk_klMinTree875_t2_c595 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 451 klMinTree875_t2_c595 = true := rfl

private theorem chk_klMinTree875_t2_c596 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1180 klMinTree875_t2_c596 = true := rfl

private theorem chk_klMinTree875_t2_c597 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1909 klMinTree875_t2_c597 = true := rfl

private theorem chk_klMinTree875_t2_n598 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 451 klMinTree875_t2_n598 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c595 chk_klMinTree875_t2_c596 chk_klMinTree875_t2_c597

private theorem chk_klMinTree875_t2_c599 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 694 klMinTree875_t2_c599 = true := rfl

private theorem chk_klMinTree875_t2_n600 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 208 klMinTree875_t2_n600 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c594 chk_klMinTree875_t2_n598 chk_klMinTree875_t2_c599

private theorem chk_klMinTree875_t2_n601 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 46 klMinTree875_t2_n601 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n586 chk_klMinTree875_t2_n593 chk_klMinTree875_t2_n600

private theorem chk_klMinTree875_t2_c602 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 73 klMinTree875_t2_c602 = true := rfl

private theorem chk_klMinTree875_t2_c603 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 802 klMinTree875_t2_c603 = true := rfl

private theorem chk_klMinTree875_t2_c604 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1531 klMinTree875_t2_c604 = true := rfl

private theorem chk_klMinTree875_t2_n605 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 73 klMinTree875_t2_n605 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c602 chk_klMinTree875_t2_c603 chk_klMinTree875_t2_c604

private theorem chk_klMinTree875_t2_c606 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 316 klMinTree875_t2_c606 = true := rfl

private theorem chk_klMinTree875_t2_c607 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 559 klMinTree875_t2_c607 = true := rfl

private theorem chk_klMinTree875_t2_c608 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1288 klMinTree875_t2_c608 = true := rfl

private theorem chk_klMinTree875_t2_c609 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2017 klMinTree875_t2_c609 = true := rfl

private theorem chk_klMinTree875_t2_n610 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 559 klMinTree875_t2_n610 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c607 chk_klMinTree875_t2_c608 chk_klMinTree875_t2_c609

private theorem chk_klMinTree875_t2_n611 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 73 klMinTree875_t2_n611 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n605 chk_klMinTree875_t2_c606 chk_klMinTree875_t2_n610

private theorem chk_klMinTree875_t2_c612 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 154 klMinTree875_t2_c612 = true := rfl

private theorem chk_klMinTree875_t2_c613 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 883 klMinTree875_t2_c613 = true := rfl

private theorem chk_klMinTree875_t2_c614 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1612 klMinTree875_t2_c614 = true := rfl

private theorem chk_klMinTree875_t2_n615 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 154 klMinTree875_t2_n615 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c612 chk_klMinTree875_t2_c613 chk_klMinTree875_t2_c614

private theorem chk_klMinTree875_t2_c616 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 397 klMinTree875_t2_c616 = true := rfl

private theorem chk_klMinTree875_t2_c617 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1126 klMinTree875_t2_c617 = true := rfl

private theorem chk_klMinTree875_t2_c618 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1855 klMinTree875_t2_c618 = true := rfl

private theorem chk_klMinTree875_t2_n619 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 397 klMinTree875_t2_n619 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c616 chk_klMinTree875_t2_c617 chk_klMinTree875_t2_c618

private theorem chk_klMinTree875_t2_c620 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 640 klMinTree875_t2_c620 = true := rfl

private theorem chk_klMinTree875_t2_n621 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 154 klMinTree875_t2_n621 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n615 chk_klMinTree875_t2_n619 chk_klMinTree875_t2_c620

private theorem chk_klMinTree875_t2_c622 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 235 klMinTree875_t2_c622 = true := rfl

private theorem chk_klMinTree875_t2_c623 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 478 klMinTree875_t2_c623 = true := rfl

private theorem chk_klMinTree875_t2_c624 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 721 klMinTree875_t2_c624 = true := rfl

private theorem chk_klMinTree875_t2_n625 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 235 klMinTree875_t2_n625 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c622 chk_klMinTree875_t2_c623 chk_klMinTree875_t2_c624

private theorem chk_klMinTree875_t2_n626 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 73 klMinTree875_t2_n626 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n611 chk_klMinTree875_t2_n621 chk_klMinTree875_t2_n625

private theorem chk_klMinTree875_t2_p102 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 19 klMinTree875_t2_p102 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n579 chk_klMinTree875_t2_n601 chk_klMinTree875_t2_n626

/-- Verified `klMinCheckSub2` certificate shard `TwoC` (`69,850` leaves). -/
theorem klMinTree875_checkTwoC :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 24 klMinTree875_t2_p022 = true ∧
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 1 klMinTree875_t2_p100 = true ∧
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 10 klMinTree875_t2_p101 = true ∧
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 19 klMinTree875_t2_p102 = true :=
  ⟨chk_klMinTree875_t2_p022, chk_klMinTree875_t2_p100, chk_klMinTree875_t2_p101, chk_klMinTree875_t2_p102⟩

end
