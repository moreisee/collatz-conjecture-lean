module

public import Collatz.KrasikovLagariasDifferenceInequalitiesAndPiOneLowerBound
public import Collatz.KrasikovLagariasEightyFourHundredthsRecordPiOneBound
public import Collatz.KrasikovLagariasEightyFiveHundredthsBeyondRecordPiOneBound
public import Collatz.KrasikovLagariasK13TreeAndFirstThirdCert
public import Collatz.KrasikovLagariasK13SecondThirdCert

/-!
# Surpassing `0.852` -> `0.860`: Unconditional `π₁(x) ≥ c · x^{43/50}` via `K = 13` (`mod 3^13 = 1,594,323`)

Phase 22 Wave 4C — the capstone completion of the ternary `K = 13` (`531,441`-state) discrete-Mellin
certificate (`+0.020` above Krasikov–Lagarias `2003`'s `0.84` record, `+0.008` above Wave 3's
`0.852` certificate, pure `ℕ`/`ℚ` verification reusing `klFastCheck` and Waves 1–4B):

1. **§1 Subtree `2` Inequality Verification (`177,147` States, `i ∈ [354,294..531,440]`)**:
   - `klTree13_sub2_check` (`klFastCheck` across `klTree13_c6_486 .. klTree13_c6_728`).
2. **§2 Root Composition & Unconditional `γ = 43 / 50 = 0.860` Lower Bounds (`mod 1,594,323`)**:
   - `klTree13_check` combines `klTree13_sub0_check` (Wave 4A), `klTree13_sub1_check` (Wave 4B),
     and `klTree13_sub2_check`.
   - `piOne_lower_bound_eighty_six_hundredths_nat` (`∃ C > 0, ∀ X ≥ 1, X^43 ≤ C * (piOne X)^50`)
   - `piOne_lower_bound_eighty_six_hundredths_real` (`∃ c > 0, ∀ X ≥ 1, c * (X : ℝ)^(43/50) ≤ (piOne X : ℝ)`)
3. **§3 Master Capstone**:
   - `krasikov_lagarias_eighty_six_hundredths_master` bundling small-`x` convergence (`π₁(x) = x` for
     `x ≤ 100`) and the full verified ladder `0.81 -> 0.82 -> 0.84 -> 0.85 -> 0.852 -> 0.86`.
-/

@[expose] public section

/-!
## 1. Verified Inequality Check on Subtree `2` (`i ∈ [354,294..531,440]`, `177,147` States)
-/

section Subtree2Check

private theorem k13sub2_chk6_0 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 354294 klTree13_c6_486 = true := by rfl
private theorem k13sub2_chk6_1 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 355023 klTree13_c6_487 = true := by rfl
private theorem k13sub2_chk6_2 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 355752 klTree13_c6_488 = true := by rfl
private theorem k13sub2_chk6_3 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 356481 klTree13_c6_489 = true := by rfl
private theorem k13sub2_chk6_4 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 357210 klTree13_c6_490 = true := by rfl
private theorem k13sub2_chk6_5 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 357939 klTree13_c6_491 = true := by rfl
private theorem k13sub2_chk6_6 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 358668 klTree13_c6_492 = true := by rfl
private theorem k13sub2_chk6_7 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 359397 klTree13_c6_493 = true := by rfl
private theorem k13sub2_chk6_8 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 360126 klTree13_c6_494 = true := by rfl
private theorem k13sub2_chk6_9 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 360855 klTree13_c6_495 = true := by rfl
private theorem k13sub2_chk6_10 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 361584 klTree13_c6_496 = true := by rfl
private theorem k13sub2_chk6_11 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 362313 klTree13_c6_497 = true := by rfl
private theorem k13sub2_chk6_12 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 363042 klTree13_c6_498 = true := by rfl
private theorem k13sub2_chk6_13 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 363771 klTree13_c6_499 = true := by rfl
private theorem k13sub2_chk6_14 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 364500 klTree13_c6_500 = true := by rfl
private theorem k13sub2_chk6_15 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 365229 klTree13_c6_501 = true := by rfl
private theorem k13sub2_chk6_16 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 365958 klTree13_c6_502 = true := by rfl
private theorem k13sub2_chk6_17 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 366687 klTree13_c6_503 = true := by rfl
private theorem k13sub2_chk6_18 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 367416 klTree13_c6_504 = true := by rfl
private theorem k13sub2_chk6_19 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 368145 klTree13_c6_505 = true := by rfl
private theorem k13sub2_chk6_20 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 368874 klTree13_c6_506 = true := by rfl
private theorem k13sub2_chk6_21 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 369603 klTree13_c6_507 = true := by rfl
private theorem k13sub2_chk6_22 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 370332 klTree13_c6_508 = true := by rfl
private theorem k13sub2_chk6_23 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 371061 klTree13_c6_509 = true := by rfl
private theorem k13sub2_chk6_24 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 371790 klTree13_c6_510 = true := by rfl
private theorem k13sub2_chk6_25 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 372519 klTree13_c6_511 = true := by rfl
private theorem k13sub2_chk6_26 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 373248 klTree13_c6_512 = true := by rfl
private theorem k13sub2_chk6_27 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 373977 klTree13_c6_513 = true := by rfl
private theorem k13sub2_chk6_28 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 374706 klTree13_c6_514 = true := by rfl
private theorem k13sub2_chk6_29 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 375435 klTree13_c6_515 = true := by rfl
private theorem k13sub2_chk6_30 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 376164 klTree13_c6_516 = true := by rfl
private theorem k13sub2_chk6_31 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 376893 klTree13_c6_517 = true := by rfl
private theorem k13sub2_chk6_32 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 377622 klTree13_c6_518 = true := by rfl
private theorem k13sub2_chk6_33 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 378351 klTree13_c6_519 = true := by rfl
private theorem k13sub2_chk6_34 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 379080 klTree13_c6_520 = true := by rfl
private theorem k13sub2_chk6_35 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 379809 klTree13_c6_521 = true := by rfl
private theorem k13sub2_chk6_36 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 380538 klTree13_c6_522 = true := by rfl
private theorem k13sub2_chk6_37 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 381267 klTree13_c6_523 = true := by rfl
private theorem k13sub2_chk6_38 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 381996 klTree13_c6_524 = true := by rfl
private theorem k13sub2_chk6_39 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 382725 klTree13_c6_525 = true := by rfl
private theorem k13sub2_chk6_40 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 383454 klTree13_c6_526 = true := by rfl
private theorem k13sub2_chk6_41 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 384183 klTree13_c6_527 = true := by rfl
private theorem k13sub2_chk6_42 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 384912 klTree13_c6_528 = true := by rfl
private theorem k13sub2_chk6_43 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 385641 klTree13_c6_529 = true := by rfl
private theorem k13sub2_chk6_44 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 386370 klTree13_c6_530 = true := by rfl
private theorem k13sub2_chk6_45 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 387099 klTree13_c6_531 = true := by rfl
private theorem k13sub2_chk6_46 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 387828 klTree13_c6_532 = true := by rfl
private theorem k13sub2_chk6_47 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 388557 klTree13_c6_533 = true := by rfl
private theorem k13sub2_chk6_48 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 389286 klTree13_c6_534 = true := by rfl
private theorem k13sub2_chk6_49 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 390015 klTree13_c6_535 = true := by rfl
private theorem k13sub2_chk6_50 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 390744 klTree13_c6_536 = true := by rfl
private theorem k13sub2_chk6_51 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 391473 klTree13_c6_537 = true := by rfl
private theorem k13sub2_chk6_52 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 392202 klTree13_c6_538 = true := by rfl
private theorem k13sub2_chk6_53 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 392931 klTree13_c6_539 = true := by rfl
private theorem k13sub2_chk6_54 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 393660 klTree13_c6_540 = true := by rfl
private theorem k13sub2_chk6_55 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 394389 klTree13_c6_541 = true := by rfl
private theorem k13sub2_chk6_56 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 395118 klTree13_c6_542 = true := by rfl
private theorem k13sub2_chk6_57 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 395847 klTree13_c6_543 = true := by rfl
private theorem k13sub2_chk6_58 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 396576 klTree13_c6_544 = true := by rfl
private theorem k13sub2_chk6_59 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 397305 klTree13_c6_545 = true := by rfl
private theorem k13sub2_chk6_60 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 398034 klTree13_c6_546 = true := by rfl
private theorem k13sub2_chk6_61 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 398763 klTree13_c6_547 = true := by rfl
private theorem k13sub2_chk6_62 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 399492 klTree13_c6_548 = true := by rfl
private theorem k13sub2_chk6_63 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 400221 klTree13_c6_549 = true := by rfl
private theorem k13sub2_chk6_64 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 400950 klTree13_c6_550 = true := by rfl
private theorem k13sub2_chk6_65 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 401679 klTree13_c6_551 = true := by rfl
private theorem k13sub2_chk6_66 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 402408 klTree13_c6_552 = true := by rfl
private theorem k13sub2_chk6_67 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 403137 klTree13_c6_553 = true := by rfl
private theorem k13sub2_chk6_68 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 403866 klTree13_c6_554 = true := by rfl
private theorem k13sub2_chk6_69 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 404595 klTree13_c6_555 = true := by rfl
private theorem k13sub2_chk6_70 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 405324 klTree13_c6_556 = true := by rfl
private theorem k13sub2_chk6_71 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 406053 klTree13_c6_557 = true := by rfl
private theorem k13sub2_chk6_72 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 406782 klTree13_c6_558 = true := by rfl
private theorem k13sub2_chk6_73 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 407511 klTree13_c6_559 = true := by rfl
private theorem k13sub2_chk6_74 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 408240 klTree13_c6_560 = true := by rfl
private theorem k13sub2_chk6_75 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 408969 klTree13_c6_561 = true := by rfl
private theorem k13sub2_chk6_76 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 409698 klTree13_c6_562 = true := by rfl
private theorem k13sub2_chk6_77 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 410427 klTree13_c6_563 = true := by rfl
private theorem k13sub2_chk6_78 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 411156 klTree13_c6_564 = true := by rfl
private theorem k13sub2_chk6_79 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 411885 klTree13_c6_565 = true := by rfl
private theorem k13sub2_chk6_80 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 412614 klTree13_c6_566 = true := by rfl
private theorem k13sub2_chk6_81 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 413343 klTree13_c6_567 = true := by rfl
private theorem k13sub2_chk6_82 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 414072 klTree13_c6_568 = true := by rfl
private theorem k13sub2_chk6_83 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 414801 klTree13_c6_569 = true := by rfl
private theorem k13sub2_chk6_84 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 415530 klTree13_c6_570 = true := by rfl
private theorem k13sub2_chk6_85 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 416259 klTree13_c6_571 = true := by rfl
private theorem k13sub2_chk6_86 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 416988 klTree13_c6_572 = true := by rfl
private theorem k13sub2_chk6_87 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 417717 klTree13_c6_573 = true := by rfl
private theorem k13sub2_chk6_88 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 418446 klTree13_c6_574 = true := by rfl
private theorem k13sub2_chk6_89 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 419175 klTree13_c6_575 = true := by rfl
private theorem k13sub2_chk6_90 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 419904 klTree13_c6_576 = true := by rfl
private theorem k13sub2_chk6_91 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 420633 klTree13_c6_577 = true := by rfl
private theorem k13sub2_chk6_92 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 421362 klTree13_c6_578 = true := by rfl
private theorem k13sub2_chk6_93 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 422091 klTree13_c6_579 = true := by rfl
private theorem k13sub2_chk6_94 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 422820 klTree13_c6_580 = true := by rfl
private theorem k13sub2_chk6_95 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 423549 klTree13_c6_581 = true := by rfl
private theorem k13sub2_chk6_96 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 424278 klTree13_c6_582 = true := by rfl
private theorem k13sub2_chk6_97 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 425007 klTree13_c6_583 = true := by rfl
private theorem k13sub2_chk6_98 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 425736 klTree13_c6_584 = true := by rfl
private theorem k13sub2_chk6_99 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 426465 klTree13_c6_585 = true := by rfl
private theorem k13sub2_chk6_100 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 427194 klTree13_c6_586 = true := by rfl
private theorem k13sub2_chk6_101 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 427923 klTree13_c6_587 = true := by rfl
private theorem k13sub2_chk6_102 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 428652 klTree13_c6_588 = true := by rfl
private theorem k13sub2_chk6_103 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 429381 klTree13_c6_589 = true := by rfl
private theorem k13sub2_chk6_104 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 430110 klTree13_c6_590 = true := by rfl
private theorem k13sub2_chk6_105 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 430839 klTree13_c6_591 = true := by rfl
private theorem k13sub2_chk6_106 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 431568 klTree13_c6_592 = true := by rfl
private theorem k13sub2_chk6_107 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 432297 klTree13_c6_593 = true := by rfl
private theorem k13sub2_chk6_108 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 433026 klTree13_c6_594 = true := by rfl
private theorem k13sub2_chk6_109 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 433755 klTree13_c6_595 = true := by rfl
private theorem k13sub2_chk6_110 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 434484 klTree13_c6_596 = true := by rfl
private theorem k13sub2_chk6_111 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 435213 klTree13_c6_597 = true := by rfl
private theorem k13sub2_chk6_112 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 435942 klTree13_c6_598 = true := by rfl
private theorem k13sub2_chk6_113 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 436671 klTree13_c6_599 = true := by rfl
private theorem k13sub2_chk6_114 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 437400 klTree13_c6_600 = true := by rfl
private theorem k13sub2_chk6_115 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 438129 klTree13_c6_601 = true := by rfl
private theorem k13sub2_chk6_116 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 438858 klTree13_c6_602 = true := by rfl
private theorem k13sub2_chk6_117 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 439587 klTree13_c6_603 = true := by rfl
private theorem k13sub2_chk6_118 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 440316 klTree13_c6_604 = true := by rfl
private theorem k13sub2_chk6_119 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 441045 klTree13_c6_605 = true := by rfl
private theorem k13sub2_chk6_120 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 441774 klTree13_c6_606 = true := by rfl
private theorem k13sub2_chk6_121 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 442503 klTree13_c6_607 = true := by rfl
private theorem k13sub2_chk6_122 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 443232 klTree13_c6_608 = true := by rfl
private theorem k13sub2_chk6_123 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 443961 klTree13_c6_609 = true := by rfl
private theorem k13sub2_chk6_124 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 444690 klTree13_c6_610 = true := by rfl
private theorem k13sub2_chk6_125 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 445419 klTree13_c6_611 = true := by rfl
private theorem k13sub2_chk6_126 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 446148 klTree13_c6_612 = true := by rfl
private theorem k13sub2_chk6_127 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 446877 klTree13_c6_613 = true := by rfl
private theorem k13sub2_chk6_128 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 447606 klTree13_c6_614 = true := by rfl
private theorem k13sub2_chk6_129 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 448335 klTree13_c6_615 = true := by rfl
private theorem k13sub2_chk6_130 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 449064 klTree13_c6_616 = true := by rfl
private theorem k13sub2_chk6_131 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 449793 klTree13_c6_617 = true := by rfl
private theorem k13sub2_chk6_132 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 450522 klTree13_c6_618 = true := by rfl
private theorem k13sub2_chk6_133 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 451251 klTree13_c6_619 = true := by rfl
private theorem k13sub2_chk6_134 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 451980 klTree13_c6_620 = true := by rfl
private theorem k13sub2_chk6_135 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 452709 klTree13_c6_621 = true := by rfl
private theorem k13sub2_chk6_136 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 453438 klTree13_c6_622 = true := by rfl
private theorem k13sub2_chk6_137 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 454167 klTree13_c6_623 = true := by rfl
private theorem k13sub2_chk6_138 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 454896 klTree13_c6_624 = true := by rfl
private theorem k13sub2_chk6_139 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 455625 klTree13_c6_625 = true := by rfl
private theorem k13sub2_chk6_140 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 456354 klTree13_c6_626 = true := by rfl
private theorem k13sub2_chk6_141 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 457083 klTree13_c6_627 = true := by rfl
private theorem k13sub2_chk6_142 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 457812 klTree13_c6_628 = true := by rfl
private theorem k13sub2_chk6_143 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 458541 klTree13_c6_629 = true := by rfl
private theorem k13sub2_chk6_144 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 459270 klTree13_c6_630 = true := by rfl
private theorem k13sub2_chk6_145 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 459999 klTree13_c6_631 = true := by rfl
private theorem k13sub2_chk6_146 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 460728 klTree13_c6_632 = true := by rfl
private theorem k13sub2_chk6_147 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 461457 klTree13_c6_633 = true := by rfl
private theorem k13sub2_chk6_148 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 462186 klTree13_c6_634 = true := by rfl
private theorem k13sub2_chk6_149 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 462915 klTree13_c6_635 = true := by rfl
private theorem k13sub2_chk6_150 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 463644 klTree13_c6_636 = true := by rfl
private theorem k13sub2_chk6_151 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 464373 klTree13_c6_637 = true := by rfl
private theorem k13sub2_chk6_152 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 465102 klTree13_c6_638 = true := by rfl
private theorem k13sub2_chk6_153 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 465831 klTree13_c6_639 = true := by rfl
private theorem k13sub2_chk6_154 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 466560 klTree13_c6_640 = true := by rfl
private theorem k13sub2_chk6_155 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 467289 klTree13_c6_641 = true := by rfl
private theorem k13sub2_chk6_156 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 468018 klTree13_c6_642 = true := by rfl
private theorem k13sub2_chk6_157 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 468747 klTree13_c6_643 = true := by rfl
private theorem k13sub2_chk6_158 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 469476 klTree13_c6_644 = true := by rfl
private theorem k13sub2_chk6_159 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 470205 klTree13_c6_645 = true := by rfl
private theorem k13sub2_chk6_160 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 470934 klTree13_c6_646 = true := by rfl
private theorem k13sub2_chk6_161 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 471663 klTree13_c6_647 = true := by rfl
private theorem k13sub2_chk6_162 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 472392 klTree13_c6_648 = true := by rfl
private theorem k13sub2_chk6_163 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 473121 klTree13_c6_649 = true := by rfl
private theorem k13sub2_chk6_164 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 473850 klTree13_c6_650 = true := by rfl
private theorem k13sub2_chk6_165 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 474579 klTree13_c6_651 = true := by rfl
private theorem k13sub2_chk6_166 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 475308 klTree13_c6_652 = true := by rfl
private theorem k13sub2_chk6_167 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 476037 klTree13_c6_653 = true := by rfl
private theorem k13sub2_chk6_168 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 476766 klTree13_c6_654 = true := by rfl
private theorem k13sub2_chk6_169 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 477495 klTree13_c6_655 = true := by rfl
private theorem k13sub2_chk6_170 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 478224 klTree13_c6_656 = true := by rfl
private theorem k13sub2_chk6_171 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 478953 klTree13_c6_657 = true := by rfl
private theorem k13sub2_chk6_172 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 479682 klTree13_c6_658 = true := by rfl
private theorem k13sub2_chk6_173 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 480411 klTree13_c6_659 = true := by rfl
private theorem k13sub2_chk6_174 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 481140 klTree13_c6_660 = true := by rfl
private theorem k13sub2_chk6_175 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 481869 klTree13_c6_661 = true := by rfl
private theorem k13sub2_chk6_176 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 482598 klTree13_c6_662 = true := by rfl
private theorem k13sub2_chk6_177 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 483327 klTree13_c6_663 = true := by rfl
private theorem k13sub2_chk6_178 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 484056 klTree13_c6_664 = true := by rfl
private theorem k13sub2_chk6_179 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 484785 klTree13_c6_665 = true := by rfl
private theorem k13sub2_chk6_180 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 485514 klTree13_c6_666 = true := by rfl
private theorem k13sub2_chk6_181 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 486243 klTree13_c6_667 = true := by rfl
private theorem k13sub2_chk6_182 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 486972 klTree13_c6_668 = true := by rfl
private theorem k13sub2_chk6_183 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 487701 klTree13_c6_669 = true := by rfl
private theorem k13sub2_chk6_184 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 488430 klTree13_c6_670 = true := by rfl
private theorem k13sub2_chk6_185 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 489159 klTree13_c6_671 = true := by rfl
private theorem k13sub2_chk6_186 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 489888 klTree13_c6_672 = true := by rfl
private theorem k13sub2_chk6_187 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 490617 klTree13_c6_673 = true := by rfl
private theorem k13sub2_chk6_188 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 491346 klTree13_c6_674 = true := by rfl
private theorem k13sub2_chk6_189 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 492075 klTree13_c6_675 = true := by rfl
private theorem k13sub2_chk6_190 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 492804 klTree13_c6_676 = true := by rfl
private theorem k13sub2_chk6_191 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 493533 klTree13_c6_677 = true := by rfl
private theorem k13sub2_chk6_192 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 494262 klTree13_c6_678 = true := by rfl
private theorem k13sub2_chk6_193 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 494991 klTree13_c6_679 = true := by rfl
private theorem k13sub2_chk6_194 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 495720 klTree13_c6_680 = true := by rfl
private theorem k13sub2_chk6_195 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 496449 klTree13_c6_681 = true := by rfl
private theorem k13sub2_chk6_196 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 497178 klTree13_c6_682 = true := by rfl
private theorem k13sub2_chk6_197 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 497907 klTree13_c6_683 = true := by rfl
private theorem k13sub2_chk6_198 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 498636 klTree13_c6_684 = true := by rfl
private theorem k13sub2_chk6_199 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 499365 klTree13_c6_685 = true := by rfl
private theorem k13sub2_chk6_200 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 500094 klTree13_c6_686 = true := by rfl
private theorem k13sub2_chk6_201 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 500823 klTree13_c6_687 = true := by rfl
private theorem k13sub2_chk6_202 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 501552 klTree13_c6_688 = true := by rfl
private theorem k13sub2_chk6_203 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 502281 klTree13_c6_689 = true := by rfl
private theorem k13sub2_chk6_204 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 503010 klTree13_c6_690 = true := by rfl
private theorem k13sub2_chk6_205 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 503739 klTree13_c6_691 = true := by rfl
private theorem k13sub2_chk6_206 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 504468 klTree13_c6_692 = true := by rfl
private theorem k13sub2_chk6_207 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 505197 klTree13_c6_693 = true := by rfl
private theorem k13sub2_chk6_208 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 505926 klTree13_c6_694 = true := by rfl
private theorem k13sub2_chk6_209 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 506655 klTree13_c6_695 = true := by rfl
private theorem k13sub2_chk6_210 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 507384 klTree13_c6_696 = true := by rfl
private theorem k13sub2_chk6_211 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 508113 klTree13_c6_697 = true := by rfl
private theorem k13sub2_chk6_212 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 508842 klTree13_c6_698 = true := by rfl
private theorem k13sub2_chk6_213 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 509571 klTree13_c6_699 = true := by rfl
private theorem k13sub2_chk6_214 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 510300 klTree13_c6_700 = true := by rfl
private theorem k13sub2_chk6_215 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 511029 klTree13_c6_701 = true := by rfl
private theorem k13sub2_chk6_216 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 511758 klTree13_c6_702 = true := by rfl
private theorem k13sub2_chk6_217 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 512487 klTree13_c6_703 = true := by rfl
private theorem k13sub2_chk6_218 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 513216 klTree13_c6_704 = true := by rfl
private theorem k13sub2_chk6_219 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 513945 klTree13_c6_705 = true := by rfl
private theorem k13sub2_chk6_220 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 514674 klTree13_c6_706 = true := by rfl
private theorem k13sub2_chk6_221 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 515403 klTree13_c6_707 = true := by rfl
private theorem k13sub2_chk6_222 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 516132 klTree13_c6_708 = true := by rfl
private theorem k13sub2_chk6_223 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 516861 klTree13_c6_709 = true := by rfl
private theorem k13sub2_chk6_224 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 517590 klTree13_c6_710 = true := by rfl
private theorem k13sub2_chk6_225 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 518319 klTree13_c6_711 = true := by rfl
private theorem k13sub2_chk6_226 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 519048 klTree13_c6_712 = true := by rfl
private theorem k13sub2_chk6_227 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 519777 klTree13_c6_713 = true := by rfl
private theorem k13sub2_chk6_228 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 520506 klTree13_c6_714 = true := by rfl
private theorem k13sub2_chk6_229 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 521235 klTree13_c6_715 = true := by rfl
private theorem k13sub2_chk6_230 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 521964 klTree13_c6_716 = true := by rfl
private theorem k13sub2_chk6_231 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 522693 klTree13_c6_717 = true := by rfl
private theorem k13sub2_chk6_232 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 523422 klTree13_c6_718 = true := by rfl
private theorem k13sub2_chk6_233 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 524151 klTree13_c6_719 = true := by rfl
private theorem k13sub2_chk6_234 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 524880 klTree13_c6_720 = true := by rfl
private theorem k13sub2_chk6_235 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 525609 klTree13_c6_721 = true := by rfl
private theorem k13sub2_chk6_236 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 526338 klTree13_c6_722 = true := by rfl
private theorem k13sub2_chk6_237 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 527067 klTree13_c6_723 = true := by rfl
private theorem k13sub2_chk6_238 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 527796 klTree13_c6_724 = true := by rfl
private theorem k13sub2_chk6_239 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 528525 klTree13_c6_725 = true := by rfl
private theorem k13sub2_chk6_240 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 529254 klTree13_c6_726 = true := by rfl
private theorem k13sub2_chk6_241 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 529983 klTree13_c6_727 = true := by rfl
private theorem k13sub2_chk6_242 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 530712 klTree13_c6_728 = true := by rfl
private theorem k13sub2_chk7_0 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 354294 (.n klTree13_c6_486 klTree13_c6_487 klTree13_c6_488) = true :=
  klFastCheck_node k13sub2_chk6_0 k13sub2_chk6_1 k13sub2_chk6_2
private theorem k13sub2_chk7_1 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 356481 (.n klTree13_c6_489 klTree13_c6_490 klTree13_c6_491) = true :=
  klFastCheck_node k13sub2_chk6_3 k13sub2_chk6_4 k13sub2_chk6_5
private theorem k13sub2_chk7_2 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 358668 (.n klTree13_c6_492 klTree13_c6_493 klTree13_c6_494) = true :=
  klFastCheck_node k13sub2_chk6_6 k13sub2_chk6_7 k13sub2_chk6_8
private theorem k13sub2_chk7_3 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 360855 (.n klTree13_c6_495 klTree13_c6_496 klTree13_c6_497) = true :=
  klFastCheck_node k13sub2_chk6_9 k13sub2_chk6_10 k13sub2_chk6_11
private theorem k13sub2_chk7_4 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 363042 (.n klTree13_c6_498 klTree13_c6_499 klTree13_c6_500) = true :=
  klFastCheck_node k13sub2_chk6_12 k13sub2_chk6_13 k13sub2_chk6_14
private theorem k13sub2_chk7_5 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 365229 (.n klTree13_c6_501 klTree13_c6_502 klTree13_c6_503) = true :=
  klFastCheck_node k13sub2_chk6_15 k13sub2_chk6_16 k13sub2_chk6_17
private theorem k13sub2_chk7_6 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 367416 (.n klTree13_c6_504 klTree13_c6_505 klTree13_c6_506) = true :=
  klFastCheck_node k13sub2_chk6_18 k13sub2_chk6_19 k13sub2_chk6_20
private theorem k13sub2_chk7_7 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 369603 (.n klTree13_c6_507 klTree13_c6_508 klTree13_c6_509) = true :=
  klFastCheck_node k13sub2_chk6_21 k13sub2_chk6_22 k13sub2_chk6_23
private theorem k13sub2_chk7_8 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 371790 (.n klTree13_c6_510 klTree13_c6_511 klTree13_c6_512) = true :=
  klFastCheck_node k13sub2_chk6_24 k13sub2_chk6_25 k13sub2_chk6_26
private theorem k13sub2_chk7_9 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 373977 (.n klTree13_c6_513 klTree13_c6_514 klTree13_c6_515) = true :=
  klFastCheck_node k13sub2_chk6_27 k13sub2_chk6_28 k13sub2_chk6_29
private theorem k13sub2_chk7_10 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 376164 (.n klTree13_c6_516 klTree13_c6_517 klTree13_c6_518) = true :=
  klFastCheck_node k13sub2_chk6_30 k13sub2_chk6_31 k13sub2_chk6_32
private theorem k13sub2_chk7_11 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 378351 (.n klTree13_c6_519 klTree13_c6_520 klTree13_c6_521) = true :=
  klFastCheck_node k13sub2_chk6_33 k13sub2_chk6_34 k13sub2_chk6_35
private theorem k13sub2_chk7_12 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 380538 (.n klTree13_c6_522 klTree13_c6_523 klTree13_c6_524) = true :=
  klFastCheck_node k13sub2_chk6_36 k13sub2_chk6_37 k13sub2_chk6_38
private theorem k13sub2_chk7_13 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 382725 (.n klTree13_c6_525 klTree13_c6_526 klTree13_c6_527) = true :=
  klFastCheck_node k13sub2_chk6_39 k13sub2_chk6_40 k13sub2_chk6_41
private theorem k13sub2_chk7_14 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 384912 (.n klTree13_c6_528 klTree13_c6_529 klTree13_c6_530) = true :=
  klFastCheck_node k13sub2_chk6_42 k13sub2_chk6_43 k13sub2_chk6_44
private theorem k13sub2_chk7_15 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 387099 (.n klTree13_c6_531 klTree13_c6_532 klTree13_c6_533) = true :=
  klFastCheck_node k13sub2_chk6_45 k13sub2_chk6_46 k13sub2_chk6_47
private theorem k13sub2_chk7_16 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 389286 (.n klTree13_c6_534 klTree13_c6_535 klTree13_c6_536) = true :=
  klFastCheck_node k13sub2_chk6_48 k13sub2_chk6_49 k13sub2_chk6_50
private theorem k13sub2_chk7_17 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 391473 (.n klTree13_c6_537 klTree13_c6_538 klTree13_c6_539) = true :=
  klFastCheck_node k13sub2_chk6_51 k13sub2_chk6_52 k13sub2_chk6_53
private theorem k13sub2_chk7_18 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 393660 (.n klTree13_c6_540 klTree13_c6_541 klTree13_c6_542) = true :=
  klFastCheck_node k13sub2_chk6_54 k13sub2_chk6_55 k13sub2_chk6_56
private theorem k13sub2_chk7_19 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 395847 (.n klTree13_c6_543 klTree13_c6_544 klTree13_c6_545) = true :=
  klFastCheck_node k13sub2_chk6_57 k13sub2_chk6_58 k13sub2_chk6_59
private theorem k13sub2_chk7_20 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 398034 (.n klTree13_c6_546 klTree13_c6_547 klTree13_c6_548) = true :=
  klFastCheck_node k13sub2_chk6_60 k13sub2_chk6_61 k13sub2_chk6_62
private theorem k13sub2_chk7_21 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 400221 (.n klTree13_c6_549 klTree13_c6_550 klTree13_c6_551) = true :=
  klFastCheck_node k13sub2_chk6_63 k13sub2_chk6_64 k13sub2_chk6_65
private theorem k13sub2_chk7_22 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 402408 (.n klTree13_c6_552 klTree13_c6_553 klTree13_c6_554) = true :=
  klFastCheck_node k13sub2_chk6_66 k13sub2_chk6_67 k13sub2_chk6_68
private theorem k13sub2_chk7_23 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 404595 (.n klTree13_c6_555 klTree13_c6_556 klTree13_c6_557) = true :=
  klFastCheck_node k13sub2_chk6_69 k13sub2_chk6_70 k13sub2_chk6_71
private theorem k13sub2_chk7_24 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 406782 (.n klTree13_c6_558 klTree13_c6_559 klTree13_c6_560) = true :=
  klFastCheck_node k13sub2_chk6_72 k13sub2_chk6_73 k13sub2_chk6_74
private theorem k13sub2_chk7_25 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 408969 (.n klTree13_c6_561 klTree13_c6_562 klTree13_c6_563) = true :=
  klFastCheck_node k13sub2_chk6_75 k13sub2_chk6_76 k13sub2_chk6_77
private theorem k13sub2_chk7_26 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 411156 (.n klTree13_c6_564 klTree13_c6_565 klTree13_c6_566) = true :=
  klFastCheck_node k13sub2_chk6_78 k13sub2_chk6_79 k13sub2_chk6_80
private theorem k13sub2_chk7_27 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 413343 (.n klTree13_c6_567 klTree13_c6_568 klTree13_c6_569) = true :=
  klFastCheck_node k13sub2_chk6_81 k13sub2_chk6_82 k13sub2_chk6_83
private theorem k13sub2_chk7_28 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 415530 (.n klTree13_c6_570 klTree13_c6_571 klTree13_c6_572) = true :=
  klFastCheck_node k13sub2_chk6_84 k13sub2_chk6_85 k13sub2_chk6_86
private theorem k13sub2_chk7_29 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 417717 (.n klTree13_c6_573 klTree13_c6_574 klTree13_c6_575) = true :=
  klFastCheck_node k13sub2_chk6_87 k13sub2_chk6_88 k13sub2_chk6_89
private theorem k13sub2_chk7_30 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 419904 (.n klTree13_c6_576 klTree13_c6_577 klTree13_c6_578) = true :=
  klFastCheck_node k13sub2_chk6_90 k13sub2_chk6_91 k13sub2_chk6_92
private theorem k13sub2_chk7_31 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 422091 (.n klTree13_c6_579 klTree13_c6_580 klTree13_c6_581) = true :=
  klFastCheck_node k13sub2_chk6_93 k13sub2_chk6_94 k13sub2_chk6_95
private theorem k13sub2_chk7_32 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 424278 (.n klTree13_c6_582 klTree13_c6_583 klTree13_c6_584) = true :=
  klFastCheck_node k13sub2_chk6_96 k13sub2_chk6_97 k13sub2_chk6_98
private theorem k13sub2_chk7_33 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 426465 (.n klTree13_c6_585 klTree13_c6_586 klTree13_c6_587) = true :=
  klFastCheck_node k13sub2_chk6_99 k13sub2_chk6_100 k13sub2_chk6_101
private theorem k13sub2_chk7_34 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 428652 (.n klTree13_c6_588 klTree13_c6_589 klTree13_c6_590) = true :=
  klFastCheck_node k13sub2_chk6_102 k13sub2_chk6_103 k13sub2_chk6_104
private theorem k13sub2_chk7_35 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 430839 (.n klTree13_c6_591 klTree13_c6_592 klTree13_c6_593) = true :=
  klFastCheck_node k13sub2_chk6_105 k13sub2_chk6_106 k13sub2_chk6_107
private theorem k13sub2_chk7_36 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 433026 (.n klTree13_c6_594 klTree13_c6_595 klTree13_c6_596) = true :=
  klFastCheck_node k13sub2_chk6_108 k13sub2_chk6_109 k13sub2_chk6_110
private theorem k13sub2_chk7_37 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 435213 (.n klTree13_c6_597 klTree13_c6_598 klTree13_c6_599) = true :=
  klFastCheck_node k13sub2_chk6_111 k13sub2_chk6_112 k13sub2_chk6_113
private theorem k13sub2_chk7_38 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 437400 (.n klTree13_c6_600 klTree13_c6_601 klTree13_c6_602) = true :=
  klFastCheck_node k13sub2_chk6_114 k13sub2_chk6_115 k13sub2_chk6_116
private theorem k13sub2_chk7_39 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 439587 (.n klTree13_c6_603 klTree13_c6_604 klTree13_c6_605) = true :=
  klFastCheck_node k13sub2_chk6_117 k13sub2_chk6_118 k13sub2_chk6_119
private theorem k13sub2_chk7_40 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 441774 (.n klTree13_c6_606 klTree13_c6_607 klTree13_c6_608) = true :=
  klFastCheck_node k13sub2_chk6_120 k13sub2_chk6_121 k13sub2_chk6_122
private theorem k13sub2_chk7_41 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 443961 (.n klTree13_c6_609 klTree13_c6_610 klTree13_c6_611) = true :=
  klFastCheck_node k13sub2_chk6_123 k13sub2_chk6_124 k13sub2_chk6_125
private theorem k13sub2_chk7_42 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 446148 (.n klTree13_c6_612 klTree13_c6_613 klTree13_c6_614) = true :=
  klFastCheck_node k13sub2_chk6_126 k13sub2_chk6_127 k13sub2_chk6_128
private theorem k13sub2_chk7_43 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 448335 (.n klTree13_c6_615 klTree13_c6_616 klTree13_c6_617) = true :=
  klFastCheck_node k13sub2_chk6_129 k13sub2_chk6_130 k13sub2_chk6_131
private theorem k13sub2_chk7_44 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 450522 (.n klTree13_c6_618 klTree13_c6_619 klTree13_c6_620) = true :=
  klFastCheck_node k13sub2_chk6_132 k13sub2_chk6_133 k13sub2_chk6_134
private theorem k13sub2_chk7_45 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 452709 (.n klTree13_c6_621 klTree13_c6_622 klTree13_c6_623) = true :=
  klFastCheck_node k13sub2_chk6_135 k13sub2_chk6_136 k13sub2_chk6_137
private theorem k13sub2_chk7_46 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 454896 (.n klTree13_c6_624 klTree13_c6_625 klTree13_c6_626) = true :=
  klFastCheck_node k13sub2_chk6_138 k13sub2_chk6_139 k13sub2_chk6_140
private theorem k13sub2_chk7_47 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 457083 (.n klTree13_c6_627 klTree13_c6_628 klTree13_c6_629) = true :=
  klFastCheck_node k13sub2_chk6_141 k13sub2_chk6_142 k13sub2_chk6_143
private theorem k13sub2_chk7_48 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 459270 (.n klTree13_c6_630 klTree13_c6_631 klTree13_c6_632) = true :=
  klFastCheck_node k13sub2_chk6_144 k13sub2_chk6_145 k13sub2_chk6_146
private theorem k13sub2_chk7_49 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 461457 (.n klTree13_c6_633 klTree13_c6_634 klTree13_c6_635) = true :=
  klFastCheck_node k13sub2_chk6_147 k13sub2_chk6_148 k13sub2_chk6_149
private theorem k13sub2_chk7_50 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 463644 (.n klTree13_c6_636 klTree13_c6_637 klTree13_c6_638) = true :=
  klFastCheck_node k13sub2_chk6_150 k13sub2_chk6_151 k13sub2_chk6_152
private theorem k13sub2_chk7_51 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 465831 (.n klTree13_c6_639 klTree13_c6_640 klTree13_c6_641) = true :=
  klFastCheck_node k13sub2_chk6_153 k13sub2_chk6_154 k13sub2_chk6_155
private theorem k13sub2_chk7_52 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 468018 (.n klTree13_c6_642 klTree13_c6_643 klTree13_c6_644) = true :=
  klFastCheck_node k13sub2_chk6_156 k13sub2_chk6_157 k13sub2_chk6_158
private theorem k13sub2_chk7_53 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 470205 (.n klTree13_c6_645 klTree13_c6_646 klTree13_c6_647) = true :=
  klFastCheck_node k13sub2_chk6_159 k13sub2_chk6_160 k13sub2_chk6_161
private theorem k13sub2_chk7_54 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 472392 (.n klTree13_c6_648 klTree13_c6_649 klTree13_c6_650) = true :=
  klFastCheck_node k13sub2_chk6_162 k13sub2_chk6_163 k13sub2_chk6_164
private theorem k13sub2_chk7_55 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 474579 (.n klTree13_c6_651 klTree13_c6_652 klTree13_c6_653) = true :=
  klFastCheck_node k13sub2_chk6_165 k13sub2_chk6_166 k13sub2_chk6_167
private theorem k13sub2_chk7_56 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 476766 (.n klTree13_c6_654 klTree13_c6_655 klTree13_c6_656) = true :=
  klFastCheck_node k13sub2_chk6_168 k13sub2_chk6_169 k13sub2_chk6_170
private theorem k13sub2_chk7_57 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 478953 (.n klTree13_c6_657 klTree13_c6_658 klTree13_c6_659) = true :=
  klFastCheck_node k13sub2_chk6_171 k13sub2_chk6_172 k13sub2_chk6_173
private theorem k13sub2_chk7_58 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 481140 (.n klTree13_c6_660 klTree13_c6_661 klTree13_c6_662) = true :=
  klFastCheck_node k13sub2_chk6_174 k13sub2_chk6_175 k13sub2_chk6_176
private theorem k13sub2_chk7_59 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 483327 (.n klTree13_c6_663 klTree13_c6_664 klTree13_c6_665) = true :=
  klFastCheck_node k13sub2_chk6_177 k13sub2_chk6_178 k13sub2_chk6_179
private theorem k13sub2_chk7_60 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 485514 (.n klTree13_c6_666 klTree13_c6_667 klTree13_c6_668) = true :=
  klFastCheck_node k13sub2_chk6_180 k13sub2_chk6_181 k13sub2_chk6_182
private theorem k13sub2_chk7_61 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 487701 (.n klTree13_c6_669 klTree13_c6_670 klTree13_c6_671) = true :=
  klFastCheck_node k13sub2_chk6_183 k13sub2_chk6_184 k13sub2_chk6_185
private theorem k13sub2_chk7_62 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 489888 (.n klTree13_c6_672 klTree13_c6_673 klTree13_c6_674) = true :=
  klFastCheck_node k13sub2_chk6_186 k13sub2_chk6_187 k13sub2_chk6_188
private theorem k13sub2_chk7_63 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 492075 (.n klTree13_c6_675 klTree13_c6_676 klTree13_c6_677) = true :=
  klFastCheck_node k13sub2_chk6_189 k13sub2_chk6_190 k13sub2_chk6_191
private theorem k13sub2_chk7_64 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 494262 (.n klTree13_c6_678 klTree13_c6_679 klTree13_c6_680) = true :=
  klFastCheck_node k13sub2_chk6_192 k13sub2_chk6_193 k13sub2_chk6_194
private theorem k13sub2_chk7_65 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 496449 (.n klTree13_c6_681 klTree13_c6_682 klTree13_c6_683) = true :=
  klFastCheck_node k13sub2_chk6_195 k13sub2_chk6_196 k13sub2_chk6_197
private theorem k13sub2_chk7_66 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 498636 (.n klTree13_c6_684 klTree13_c6_685 klTree13_c6_686) = true :=
  klFastCheck_node k13sub2_chk6_198 k13sub2_chk6_199 k13sub2_chk6_200
private theorem k13sub2_chk7_67 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 500823 (.n klTree13_c6_687 klTree13_c6_688 klTree13_c6_689) = true :=
  klFastCheck_node k13sub2_chk6_201 k13sub2_chk6_202 k13sub2_chk6_203
private theorem k13sub2_chk7_68 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 503010 (.n klTree13_c6_690 klTree13_c6_691 klTree13_c6_692) = true :=
  klFastCheck_node k13sub2_chk6_204 k13sub2_chk6_205 k13sub2_chk6_206
private theorem k13sub2_chk7_69 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 505197 (.n klTree13_c6_693 klTree13_c6_694 klTree13_c6_695) = true :=
  klFastCheck_node k13sub2_chk6_207 k13sub2_chk6_208 k13sub2_chk6_209
private theorem k13sub2_chk7_70 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 507384 (.n klTree13_c6_696 klTree13_c6_697 klTree13_c6_698) = true :=
  klFastCheck_node k13sub2_chk6_210 k13sub2_chk6_211 k13sub2_chk6_212
private theorem k13sub2_chk7_71 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 509571 (.n klTree13_c6_699 klTree13_c6_700 klTree13_c6_701) = true :=
  klFastCheck_node k13sub2_chk6_213 k13sub2_chk6_214 k13sub2_chk6_215
private theorem k13sub2_chk7_72 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 511758 (.n klTree13_c6_702 klTree13_c6_703 klTree13_c6_704) = true :=
  klFastCheck_node k13sub2_chk6_216 k13sub2_chk6_217 k13sub2_chk6_218
private theorem k13sub2_chk7_73 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 513945 (.n klTree13_c6_705 klTree13_c6_706 klTree13_c6_707) = true :=
  klFastCheck_node k13sub2_chk6_219 k13sub2_chk6_220 k13sub2_chk6_221
private theorem k13sub2_chk7_74 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 516132 (.n klTree13_c6_708 klTree13_c6_709 klTree13_c6_710) = true :=
  klFastCheck_node k13sub2_chk6_222 k13sub2_chk6_223 k13sub2_chk6_224
private theorem k13sub2_chk7_75 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 518319 (.n klTree13_c6_711 klTree13_c6_712 klTree13_c6_713) = true :=
  klFastCheck_node k13sub2_chk6_225 k13sub2_chk6_226 k13sub2_chk6_227
private theorem k13sub2_chk7_76 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 520506 (.n klTree13_c6_714 klTree13_c6_715 klTree13_c6_716) = true :=
  klFastCheck_node k13sub2_chk6_228 k13sub2_chk6_229 k13sub2_chk6_230
private theorem k13sub2_chk7_77 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 522693 (.n klTree13_c6_717 klTree13_c6_718 klTree13_c6_719) = true :=
  klFastCheck_node k13sub2_chk6_231 k13sub2_chk6_232 k13sub2_chk6_233
private theorem k13sub2_chk7_78 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 524880 (.n klTree13_c6_720 klTree13_c6_721 klTree13_c6_722) = true :=
  klFastCheck_node k13sub2_chk6_234 k13sub2_chk6_235 k13sub2_chk6_236
private theorem k13sub2_chk7_79 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 527067 (.n klTree13_c6_723 klTree13_c6_724 klTree13_c6_725) = true :=
  klFastCheck_node k13sub2_chk6_237 k13sub2_chk6_238 k13sub2_chk6_239
private theorem k13sub2_chk7_80 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 529254 (.n klTree13_c6_726 klTree13_c6_727 klTree13_c6_728) = true :=
  klFastCheck_node k13sub2_chk6_240 k13sub2_chk6_241 k13sub2_chk6_242
private theorem k13sub2_chk8_0 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 354294 (.n (.n klTree13_c6_486 klTree13_c6_487 klTree13_c6_488) (.n klTree13_c6_489 klTree13_c6_490 klTree13_c6_491) (.n klTree13_c6_492 klTree13_c6_493 klTree13_c6_494)) = true :=
  klFastCheck_node k13sub2_chk7_0 k13sub2_chk7_1 k13sub2_chk7_2
private theorem k13sub2_chk8_1 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 360855 (.n (.n klTree13_c6_495 klTree13_c6_496 klTree13_c6_497) (.n klTree13_c6_498 klTree13_c6_499 klTree13_c6_500) (.n klTree13_c6_501 klTree13_c6_502 klTree13_c6_503)) = true :=
  klFastCheck_node k13sub2_chk7_3 k13sub2_chk7_4 k13sub2_chk7_5
private theorem k13sub2_chk8_2 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 367416 (.n (.n klTree13_c6_504 klTree13_c6_505 klTree13_c6_506) (.n klTree13_c6_507 klTree13_c6_508 klTree13_c6_509) (.n klTree13_c6_510 klTree13_c6_511 klTree13_c6_512)) = true :=
  klFastCheck_node k13sub2_chk7_6 k13sub2_chk7_7 k13sub2_chk7_8
private theorem k13sub2_chk8_3 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 373977 (.n (.n klTree13_c6_513 klTree13_c6_514 klTree13_c6_515) (.n klTree13_c6_516 klTree13_c6_517 klTree13_c6_518) (.n klTree13_c6_519 klTree13_c6_520 klTree13_c6_521)) = true :=
  klFastCheck_node k13sub2_chk7_9 k13sub2_chk7_10 k13sub2_chk7_11
private theorem k13sub2_chk8_4 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 380538 (.n (.n klTree13_c6_522 klTree13_c6_523 klTree13_c6_524) (.n klTree13_c6_525 klTree13_c6_526 klTree13_c6_527) (.n klTree13_c6_528 klTree13_c6_529 klTree13_c6_530)) = true :=
  klFastCheck_node k13sub2_chk7_12 k13sub2_chk7_13 k13sub2_chk7_14
private theorem k13sub2_chk8_5 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 387099 (.n (.n klTree13_c6_531 klTree13_c6_532 klTree13_c6_533) (.n klTree13_c6_534 klTree13_c6_535 klTree13_c6_536) (.n klTree13_c6_537 klTree13_c6_538 klTree13_c6_539)) = true :=
  klFastCheck_node k13sub2_chk7_15 k13sub2_chk7_16 k13sub2_chk7_17
private theorem k13sub2_chk8_6 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 393660 (.n (.n klTree13_c6_540 klTree13_c6_541 klTree13_c6_542) (.n klTree13_c6_543 klTree13_c6_544 klTree13_c6_545) (.n klTree13_c6_546 klTree13_c6_547 klTree13_c6_548)) = true :=
  klFastCheck_node k13sub2_chk7_18 k13sub2_chk7_19 k13sub2_chk7_20
private theorem k13sub2_chk8_7 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 400221 (.n (.n klTree13_c6_549 klTree13_c6_550 klTree13_c6_551) (.n klTree13_c6_552 klTree13_c6_553 klTree13_c6_554) (.n klTree13_c6_555 klTree13_c6_556 klTree13_c6_557)) = true :=
  klFastCheck_node k13sub2_chk7_21 k13sub2_chk7_22 k13sub2_chk7_23
private theorem k13sub2_chk8_8 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 406782 (.n (.n klTree13_c6_558 klTree13_c6_559 klTree13_c6_560) (.n klTree13_c6_561 klTree13_c6_562 klTree13_c6_563) (.n klTree13_c6_564 klTree13_c6_565 klTree13_c6_566)) = true :=
  klFastCheck_node k13sub2_chk7_24 k13sub2_chk7_25 k13sub2_chk7_26
private theorem k13sub2_chk8_9 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 413343 (.n (.n klTree13_c6_567 klTree13_c6_568 klTree13_c6_569) (.n klTree13_c6_570 klTree13_c6_571 klTree13_c6_572) (.n klTree13_c6_573 klTree13_c6_574 klTree13_c6_575)) = true :=
  klFastCheck_node k13sub2_chk7_27 k13sub2_chk7_28 k13sub2_chk7_29
private theorem k13sub2_chk8_10 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 419904 (.n (.n klTree13_c6_576 klTree13_c6_577 klTree13_c6_578) (.n klTree13_c6_579 klTree13_c6_580 klTree13_c6_581) (.n klTree13_c6_582 klTree13_c6_583 klTree13_c6_584)) = true :=
  klFastCheck_node k13sub2_chk7_30 k13sub2_chk7_31 k13sub2_chk7_32
private theorem k13sub2_chk8_11 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 426465 (.n (.n klTree13_c6_585 klTree13_c6_586 klTree13_c6_587) (.n klTree13_c6_588 klTree13_c6_589 klTree13_c6_590) (.n klTree13_c6_591 klTree13_c6_592 klTree13_c6_593)) = true :=
  klFastCheck_node k13sub2_chk7_33 k13sub2_chk7_34 k13sub2_chk7_35
private theorem k13sub2_chk8_12 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 433026 (.n (.n klTree13_c6_594 klTree13_c6_595 klTree13_c6_596) (.n klTree13_c6_597 klTree13_c6_598 klTree13_c6_599) (.n klTree13_c6_600 klTree13_c6_601 klTree13_c6_602)) = true :=
  klFastCheck_node k13sub2_chk7_36 k13sub2_chk7_37 k13sub2_chk7_38
private theorem k13sub2_chk8_13 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 439587 (.n (.n klTree13_c6_603 klTree13_c6_604 klTree13_c6_605) (.n klTree13_c6_606 klTree13_c6_607 klTree13_c6_608) (.n klTree13_c6_609 klTree13_c6_610 klTree13_c6_611)) = true :=
  klFastCheck_node k13sub2_chk7_39 k13sub2_chk7_40 k13sub2_chk7_41
private theorem k13sub2_chk8_14 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 446148 (.n (.n klTree13_c6_612 klTree13_c6_613 klTree13_c6_614) (.n klTree13_c6_615 klTree13_c6_616 klTree13_c6_617) (.n klTree13_c6_618 klTree13_c6_619 klTree13_c6_620)) = true :=
  klFastCheck_node k13sub2_chk7_42 k13sub2_chk7_43 k13sub2_chk7_44
private theorem k13sub2_chk8_15 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 452709 (.n (.n klTree13_c6_621 klTree13_c6_622 klTree13_c6_623) (.n klTree13_c6_624 klTree13_c6_625 klTree13_c6_626) (.n klTree13_c6_627 klTree13_c6_628 klTree13_c6_629)) = true :=
  klFastCheck_node k13sub2_chk7_45 k13sub2_chk7_46 k13sub2_chk7_47
private theorem k13sub2_chk8_16 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 459270 (.n (.n klTree13_c6_630 klTree13_c6_631 klTree13_c6_632) (.n klTree13_c6_633 klTree13_c6_634 klTree13_c6_635) (.n klTree13_c6_636 klTree13_c6_637 klTree13_c6_638)) = true :=
  klFastCheck_node k13sub2_chk7_48 k13sub2_chk7_49 k13sub2_chk7_50
private theorem k13sub2_chk8_17 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 465831 (.n (.n klTree13_c6_639 klTree13_c6_640 klTree13_c6_641) (.n klTree13_c6_642 klTree13_c6_643 klTree13_c6_644) (.n klTree13_c6_645 klTree13_c6_646 klTree13_c6_647)) = true :=
  klFastCheck_node k13sub2_chk7_51 k13sub2_chk7_52 k13sub2_chk7_53
private theorem k13sub2_chk8_18 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 472392 (.n (.n klTree13_c6_648 klTree13_c6_649 klTree13_c6_650) (.n klTree13_c6_651 klTree13_c6_652 klTree13_c6_653) (.n klTree13_c6_654 klTree13_c6_655 klTree13_c6_656)) = true :=
  klFastCheck_node k13sub2_chk7_54 k13sub2_chk7_55 k13sub2_chk7_56
private theorem k13sub2_chk8_19 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 478953 (.n (.n klTree13_c6_657 klTree13_c6_658 klTree13_c6_659) (.n klTree13_c6_660 klTree13_c6_661 klTree13_c6_662) (.n klTree13_c6_663 klTree13_c6_664 klTree13_c6_665)) = true :=
  klFastCheck_node k13sub2_chk7_57 k13sub2_chk7_58 k13sub2_chk7_59
private theorem k13sub2_chk8_20 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 485514 (.n (.n klTree13_c6_666 klTree13_c6_667 klTree13_c6_668) (.n klTree13_c6_669 klTree13_c6_670 klTree13_c6_671) (.n klTree13_c6_672 klTree13_c6_673 klTree13_c6_674)) = true :=
  klFastCheck_node k13sub2_chk7_60 k13sub2_chk7_61 k13sub2_chk7_62
private theorem k13sub2_chk8_21 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 492075 (.n (.n klTree13_c6_675 klTree13_c6_676 klTree13_c6_677) (.n klTree13_c6_678 klTree13_c6_679 klTree13_c6_680) (.n klTree13_c6_681 klTree13_c6_682 klTree13_c6_683)) = true :=
  klFastCheck_node k13sub2_chk7_63 k13sub2_chk7_64 k13sub2_chk7_65
private theorem k13sub2_chk8_22 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 498636 (.n (.n klTree13_c6_684 klTree13_c6_685 klTree13_c6_686) (.n klTree13_c6_687 klTree13_c6_688 klTree13_c6_689) (.n klTree13_c6_690 klTree13_c6_691 klTree13_c6_692)) = true :=
  klFastCheck_node k13sub2_chk7_66 k13sub2_chk7_67 k13sub2_chk7_68
private theorem k13sub2_chk8_23 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 505197 (.n (.n klTree13_c6_693 klTree13_c6_694 klTree13_c6_695) (.n klTree13_c6_696 klTree13_c6_697 klTree13_c6_698) (.n klTree13_c6_699 klTree13_c6_700 klTree13_c6_701)) = true :=
  klFastCheck_node k13sub2_chk7_69 k13sub2_chk7_70 k13sub2_chk7_71
private theorem k13sub2_chk8_24 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 511758 (.n (.n klTree13_c6_702 klTree13_c6_703 klTree13_c6_704) (.n klTree13_c6_705 klTree13_c6_706 klTree13_c6_707) (.n klTree13_c6_708 klTree13_c6_709 klTree13_c6_710)) = true :=
  klFastCheck_node k13sub2_chk7_72 k13sub2_chk7_73 k13sub2_chk7_74
private theorem k13sub2_chk8_25 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 518319 (.n (.n klTree13_c6_711 klTree13_c6_712 klTree13_c6_713) (.n klTree13_c6_714 klTree13_c6_715 klTree13_c6_716) (.n klTree13_c6_717 klTree13_c6_718 klTree13_c6_719)) = true :=
  klFastCheck_node k13sub2_chk7_75 k13sub2_chk7_76 k13sub2_chk7_77
private theorem k13sub2_chk8_26 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 524880 (.n (.n klTree13_c6_720 klTree13_c6_721 klTree13_c6_722) (.n klTree13_c6_723 klTree13_c6_724 klTree13_c6_725) (.n klTree13_c6_726 klTree13_c6_727 klTree13_c6_728)) = true :=
  klFastCheck_node k13sub2_chk7_78 k13sub2_chk7_79 k13sub2_chk7_80
private theorem k13sub2_chk9_0 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 9 354294 (.n (.n (.n klTree13_c6_486 klTree13_c6_487 klTree13_c6_488) (.n klTree13_c6_489 klTree13_c6_490 klTree13_c6_491) (.n klTree13_c6_492 klTree13_c6_493 klTree13_c6_494)) (.n (.n klTree13_c6_495 klTree13_c6_496 klTree13_c6_497) (.n klTree13_c6_498 klTree13_c6_499 klTree13_c6_500) (.n klTree13_c6_501 klTree13_c6_502 klTree13_c6_503)) (.n (.n klTree13_c6_504 klTree13_c6_505 klTree13_c6_506) (.n klTree13_c6_507 klTree13_c6_508 klTree13_c6_509) (.n klTree13_c6_510 klTree13_c6_511 klTree13_c6_512))) = true :=
  klFastCheck_node k13sub2_chk8_0 k13sub2_chk8_1 k13sub2_chk8_2
private theorem k13sub2_chk9_1 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 9 373977 (.n (.n (.n klTree13_c6_513 klTree13_c6_514 klTree13_c6_515) (.n klTree13_c6_516 klTree13_c6_517 klTree13_c6_518) (.n klTree13_c6_519 klTree13_c6_520 klTree13_c6_521)) (.n (.n klTree13_c6_522 klTree13_c6_523 klTree13_c6_524) (.n klTree13_c6_525 klTree13_c6_526 klTree13_c6_527) (.n klTree13_c6_528 klTree13_c6_529 klTree13_c6_530)) (.n (.n klTree13_c6_531 klTree13_c6_532 klTree13_c6_533) (.n klTree13_c6_534 klTree13_c6_535 klTree13_c6_536) (.n klTree13_c6_537 klTree13_c6_538 klTree13_c6_539))) = true :=
  klFastCheck_node k13sub2_chk8_3 k13sub2_chk8_4 k13sub2_chk8_5
private theorem k13sub2_chk9_2 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 9 393660 (.n (.n (.n klTree13_c6_540 klTree13_c6_541 klTree13_c6_542) (.n klTree13_c6_543 klTree13_c6_544 klTree13_c6_545) (.n klTree13_c6_546 klTree13_c6_547 klTree13_c6_548)) (.n (.n klTree13_c6_549 klTree13_c6_550 klTree13_c6_551) (.n klTree13_c6_552 klTree13_c6_553 klTree13_c6_554) (.n klTree13_c6_555 klTree13_c6_556 klTree13_c6_557)) (.n (.n klTree13_c6_558 klTree13_c6_559 klTree13_c6_560) (.n klTree13_c6_561 klTree13_c6_562 klTree13_c6_563) (.n klTree13_c6_564 klTree13_c6_565 klTree13_c6_566))) = true :=
  klFastCheck_node k13sub2_chk8_6 k13sub2_chk8_7 k13sub2_chk8_8
private theorem k13sub2_chk9_3 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 9 413343 (.n (.n (.n klTree13_c6_567 klTree13_c6_568 klTree13_c6_569) (.n klTree13_c6_570 klTree13_c6_571 klTree13_c6_572) (.n klTree13_c6_573 klTree13_c6_574 klTree13_c6_575)) (.n (.n klTree13_c6_576 klTree13_c6_577 klTree13_c6_578) (.n klTree13_c6_579 klTree13_c6_580 klTree13_c6_581) (.n klTree13_c6_582 klTree13_c6_583 klTree13_c6_584)) (.n (.n klTree13_c6_585 klTree13_c6_586 klTree13_c6_587) (.n klTree13_c6_588 klTree13_c6_589 klTree13_c6_590) (.n klTree13_c6_591 klTree13_c6_592 klTree13_c6_593))) = true :=
  klFastCheck_node k13sub2_chk8_9 k13sub2_chk8_10 k13sub2_chk8_11
private theorem k13sub2_chk9_4 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 9 433026 (.n (.n (.n klTree13_c6_594 klTree13_c6_595 klTree13_c6_596) (.n klTree13_c6_597 klTree13_c6_598 klTree13_c6_599) (.n klTree13_c6_600 klTree13_c6_601 klTree13_c6_602)) (.n (.n klTree13_c6_603 klTree13_c6_604 klTree13_c6_605) (.n klTree13_c6_606 klTree13_c6_607 klTree13_c6_608) (.n klTree13_c6_609 klTree13_c6_610 klTree13_c6_611)) (.n (.n klTree13_c6_612 klTree13_c6_613 klTree13_c6_614) (.n klTree13_c6_615 klTree13_c6_616 klTree13_c6_617) (.n klTree13_c6_618 klTree13_c6_619 klTree13_c6_620))) = true :=
  klFastCheck_node k13sub2_chk8_12 k13sub2_chk8_13 k13sub2_chk8_14
private theorem k13sub2_chk9_5 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 9 452709 (.n (.n (.n klTree13_c6_621 klTree13_c6_622 klTree13_c6_623) (.n klTree13_c6_624 klTree13_c6_625 klTree13_c6_626) (.n klTree13_c6_627 klTree13_c6_628 klTree13_c6_629)) (.n (.n klTree13_c6_630 klTree13_c6_631 klTree13_c6_632) (.n klTree13_c6_633 klTree13_c6_634 klTree13_c6_635) (.n klTree13_c6_636 klTree13_c6_637 klTree13_c6_638)) (.n (.n klTree13_c6_639 klTree13_c6_640 klTree13_c6_641) (.n klTree13_c6_642 klTree13_c6_643 klTree13_c6_644) (.n klTree13_c6_645 klTree13_c6_646 klTree13_c6_647))) = true :=
  klFastCheck_node k13sub2_chk8_15 k13sub2_chk8_16 k13sub2_chk8_17
private theorem k13sub2_chk9_6 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 9 472392 (.n (.n (.n klTree13_c6_648 klTree13_c6_649 klTree13_c6_650) (.n klTree13_c6_651 klTree13_c6_652 klTree13_c6_653) (.n klTree13_c6_654 klTree13_c6_655 klTree13_c6_656)) (.n (.n klTree13_c6_657 klTree13_c6_658 klTree13_c6_659) (.n klTree13_c6_660 klTree13_c6_661 klTree13_c6_662) (.n klTree13_c6_663 klTree13_c6_664 klTree13_c6_665)) (.n (.n klTree13_c6_666 klTree13_c6_667 klTree13_c6_668) (.n klTree13_c6_669 klTree13_c6_670 klTree13_c6_671) (.n klTree13_c6_672 klTree13_c6_673 klTree13_c6_674))) = true :=
  klFastCheck_node k13sub2_chk8_18 k13sub2_chk8_19 k13sub2_chk8_20
private theorem k13sub2_chk9_7 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 9 492075 (.n (.n (.n klTree13_c6_675 klTree13_c6_676 klTree13_c6_677) (.n klTree13_c6_678 klTree13_c6_679 klTree13_c6_680) (.n klTree13_c6_681 klTree13_c6_682 klTree13_c6_683)) (.n (.n klTree13_c6_684 klTree13_c6_685 klTree13_c6_686) (.n klTree13_c6_687 klTree13_c6_688 klTree13_c6_689) (.n klTree13_c6_690 klTree13_c6_691 klTree13_c6_692)) (.n (.n klTree13_c6_693 klTree13_c6_694 klTree13_c6_695) (.n klTree13_c6_696 klTree13_c6_697 klTree13_c6_698) (.n klTree13_c6_699 klTree13_c6_700 klTree13_c6_701))) = true :=
  klFastCheck_node k13sub2_chk8_21 k13sub2_chk8_22 k13sub2_chk8_23
private theorem k13sub2_chk9_8 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 9 511758 (.n (.n (.n klTree13_c6_702 klTree13_c6_703 klTree13_c6_704) (.n klTree13_c6_705 klTree13_c6_706 klTree13_c6_707) (.n klTree13_c6_708 klTree13_c6_709 klTree13_c6_710)) (.n (.n klTree13_c6_711 klTree13_c6_712 klTree13_c6_713) (.n klTree13_c6_714 klTree13_c6_715 klTree13_c6_716) (.n klTree13_c6_717 klTree13_c6_718 klTree13_c6_719)) (.n (.n klTree13_c6_720 klTree13_c6_721 klTree13_c6_722) (.n klTree13_c6_723 klTree13_c6_724 klTree13_c6_725) (.n klTree13_c6_726 klTree13_c6_727 klTree13_c6_728))) = true :=
  klFastCheck_node k13sub2_chk8_24 k13sub2_chk8_25 k13sub2_chk8_26
private theorem k13sub2_chk10_0 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 10 354294 (.n (.n (.n (.n klTree13_c6_486 klTree13_c6_487 klTree13_c6_488) (.n klTree13_c6_489 klTree13_c6_490 klTree13_c6_491) (.n klTree13_c6_492 klTree13_c6_493 klTree13_c6_494)) (.n (.n klTree13_c6_495 klTree13_c6_496 klTree13_c6_497) (.n klTree13_c6_498 klTree13_c6_499 klTree13_c6_500) (.n klTree13_c6_501 klTree13_c6_502 klTree13_c6_503)) (.n (.n klTree13_c6_504 klTree13_c6_505 klTree13_c6_506) (.n klTree13_c6_507 klTree13_c6_508 klTree13_c6_509) (.n klTree13_c6_510 klTree13_c6_511 klTree13_c6_512))) (.n (.n (.n klTree13_c6_513 klTree13_c6_514 klTree13_c6_515) (.n klTree13_c6_516 klTree13_c6_517 klTree13_c6_518) (.n klTree13_c6_519 klTree13_c6_520 klTree13_c6_521)) (.n (.n klTree13_c6_522 klTree13_c6_523 klTree13_c6_524) (.n klTree13_c6_525 klTree13_c6_526 klTree13_c6_527) (.n klTree13_c6_528 klTree13_c6_529 klTree13_c6_530)) (.n (.n klTree13_c6_531 klTree13_c6_532 klTree13_c6_533) (.n klTree13_c6_534 klTree13_c6_535 klTree13_c6_536) (.n klTree13_c6_537 klTree13_c6_538 klTree13_c6_539))) (.n (.n (.n klTree13_c6_540 klTree13_c6_541 klTree13_c6_542) (.n klTree13_c6_543 klTree13_c6_544 klTree13_c6_545) (.n klTree13_c6_546 klTree13_c6_547 klTree13_c6_548)) (.n (.n klTree13_c6_549 klTree13_c6_550 klTree13_c6_551) (.n klTree13_c6_552 klTree13_c6_553 klTree13_c6_554) (.n klTree13_c6_555 klTree13_c6_556 klTree13_c6_557)) (.n (.n klTree13_c6_558 klTree13_c6_559 klTree13_c6_560) (.n klTree13_c6_561 klTree13_c6_562 klTree13_c6_563) (.n klTree13_c6_564 klTree13_c6_565 klTree13_c6_566)))) = true :=
  klFastCheck_node k13sub2_chk9_0 k13sub2_chk9_1 k13sub2_chk9_2
private theorem k13sub2_chk10_1 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 10 413343 (.n (.n (.n (.n klTree13_c6_567 klTree13_c6_568 klTree13_c6_569) (.n klTree13_c6_570 klTree13_c6_571 klTree13_c6_572) (.n klTree13_c6_573 klTree13_c6_574 klTree13_c6_575)) (.n (.n klTree13_c6_576 klTree13_c6_577 klTree13_c6_578) (.n klTree13_c6_579 klTree13_c6_580 klTree13_c6_581) (.n klTree13_c6_582 klTree13_c6_583 klTree13_c6_584)) (.n (.n klTree13_c6_585 klTree13_c6_586 klTree13_c6_587) (.n klTree13_c6_588 klTree13_c6_589 klTree13_c6_590) (.n klTree13_c6_591 klTree13_c6_592 klTree13_c6_593))) (.n (.n (.n klTree13_c6_594 klTree13_c6_595 klTree13_c6_596) (.n klTree13_c6_597 klTree13_c6_598 klTree13_c6_599) (.n klTree13_c6_600 klTree13_c6_601 klTree13_c6_602)) (.n (.n klTree13_c6_603 klTree13_c6_604 klTree13_c6_605) (.n klTree13_c6_606 klTree13_c6_607 klTree13_c6_608) (.n klTree13_c6_609 klTree13_c6_610 klTree13_c6_611)) (.n (.n klTree13_c6_612 klTree13_c6_613 klTree13_c6_614) (.n klTree13_c6_615 klTree13_c6_616 klTree13_c6_617) (.n klTree13_c6_618 klTree13_c6_619 klTree13_c6_620))) (.n (.n (.n klTree13_c6_621 klTree13_c6_622 klTree13_c6_623) (.n klTree13_c6_624 klTree13_c6_625 klTree13_c6_626) (.n klTree13_c6_627 klTree13_c6_628 klTree13_c6_629)) (.n (.n klTree13_c6_630 klTree13_c6_631 klTree13_c6_632) (.n klTree13_c6_633 klTree13_c6_634 klTree13_c6_635) (.n klTree13_c6_636 klTree13_c6_637 klTree13_c6_638)) (.n (.n klTree13_c6_639 klTree13_c6_640 klTree13_c6_641) (.n klTree13_c6_642 klTree13_c6_643 klTree13_c6_644) (.n klTree13_c6_645 klTree13_c6_646 klTree13_c6_647)))) = true :=
  klFastCheck_node k13sub2_chk9_3 k13sub2_chk9_4 k13sub2_chk9_5
private theorem k13sub2_chk10_2 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 10 472392 (.n (.n (.n (.n klTree13_c6_648 klTree13_c6_649 klTree13_c6_650) (.n klTree13_c6_651 klTree13_c6_652 klTree13_c6_653) (.n klTree13_c6_654 klTree13_c6_655 klTree13_c6_656)) (.n (.n klTree13_c6_657 klTree13_c6_658 klTree13_c6_659) (.n klTree13_c6_660 klTree13_c6_661 klTree13_c6_662) (.n klTree13_c6_663 klTree13_c6_664 klTree13_c6_665)) (.n (.n klTree13_c6_666 klTree13_c6_667 klTree13_c6_668) (.n klTree13_c6_669 klTree13_c6_670 klTree13_c6_671) (.n klTree13_c6_672 klTree13_c6_673 klTree13_c6_674))) (.n (.n (.n klTree13_c6_675 klTree13_c6_676 klTree13_c6_677) (.n klTree13_c6_678 klTree13_c6_679 klTree13_c6_680) (.n klTree13_c6_681 klTree13_c6_682 klTree13_c6_683)) (.n (.n klTree13_c6_684 klTree13_c6_685 klTree13_c6_686) (.n klTree13_c6_687 klTree13_c6_688 klTree13_c6_689) (.n klTree13_c6_690 klTree13_c6_691 klTree13_c6_692)) (.n (.n klTree13_c6_693 klTree13_c6_694 klTree13_c6_695) (.n klTree13_c6_696 klTree13_c6_697 klTree13_c6_698) (.n klTree13_c6_699 klTree13_c6_700 klTree13_c6_701))) (.n (.n (.n klTree13_c6_702 klTree13_c6_703 klTree13_c6_704) (.n klTree13_c6_705 klTree13_c6_706 klTree13_c6_707) (.n klTree13_c6_708 klTree13_c6_709 klTree13_c6_710)) (.n (.n klTree13_c6_711 klTree13_c6_712 klTree13_c6_713) (.n klTree13_c6_714 klTree13_c6_715 klTree13_c6_716) (.n klTree13_c6_717 klTree13_c6_718 klTree13_c6_719)) (.n (.n klTree13_c6_720 klTree13_c6_721 klTree13_c6_722) (.n klTree13_c6_723 klTree13_c6_724 klTree13_c6_725) (.n klTree13_c6_726 klTree13_c6_727 klTree13_c6_728)))) = true :=
  klFastCheck_node k13sub2_chk9_6 k13sub2_chk9_7 k13sub2_chk9_8

/-- Verified `2`-step Krasikov–Lagarias difference inequality across Subtree `2` (`i ∈ [354,294..531,440]`, `177,147` states). -/
theorem klTree13_sub2_check :
    klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 11 354294 klTree13_sub2 = true :=
  klFastCheck_node k13sub2_chk10_0 k13sub2_chk10_1 k13sub2_chk10_2

end Subtree2Check

/-!
## 2. Full `K = 13` Root Check & Unconditional `γ = 43 / 50 = 0.860` Lower Bounds
-/

section Mod1594323

/-- Complete verified `2`-step Krasikov–Lagarias difference inequality across all `531,441` states (`mod 3^13 = 1,594,323`). -/
theorem klTree13_check :
    klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 12 0 klTree13 = true :=
  klFastCheck_node klTree13_sub0_check klTree13_sub1_check klTree13_sub2_check

/-- Verified `K = 13` (`mod 1,594,323`, `531,441` states, `γ = 43 / 50 = 0.860`) polynomial lower bound (`0` `Real` inside proof). -/
theorem piOne_lower_bound_eighty_six_hundredths_nat :
    ∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ^ 43 ≤ C * (piOne X) ^ 50 :=
  klCertNatOfFastCheck klParams13 klTree13 klWt13 klParams13_valid
    (klTree_root_zipMin3 11 klTree13_sub0 klTree13_sub1 klTree13_sub2 klWt13 klTree13_zip_ok)
    klTree13_check rfl rfl rfl rfl rfl

/-- Verified `K = 13` (`γ = 43 / 50 = 0.860`) `Real.rpow` asymptotic lower bound. -/
theorem piOne_lower_bound_eighty_six_hundredths_real :
    ∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ (43 / 50 : ℝ) ≤ (piOne X : ℝ) :=
  klCertRealOfNat (by decide) (43 / 50 : ℝ) (by simp) piOne_lower_bound_eighty_six_hundredths_nat

end Mod1594323

/-!
## 3. Master Capstone (`γ = 43 / 50 = 0.860` & Full Ladder `0.81 -> 0.86`)
-/

section EightySixHundredthsMaster

/-- **Master Capstone (`K = 13`, Breaking `0.84` by `+0.020` -> `γ = 43 / 50 = 0.860`)**:
Unconditionally certifies `π₁(x) ≥ c · x^{43/50}` (`0.860`) purely in `ℕ`/`ℚ` (`+ Real.rpow`
corollary) alongside small-`x` convergence (`π₁(x) = x` for `x ≤ 100`) and the complete
verified ladder `0.81 -> 0.82 -> 0.84 -> 0.85 -> 0.852 -> 0.86`. -/
theorem krasikov_lagarias_eighty_six_hundredths_master :
    (∀ x, x ≤ 100 → piOne x = x) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ^ 81 ≤ C * (piOne X) ^ 100) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ (81 / 100 : ℝ) ≤ (piOne X : ℝ)) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ^ 41 ≤ C * (piOne X) ^ 50) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ (41 / 50 : ℝ) ≤ (piOne X : ℝ)) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ^ 21 ≤ C * (piOne X) ^ 25) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ (21 / 25 : ℝ) ≤ (piOne X : ℝ)) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ^ 17 ≤ C * (piOne X) ^ 20) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ (17 / 20 : ℝ) ≤ (piOne X : ℝ)) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ^ 213 ≤ C * (piOne X) ^ 250) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ (213 / 250 : ℝ) ≤ (piOne X : ℝ)) ∧
    (∃ C : ℕ, 0 < C ∧ ∀ X : ℕ, 1 ≤ X → X ^ 43 ≤ C * (piOne X) ^ 50) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ X : ℕ, 1 ≤ X → c * (X : ℝ) ^ (43 / 50 : ℝ) ≤ (piOne X : ℝ)) :=
  ⟨piOne_eq_self_le_100,
    piOne_lower_bound_eighty_one_hundredths_nat,
    piOne_lower_bound_eighty_one_hundredths_real,
    piOne_lower_bound_eighty_two_hundredths_nat,
    piOne_lower_bound_eighty_two_hundredths_real,
    piOne_lower_bound_eighty_four_hundredths_nat,
    piOne_lower_bound_eighty_four_hundredths_real,
    piOne_lower_bound_eighty_five_hundredths_nat,
    piOne_lower_bound_eighty_five_hundredths_real,
    piOne_lower_bound_two_hundred_thirteen_two_fiftieths_nat,
    piOne_lower_bound_two_hundred_thirteen_two_fiftieths_real,
    piOne_lower_bound_eighty_six_hundredths_nat,
    piOne_lower_bound_eighty_six_hundredths_real⟩

end EightySixHundredthsMaster

end
