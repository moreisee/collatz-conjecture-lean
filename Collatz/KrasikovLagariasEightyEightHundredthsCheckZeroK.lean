module

public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeZero
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeTwo

/-!
# Krasikov–Lagarias `γ = 22/25 = 0.880` Check Shard `ZeroK`

Kernel-verified `klMinCheckSub0` leaf-inequality shard covering `2` depth-3 subtrees
(`p202`, `p210`; `63,846` leaves) of `klMinTree880_t0`.
-/

@[expose] public section

private theorem chk_klMinTree880_t0_b2_c273 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 20 klMinTree880_t0_b2_c273 = true := rfl

private theorem chk_klMinTree880_t0_b2_c274 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 749 klMinTree880_t0_b2_c274 = true := rfl

private theorem chk_klMinTree880_t0_b2_c275 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 2936 klMinTree880_t0_b2_c275 = true := rfl

private theorem chk_klMinTree880_t0_b2_c276 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 5123 klMinTree880_t0_b2_c276 = true := rfl

private theorem chk_klMinTree880_t0_b2_n277 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 749 klMinTree880_t0_b2_n277 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c274 chk_klMinTree880_t0_b2_c275 chk_klMinTree880_t0_b2_c276

private theorem chk_klMinTree880_t0_b2_c278 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1478 klMinTree880_t0_b2_c278 = true := rfl

private theorem chk_klMinTree880_t0_b2_n279 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 20 klMinTree880_t0_b2_n279 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c273 chk_klMinTree880_t0_b2_n277 chk_klMinTree880_t0_b2_c278

private theorem chk_klMinTree880_t0_b2_c280 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 263 klMinTree880_t0_b2_c280 = true := rfl

private theorem chk_klMinTree880_t0_b2_c281 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 992 klMinTree880_t0_b2_c281 = true := rfl

private theorem chk_klMinTree880_t0_b2_c282 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1721 klMinTree880_t0_b2_c282 = true := rfl

private theorem chk_klMinTree880_t0_b2_n283 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 263 klMinTree880_t0_b2_n283 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c280 chk_klMinTree880_t0_b2_c281 chk_klMinTree880_t0_b2_c282

private theorem chk_klMinTree880_t0_b2_c284 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 506 klMinTree880_t0_b2_c284 = true := rfl

private theorem chk_klMinTree880_t0_b2_c285 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1235 klMinTree880_t0_b2_c285 = true := rfl

private theorem chk_klMinTree880_t0_b2_c286 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1964 klMinTree880_t0_b2_c286 = true := rfl

private theorem chk_klMinTree880_t0_b2_n287 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 506 klMinTree880_t0_b2_n287 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c284 chk_klMinTree880_t0_b2_c285 chk_klMinTree880_t0_b2_c286

private theorem chk_klMinTree880_t0_b2_n288 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 20 klMinTree880_t0_b2_n288 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n279 chk_klMinTree880_t0_b2_n283 chk_klMinTree880_t0_b2_n287

private theorem chk_klMinTree880_t0_b2_c289 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 101 klMinTree880_t0_b2_c289 = true := rfl

private theorem chk_klMinTree880_t0_b2_c290 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 2288 klMinTree880_t0_b2_c290 = true := rfl

private theorem chk_klMinTree880_t0_b2_c291 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 4475 klMinTree880_t0_b2_c291 = true := rfl

private theorem chk_klMinTree880_t0_b2_n292 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 101 klMinTree880_t0_b2_n292 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c289 chk_klMinTree880_t0_b2_c290 chk_klMinTree880_t0_b2_c291

private theorem chk_klMinTree880_t0_b2_c293 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 830 klMinTree880_t0_b2_c293 = true := rfl

private theorem chk_klMinTree880_t0_b2_c294 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 1559 klMinTree880_t0_b2_c294 = true := rfl

private theorem chk_klMinTree880_t0_b2_c295 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 3746 klMinTree880_t0_b2_c295 = true := rfl

private theorem chk_klMinTree880_t0_b2_c296 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 5933 klMinTree880_t0_b2_c296 = true := rfl

private theorem chk_klMinTree880_t0_b2_n297 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1559 klMinTree880_t0_b2_n297 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c294 chk_klMinTree880_t0_b2_c295 chk_klMinTree880_t0_b2_c296

private theorem chk_klMinTree880_t0_b2_n298 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 101 klMinTree880_t0_b2_n298 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n292 chk_klMinTree880_t0_b2_c293 chk_klMinTree880_t0_b2_n297

private theorem chk_klMinTree880_t0_b2_c299 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 344 klMinTree880_t0_b2_c299 = true := rfl

private theorem chk_klMinTree880_t0_b2_c300 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 2531 klMinTree880_t0_b2_c300 = true := rfl

private theorem chk_klMinTree880_t0_b2_c301 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 4718 klMinTree880_t0_b2_c301 = true := rfl

private theorem chk_klMinTree880_t0_b2_n302 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 344 klMinTree880_t0_b2_n302 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c299 chk_klMinTree880_t0_b2_c300 chk_klMinTree880_t0_b2_c301

private theorem chk_klMinTree880_t0_b2_c303 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1073 klMinTree880_t0_b2_c303 = true := rfl

private theorem chk_klMinTree880_t0_b2_c304 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1802 klMinTree880_t0_b2_c304 = true := rfl

private theorem chk_klMinTree880_t0_b2_n305 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 344 klMinTree880_t0_b2_n305 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n302 chk_klMinTree880_t0_b2_c303 chk_klMinTree880_t0_b2_c304

private theorem chk_klMinTree880_t0_b2_c306 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 587 klMinTree880_t0_b2_c306 = true := rfl

private theorem chk_klMinTree880_t0_b2_c307 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1316 klMinTree880_t0_b2_c307 = true := rfl

private theorem chk_klMinTree880_t0_b2_c308 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2045 klMinTree880_t0_b2_c308 = true := rfl

private theorem chk_klMinTree880_t0_b2_n309 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 587 klMinTree880_t0_b2_n309 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c306 chk_klMinTree880_t0_b2_c307 chk_klMinTree880_t0_b2_c308

private theorem chk_klMinTree880_t0_b2_n310 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 101 klMinTree880_t0_b2_n310 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n298 chk_klMinTree880_t0_b2_n305 chk_klMinTree880_t0_b2_n309

private theorem chk_klMinTree880_t0_b2_c311 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 182 klMinTree880_t0_b2_c311 = true := rfl

private theorem chk_klMinTree880_t0_b2_c312 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 911 klMinTree880_t0_b2_c312 = true := rfl

private theorem chk_klMinTree880_t0_b2_c313 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1640 klMinTree880_t0_b2_c313 = true := rfl

private theorem chk_klMinTree880_t0_b2_n314 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 182 klMinTree880_t0_b2_n314 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c311 chk_klMinTree880_t0_b2_c312 chk_klMinTree880_t0_b2_c313

private theorem chk_klMinTree880_t0_b2_c315 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 425 klMinTree880_t0_b2_c315 = true := rfl

private theorem chk_klMinTree880_t0_b2_c316 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 2612 klMinTree880_t0_b2_c316 = true := rfl

private theorem chk_klMinTree880_t0_b2_c317 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 4799 klMinTree880_t0_b2_c317 = true := rfl

private theorem chk_klMinTree880_t0_b2_n318 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 425 klMinTree880_t0_b2_n318 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c315 chk_klMinTree880_t0_b2_c316 chk_klMinTree880_t0_b2_c317

private theorem chk_klMinTree880_t0_b2_c319 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1154 klMinTree880_t0_b2_c319 = true := rfl

private theorem chk_klMinTree880_t0_b2_c320 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1883 klMinTree880_t0_b2_c320 = true := rfl

private theorem chk_klMinTree880_t0_b2_n321 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 425 klMinTree880_t0_b2_n321 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n318 chk_klMinTree880_t0_b2_c319 chk_klMinTree880_t0_b2_c320

private theorem chk_klMinTree880_t0_b2_c322 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 668 klMinTree880_t0_b2_c322 = true := rfl

private theorem chk_klMinTree880_t0_b2_c323 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1397 klMinTree880_t0_b2_c323 = true := rfl

private theorem chk_klMinTree880_t0_b2_c324 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2126 klMinTree880_t0_b2_c324 = true := rfl

private theorem chk_klMinTree880_t0_b2_n325 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 668 klMinTree880_t0_b2_n325 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c322 chk_klMinTree880_t0_b2_c323 chk_klMinTree880_t0_b2_c324

private theorem chk_klMinTree880_t0_b2_n326 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 182 klMinTree880_t0_b2_n326 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n314 chk_klMinTree880_t0_b2_n321 chk_klMinTree880_t0_b2_n325

private theorem chk_klMinTree880_t0_b2_n327 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 20 klMinTree880_t0_b2_n327 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n288 chk_klMinTree880_t0_b2_n310 chk_klMinTree880_t0_b2_n326

private theorem chk_klMinTree880_t0_b2_c328 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 47 klMinTree880_t0_b2_c328 = true := rfl

private theorem chk_klMinTree880_t0_b2_c329 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 776 klMinTree880_t0_b2_c329 = true := rfl

private theorem chk_klMinTree880_t0_b2_c330 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1505 klMinTree880_t0_b2_c330 = true := rfl

private theorem chk_klMinTree880_t0_b2_n331 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 47 klMinTree880_t0_b2_n331 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c328 chk_klMinTree880_t0_b2_c329 chk_klMinTree880_t0_b2_c330

private theorem chk_klMinTree880_t0_b2_c332 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 290 klMinTree880_t0_b2_c332 = true := rfl

private theorem chk_klMinTree880_t0_b2_c333 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1019 klMinTree880_t0_b2_c333 = true := rfl

private theorem chk_klMinTree880_t0_b2_c334 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 1748 klMinTree880_t0_b2_c334 = true := rfl

private theorem chk_klMinTree880_t0_b2_c335 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 3935 klMinTree880_t0_b2_c335 = true := rfl

private theorem chk_klMinTree880_t0_b2_c336 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 6122 klMinTree880_t0_b2_c336 = true := rfl

private theorem chk_klMinTree880_t0_b2_n337 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1748 klMinTree880_t0_b2_n337 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c334 chk_klMinTree880_t0_b2_c335 chk_klMinTree880_t0_b2_c336

private theorem chk_klMinTree880_t0_b2_n338 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 290 klMinTree880_t0_b2_n338 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c332 chk_klMinTree880_t0_b2_c333 chk_klMinTree880_t0_b2_n337

private theorem chk_klMinTree880_t0_b2_c339 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 533 klMinTree880_t0_b2_c339 = true := rfl

private theorem chk_klMinTree880_t0_b2_c340 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1262 klMinTree880_t0_b2_c340 = true := rfl

private theorem chk_klMinTree880_t0_b2_c341 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1991 klMinTree880_t0_b2_c341 = true := rfl

private theorem chk_klMinTree880_t0_b2_n342 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 533 klMinTree880_t0_b2_n342 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c339 chk_klMinTree880_t0_b2_c340 chk_klMinTree880_t0_b2_c341

private theorem chk_klMinTree880_t0_b2_n343 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 47 klMinTree880_t0_b2_n343 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n331 chk_klMinTree880_t0_b2_n338 chk_klMinTree880_t0_b2_n342

private theorem chk_klMinTree880_t0_b2_c344 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 128 klMinTree880_t0_b2_c344 = true := rfl

private theorem chk_klMinTree880_t0_b2_c345 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 857 klMinTree880_t0_b2_c345 = true := rfl

private theorem chk_klMinTree880_t0_b2_c346 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1586 klMinTree880_t0_b2_c346 = true := rfl

private theorem chk_klMinTree880_t0_b2_n347 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 128 klMinTree880_t0_b2_n347 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c344 chk_klMinTree880_t0_b2_c345 chk_klMinTree880_t0_b2_c346

private theorem chk_klMinTree880_t0_b2_c348 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 371 klMinTree880_t0_b2_c348 = true := rfl

private theorem chk_klMinTree880_t0_b2_c349 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1100 klMinTree880_t0_b2_c349 = true := rfl

private theorem chk_klMinTree880_t0_b2_c350 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1829 klMinTree880_t0_b2_c350 = true := rfl

private theorem chk_klMinTree880_t0_b2_n351 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 371 klMinTree880_t0_b2_n351 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c348 chk_klMinTree880_t0_b2_c349 chk_klMinTree880_t0_b2_c350

private theorem chk_klMinTree880_t0_b2_c352 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 614 klMinTree880_t0_b2_c352 = true := rfl

private theorem chk_klMinTree880_t0_b2_c353 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 2801 klMinTree880_t0_b2_c353 = true := rfl

private theorem chk_klMinTree880_t0_b2_c354 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 4988 klMinTree880_t0_b2_c354 = true := rfl

private theorem chk_klMinTree880_t0_b2_n355 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 614 klMinTree880_t0_b2_n355 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c352 chk_klMinTree880_t0_b2_c353 chk_klMinTree880_t0_b2_c354

private theorem chk_klMinTree880_t0_b2_c356 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1343 klMinTree880_t0_b2_c356 = true := rfl

private theorem chk_klMinTree880_t0_b2_c357 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2072 klMinTree880_t0_b2_c357 = true := rfl

private theorem chk_klMinTree880_t0_b2_n358 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 614 klMinTree880_t0_b2_n358 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n355 chk_klMinTree880_t0_b2_c356 chk_klMinTree880_t0_b2_c357

private theorem chk_klMinTree880_t0_b2_n359 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 128 klMinTree880_t0_b2_n359 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n347 chk_klMinTree880_t0_b2_n351 chk_klMinTree880_t0_b2_n358

private theorem chk_klMinTree880_t0_b2_c360 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 209 klMinTree880_t0_b2_c360 = true := rfl

private theorem chk_klMinTree880_t0_b2_c361 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 938 klMinTree880_t0_b2_c361 = true := rfl

private theorem chk_klMinTree880_t0_b2_c362 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1667 klMinTree880_t0_b2_c362 = true := rfl

private theorem chk_klMinTree880_t0_b2_n363 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 209 klMinTree880_t0_b2_n363 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c360 chk_klMinTree880_t0_b2_c361 chk_klMinTree880_t0_b2_c362

private theorem chk_klMinTree880_t0_b2_c364 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 452 klMinTree880_t0_b2_c364 = true := rfl

private theorem chk_klMinTree880_t0_b2_c365 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1181 klMinTree880_t0_b2_c365 = true := rfl

private theorem chk_klMinTree880_t0_b2_c366 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1910 klMinTree880_t0_b2_c366 = true := rfl

private theorem chk_klMinTree880_t0_b2_n367 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 452 klMinTree880_t0_b2_n367 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c364 chk_klMinTree880_t0_b2_c365 chk_klMinTree880_t0_b2_c366

private theorem chk_klMinTree880_t0_b2_c368 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 695 klMinTree880_t0_b2_c368 = true := rfl

private theorem chk_klMinTree880_t0_b2_c369 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1424 klMinTree880_t0_b2_c369 = true := rfl

private theorem chk_klMinTree880_t0_b2_c370 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2153 klMinTree880_t0_b2_c370 = true := rfl

private theorem chk_klMinTree880_t0_b2_n371 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 695 klMinTree880_t0_b2_n371 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c368 chk_klMinTree880_t0_b2_c369 chk_klMinTree880_t0_b2_c370

private theorem chk_klMinTree880_t0_b2_n372 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 209 klMinTree880_t0_b2_n372 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n363 chk_klMinTree880_t0_b2_n367 chk_klMinTree880_t0_b2_n371

private theorem chk_klMinTree880_t0_b2_n373 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 47 klMinTree880_t0_b2_n373 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n343 chk_klMinTree880_t0_b2_n359 chk_klMinTree880_t0_b2_n372

private theorem chk_klMinTree880_t0_b2_c374 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 74 klMinTree880_t0_b2_c374 = true := rfl

private theorem chk_klMinTree880_t0_b2_c375 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 803 klMinTree880_t0_b2_c375 = true := rfl

private theorem chk_klMinTree880_t0_b2_c376 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1532 klMinTree880_t0_b2_c376 = true := rfl

private theorem chk_klMinTree880_t0_b2_n377 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 74 klMinTree880_t0_b2_n377 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c374 chk_klMinTree880_t0_b2_c375 chk_klMinTree880_t0_b2_c376

private theorem chk_klMinTree880_t0_b2_c378 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 317 klMinTree880_t0_b2_c378 = true := rfl

private theorem chk_klMinTree880_t0_b2_c379 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1046 klMinTree880_t0_b2_c379 = true := rfl

private theorem chk_klMinTree880_t0_b2_c380 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1775 klMinTree880_t0_b2_c380 = true := rfl

private theorem chk_klMinTree880_t0_b2_n381 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 317 klMinTree880_t0_b2_n381 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c378 chk_klMinTree880_t0_b2_c379 chk_klMinTree880_t0_b2_c380

private theorem chk_klMinTree880_t0_b2_c382 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 560 klMinTree880_t0_b2_c382 = true := rfl

private theorem chk_klMinTree880_t0_b2_c383 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1289 klMinTree880_t0_b2_c383 = true := rfl

private theorem chk_klMinTree880_t0_b2_c384 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2018 klMinTree880_t0_b2_c384 = true := rfl

private theorem chk_klMinTree880_t0_b2_n385 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 560 klMinTree880_t0_b2_n385 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c382 chk_klMinTree880_t0_b2_c383 chk_klMinTree880_t0_b2_c384

private theorem chk_klMinTree880_t0_b2_n386 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 74 klMinTree880_t0_b2_n386 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n377 chk_klMinTree880_t0_b2_n381 chk_klMinTree880_t0_b2_n385

private theorem chk_klMinTree880_t0_b2_c387 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 155 klMinTree880_t0_b2_c387 = true := rfl

private theorem chk_klMinTree880_t0_b2_c388 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 884 klMinTree880_t0_b2_c388 = true := rfl

private theorem chk_klMinTree880_t0_b2_c389 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1613 klMinTree880_t0_b2_c389 = true := rfl

private theorem chk_klMinTree880_t0_b2_n390 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 155 klMinTree880_t0_b2_n390 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c387 chk_klMinTree880_t0_b2_c388 chk_klMinTree880_t0_b2_c389

private theorem chk_klMinTree880_t0_b2_c391 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 398 klMinTree880_t0_b2_c391 = true := rfl

private theorem chk_klMinTree880_t0_b2_c392 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1127 klMinTree880_t0_b2_c392 = true := rfl

private theorem chk_klMinTree880_t0_b2_c393 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1856 klMinTree880_t0_b2_c393 = true := rfl

private theorem chk_klMinTree880_t0_b2_n394 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 398 klMinTree880_t0_b2_n394 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c391 chk_klMinTree880_t0_b2_c392 chk_klMinTree880_t0_b2_c393

private theorem chk_klMinTree880_t0_b2_c395 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 641 klMinTree880_t0_b2_c395 = true := rfl

private theorem chk_klMinTree880_t0_b2_c396 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1370 klMinTree880_t0_b2_c396 = true := rfl

private theorem chk_klMinTree880_t0_b2_c397 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2099 klMinTree880_t0_b2_c397 = true := rfl

private theorem chk_klMinTree880_t0_b2_n398 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 641 klMinTree880_t0_b2_n398 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c395 chk_klMinTree880_t0_b2_c396 chk_klMinTree880_t0_b2_c397

private theorem chk_klMinTree880_t0_b2_n399 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 155 klMinTree880_t0_b2_n399 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n390 chk_klMinTree880_t0_b2_n394 chk_klMinTree880_t0_b2_n398

private theorem chk_klMinTree880_t0_b2_c400 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 236 klMinTree880_t0_b2_c400 = true := rfl

private theorem chk_klMinTree880_t0_b2_c401 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 965 klMinTree880_t0_b2_c401 = true := rfl

private theorem chk_klMinTree880_t0_b2_c402 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1694 klMinTree880_t0_b2_c402 = true := rfl

private theorem chk_klMinTree880_t0_b2_n403 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 236 klMinTree880_t0_b2_n403 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c400 chk_klMinTree880_t0_b2_c401 chk_klMinTree880_t0_b2_c402

private theorem chk_klMinTree880_t0_b2_c404 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 479 klMinTree880_t0_b2_c404 = true := rfl

private theorem chk_klMinTree880_t0_b2_c405 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1208 klMinTree880_t0_b2_c405 = true := rfl

private theorem chk_klMinTree880_t0_b2_c406 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1937 klMinTree880_t0_b2_c406 = true := rfl

private theorem chk_klMinTree880_t0_b2_n407 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 479 klMinTree880_t0_b2_n407 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c404 chk_klMinTree880_t0_b2_c405 chk_klMinTree880_t0_b2_c406

private theorem chk_klMinTree880_t0_b2_c408 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 722 klMinTree880_t0_b2_c408 = true := rfl

private theorem chk_klMinTree880_t0_b2_c409 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 2909 klMinTree880_t0_b2_c409 = true := rfl

private theorem chk_klMinTree880_t0_b2_c410 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 5096 klMinTree880_t0_b2_c410 = true := rfl

private theorem chk_klMinTree880_t0_b2_n411 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 722 klMinTree880_t0_b2_n411 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c408 chk_klMinTree880_t0_b2_c409 chk_klMinTree880_t0_b2_c410

private theorem chk_klMinTree880_t0_b2_c412 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1451 klMinTree880_t0_b2_c412 = true := rfl

private theorem chk_klMinTree880_t0_b2_c413 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2180 klMinTree880_t0_b2_c413 = true := rfl

private theorem chk_klMinTree880_t0_b2_n414 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 722 klMinTree880_t0_b2_n414 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n411 chk_klMinTree880_t0_b2_c412 chk_klMinTree880_t0_b2_c413

private theorem chk_klMinTree880_t0_b2_n415 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 236 klMinTree880_t0_b2_n415 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n403 chk_klMinTree880_t0_b2_n407 chk_klMinTree880_t0_b2_n414

private theorem chk_klMinTree880_t0_b2_n416 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 74 klMinTree880_t0_b2_n416 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n386 chk_klMinTree880_t0_b2_n399 chk_klMinTree880_t0_b2_n415

private theorem chk_klMinTree880_t0_p202 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 20 klMinTree880_t0_p202 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n327 chk_klMinTree880_t0_b2_n373 chk_klMinTree880_t0_b2_n416

private theorem chk_klMinTree880_t0_b2_c417 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 5 klMinTree880_t0_b2_c417 = true := rfl

private theorem chk_klMinTree880_t0_b2_c418 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 734 klMinTree880_t0_b2_c418 = true := rfl

private theorem chk_klMinTree880_t0_b2_c419 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1463 klMinTree880_t0_b2_c419 = true := rfl

private theorem chk_klMinTree880_t0_b2_n420 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 5 klMinTree880_t0_b2_n420 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c417 chk_klMinTree880_t0_b2_c418 chk_klMinTree880_t0_b2_c419

private theorem chk_klMinTree880_t0_b2_c421 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 248 klMinTree880_t0_b2_c421 = true := rfl

private theorem chk_klMinTree880_t0_b2_c422 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 977 klMinTree880_t0_b2_c422 = true := rfl

private theorem chk_klMinTree880_t0_b2_c423 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1706 klMinTree880_t0_b2_c423 = true := rfl

private theorem chk_klMinTree880_t0_b2_n424 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 248 klMinTree880_t0_b2_n424 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c421 chk_klMinTree880_t0_b2_c422 chk_klMinTree880_t0_b2_c423

private theorem chk_klMinTree880_t0_b2_c425 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 491 klMinTree880_t0_b2_c425 = true := rfl

private theorem chk_klMinTree880_t0_b2_c426 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1220 klMinTree880_t0_b2_c426 = true := rfl

private theorem chk_klMinTree880_t0_b2_c427 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1949 klMinTree880_t0_b2_c427 = true := rfl

private theorem chk_klMinTree880_t0_b2_n428 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 491 klMinTree880_t0_b2_n428 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c425 chk_klMinTree880_t0_b2_c426 chk_klMinTree880_t0_b2_c427

private theorem chk_klMinTree880_t0_b2_n429 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 5 klMinTree880_t0_b2_n429 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n420 chk_klMinTree880_t0_b2_n424 chk_klMinTree880_t0_b2_n428

private theorem chk_klMinTree880_t0_b2_c430 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 86 klMinTree880_t0_b2_c430 = true := rfl

private theorem chk_klMinTree880_t0_b2_c431 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 815 klMinTree880_t0_b2_c431 = true := rfl

private theorem chk_klMinTree880_t0_b2_c432 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1544 klMinTree880_t0_b2_c432 = true := rfl

private theorem chk_klMinTree880_t0_b2_n433 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 86 klMinTree880_t0_b2_n433 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c430 chk_klMinTree880_t0_b2_c431 chk_klMinTree880_t0_b2_c432

private theorem chk_klMinTree880_t0_b2_c434 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 329 klMinTree880_t0_b2_c434 = true := rfl

private theorem chk_klMinTree880_t0_b2_c435 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1058 klMinTree880_t0_b2_c435 = true := rfl

private theorem chk_klMinTree880_t0_b2_c436 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1787 klMinTree880_t0_b2_c436 = true := rfl

private theorem chk_klMinTree880_t0_b2_n437 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 329 klMinTree880_t0_b2_n437 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c434 chk_klMinTree880_t0_b2_c435 chk_klMinTree880_t0_b2_c436

private theorem chk_klMinTree880_t0_b2_c438 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 572 klMinTree880_t0_b2_c438 = true := rfl

private theorem chk_klMinTree880_t0_b2_c439 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1301 klMinTree880_t0_b2_c439 = true := rfl

private theorem chk_klMinTree880_t0_b2_c440 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2030 klMinTree880_t0_b2_c440 = true := rfl

private theorem chk_klMinTree880_t0_b2_n441 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 572 klMinTree880_t0_b2_n441 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c438 chk_klMinTree880_t0_b2_c439 chk_klMinTree880_t0_b2_c440

private theorem chk_klMinTree880_t0_b2_n442 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 86 klMinTree880_t0_b2_n442 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n433 chk_klMinTree880_t0_b2_n437 chk_klMinTree880_t0_b2_n441

private theorem chk_klMinTree880_t0_b2_c443 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 167 klMinTree880_t0_b2_c443 = true := rfl

private theorem chk_klMinTree880_t0_b2_c444 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 896 klMinTree880_t0_b2_c444 = true := rfl

private theorem chk_klMinTree880_t0_b2_c445 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1625 klMinTree880_t0_b2_c445 = true := rfl

private theorem chk_klMinTree880_t0_b2_n446 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 167 klMinTree880_t0_b2_n446 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c443 chk_klMinTree880_t0_b2_c444 chk_klMinTree880_t0_b2_c445

private theorem chk_klMinTree880_t0_b2_c447 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 410 klMinTree880_t0_b2_c447 = true := rfl

private theorem chk_klMinTree880_t0_b2_c448 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1139 klMinTree880_t0_b2_c448 = true := rfl

private theorem chk_klMinTree880_t0_b2_c449 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1868 klMinTree880_t0_b2_c449 = true := rfl

private theorem chk_klMinTree880_t0_b2_n450 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 410 klMinTree880_t0_b2_n450 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c447 chk_klMinTree880_t0_b2_c448 chk_klMinTree880_t0_b2_c449

private theorem chk_klMinTree880_t0_b2_c451 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 653 klMinTree880_t0_b2_c451 = true := rfl

private theorem chk_klMinTree880_t0_b2_c452 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1382 klMinTree880_t0_b2_c452 = true := rfl

private theorem chk_klMinTree880_t0_b2_c453 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2111 klMinTree880_t0_b2_c453 = true := rfl

private theorem chk_klMinTree880_t0_b2_n454 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 653 klMinTree880_t0_b2_n454 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c451 chk_klMinTree880_t0_b2_c452 chk_klMinTree880_t0_b2_c453

private theorem chk_klMinTree880_t0_b2_n455 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 167 klMinTree880_t0_b2_n455 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n446 chk_klMinTree880_t0_b2_n450 chk_klMinTree880_t0_b2_n454

private theorem chk_klMinTree880_t0_b2_n456 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 5 klMinTree880_t0_b2_n456 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n429 chk_klMinTree880_t0_b2_n442 chk_klMinTree880_t0_b2_n455

private theorem chk_klMinTree880_t0_b2_c457 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 32 klMinTree880_t0_b2_c457 = true := rfl

private theorem chk_klMinTree880_t0_b2_c458 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 761 klMinTree880_t0_b2_c458 = true := rfl

private theorem chk_klMinTree880_t0_b2_c459 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1490 klMinTree880_t0_b2_c459 = true := rfl

private theorem chk_klMinTree880_t0_b2_n460 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 32 klMinTree880_t0_b2_n460 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c457 chk_klMinTree880_t0_b2_c458 chk_klMinTree880_t0_b2_c459

private theorem chk_klMinTree880_t0_b2_c461 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 275 klMinTree880_t0_b2_c461 = true := rfl

private theorem chk_klMinTree880_t0_b2_c462 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1004 klMinTree880_t0_b2_c462 = true := rfl

private theorem chk_klMinTree880_t0_b2_c463 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1733 klMinTree880_t0_b2_c463 = true := rfl

private theorem chk_klMinTree880_t0_b2_n464 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 275 klMinTree880_t0_b2_n464 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c461 chk_klMinTree880_t0_b2_c462 chk_klMinTree880_t0_b2_c463

private theorem chk_klMinTree880_t0_b2_c465 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 518 klMinTree880_t0_b2_c465 = true := rfl

private theorem chk_klMinTree880_t0_b2_c466 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1247 klMinTree880_t0_b2_c466 = true := rfl

private theorem chk_klMinTree880_t0_b2_c467 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1976 klMinTree880_t0_b2_c467 = true := rfl

private theorem chk_klMinTree880_t0_b2_n468 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 518 klMinTree880_t0_b2_n468 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c465 chk_klMinTree880_t0_b2_c466 chk_klMinTree880_t0_b2_c467

private theorem chk_klMinTree880_t0_b2_n469 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 32 klMinTree880_t0_b2_n469 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n460 chk_klMinTree880_t0_b2_n464 chk_klMinTree880_t0_b2_n468

private theorem chk_klMinTree880_t0_b2_c470 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 113 klMinTree880_t0_b2_c470 = true := rfl

private theorem chk_klMinTree880_t0_b2_c471 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 842 klMinTree880_t0_b2_c471 = true := rfl

private theorem chk_klMinTree880_t0_b2_c472 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1571 klMinTree880_t0_b2_c472 = true := rfl

private theorem chk_klMinTree880_t0_b2_n473 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 113 klMinTree880_t0_b2_n473 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c470 chk_klMinTree880_t0_b2_c471 chk_klMinTree880_t0_b2_c472

private theorem chk_klMinTree880_t0_b2_c474 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 356 klMinTree880_t0_b2_c474 = true := rfl

private theorem chk_klMinTree880_t0_b2_c475 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1085 klMinTree880_t0_b2_c475 = true := rfl

private theorem chk_klMinTree880_t0_b2_c476 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1814 klMinTree880_t0_b2_c476 = true := rfl

private theorem chk_klMinTree880_t0_b2_n477 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 356 klMinTree880_t0_b2_n477 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c474 chk_klMinTree880_t0_b2_c475 chk_klMinTree880_t0_b2_c476

private theorem chk_klMinTree880_t0_b2_c478 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 599 klMinTree880_t0_b2_c478 = true := rfl

private theorem chk_klMinTree880_t0_b2_c479 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1328 klMinTree880_t0_b2_c479 = true := rfl

private theorem chk_klMinTree880_t0_b2_c480 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2057 klMinTree880_t0_b2_c480 = true := rfl

private theorem chk_klMinTree880_t0_b2_n481 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 599 klMinTree880_t0_b2_n481 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c478 chk_klMinTree880_t0_b2_c479 chk_klMinTree880_t0_b2_c480

private theorem chk_klMinTree880_t0_b2_n482 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 113 klMinTree880_t0_b2_n482 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n473 chk_klMinTree880_t0_b2_n477 chk_klMinTree880_t0_b2_n481

private theorem chk_klMinTree880_t0_b2_c483 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 194 klMinTree880_t0_b2_c483 = true := rfl

private theorem chk_klMinTree880_t0_b2_c484 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 923 klMinTree880_t0_b2_c484 = true := rfl

private theorem chk_klMinTree880_t0_b2_c485 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1652 klMinTree880_t0_b2_c485 = true := rfl

private theorem chk_klMinTree880_t0_b2_n486 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 194 klMinTree880_t0_b2_n486 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c483 chk_klMinTree880_t0_b2_c484 chk_klMinTree880_t0_b2_c485

private theorem chk_klMinTree880_t0_b2_c487 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 437 klMinTree880_t0_b2_c487 = true := rfl

private theorem chk_klMinTree880_t0_b2_c488 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1166 klMinTree880_t0_b2_c488 = true := rfl

private theorem chk_klMinTree880_t0_b2_c489 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1895 klMinTree880_t0_b2_c489 = true := rfl

private theorem chk_klMinTree880_t0_b2_n490 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 437 klMinTree880_t0_b2_n490 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c487 chk_klMinTree880_t0_b2_c488 chk_klMinTree880_t0_b2_c489

private theorem chk_klMinTree880_t0_b2_c491 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 680 klMinTree880_t0_b2_c491 = true := rfl

private theorem chk_klMinTree880_t0_b2_c492 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1409 klMinTree880_t0_b2_c492 = true := rfl

private theorem chk_klMinTree880_t0_b2_c493 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2138 klMinTree880_t0_b2_c493 = true := rfl

private theorem chk_klMinTree880_t0_b2_n494 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 680 klMinTree880_t0_b2_n494 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c491 chk_klMinTree880_t0_b2_c492 chk_klMinTree880_t0_b2_c493

private theorem chk_klMinTree880_t0_b2_n495 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 194 klMinTree880_t0_b2_n495 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n486 chk_klMinTree880_t0_b2_n490 chk_klMinTree880_t0_b2_n494

private theorem chk_klMinTree880_t0_b2_n496 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 32 klMinTree880_t0_b2_n496 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n469 chk_klMinTree880_t0_b2_n482 chk_klMinTree880_t0_b2_n495

private theorem chk_klMinTree880_t0_b2_c497 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 59 klMinTree880_t0_b2_c497 = true := rfl

private theorem chk_klMinTree880_t0_b2_c498 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 788 klMinTree880_t0_b2_c498 = true := rfl

private theorem chk_klMinTree880_t0_b2_c499 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 1517 klMinTree880_t0_b2_c499 = true := rfl

private theorem chk_klMinTree880_t0_b2_c500 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 3704 klMinTree880_t0_b2_c500 = true := rfl

private theorem chk_klMinTree880_t0_b2_c501 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 5891 klMinTree880_t0_b2_c501 = true := rfl

private theorem chk_klMinTree880_t0_b2_n502 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1517 klMinTree880_t0_b2_n502 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c499 chk_klMinTree880_t0_b2_c500 chk_klMinTree880_t0_b2_c501

private theorem chk_klMinTree880_t0_b2_n503 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 59 klMinTree880_t0_b2_n503 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c497 chk_klMinTree880_t0_b2_c498 chk_klMinTree880_t0_b2_n502

private theorem chk_klMinTree880_t0_b2_c504 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 302 klMinTree880_t0_b2_c504 = true := rfl

private theorem chk_klMinTree880_t0_b2_c505 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1031 klMinTree880_t0_b2_c505 = true := rfl

private theorem chk_klMinTree880_t0_b2_c506 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1760 klMinTree880_t0_b2_c506 = true := rfl

private theorem chk_klMinTree880_t0_b2_n507 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 302 klMinTree880_t0_b2_n507 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c504 chk_klMinTree880_t0_b2_c505 chk_klMinTree880_t0_b2_c506

private theorem chk_klMinTree880_t0_b2_c508 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 545 klMinTree880_t0_b2_c508 = true := rfl

private theorem chk_klMinTree880_t0_b2_c509 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1274 klMinTree880_t0_b2_c509 = true := rfl

private theorem chk_klMinTree880_t0_b2_c510 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2003 klMinTree880_t0_b2_c510 = true := rfl

private theorem chk_klMinTree880_t0_b2_n511 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 545 klMinTree880_t0_b2_n511 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c508 chk_klMinTree880_t0_b2_c509 chk_klMinTree880_t0_b2_c510

private theorem chk_klMinTree880_t0_b2_n512 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 59 klMinTree880_t0_b2_n512 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n503 chk_klMinTree880_t0_b2_n507 chk_klMinTree880_t0_b2_n511

private theorem chk_klMinTree880_t0_b2_c513 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 140 klMinTree880_t0_b2_c513 = true := rfl

private theorem chk_klMinTree880_t0_b2_c514 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 869 klMinTree880_t0_b2_c514 = true := rfl

private theorem chk_klMinTree880_t0_b2_c515 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 3056 klMinTree880_t0_b2_c515 = true := rfl

private theorem chk_klMinTree880_t0_b2_c516 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 5243 klMinTree880_t0_b2_c516 = true := rfl

private theorem chk_klMinTree880_t0_b2_n517 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 869 klMinTree880_t0_b2_n517 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c514 chk_klMinTree880_t0_b2_c515 chk_klMinTree880_t0_b2_c516

private theorem chk_klMinTree880_t0_b2_c518 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1598 klMinTree880_t0_b2_c518 = true := rfl

private theorem chk_klMinTree880_t0_b2_n519 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 140 klMinTree880_t0_b2_n519 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c513 chk_klMinTree880_t0_b2_n517 chk_klMinTree880_t0_b2_c518

private theorem chk_klMinTree880_t0_b2_c520 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 383 klMinTree880_t0_b2_c520 = true := rfl

private theorem chk_klMinTree880_t0_b2_c521 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1112 klMinTree880_t0_b2_c521 = true := rfl

private theorem chk_klMinTree880_t0_b2_c522 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1841 klMinTree880_t0_b2_c522 = true := rfl

private theorem chk_klMinTree880_t0_b2_n523 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 383 klMinTree880_t0_b2_n523 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c520 chk_klMinTree880_t0_b2_c521 chk_klMinTree880_t0_b2_c522

private theorem chk_klMinTree880_t0_b2_c524 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 626 klMinTree880_t0_b2_c524 = true := rfl

private theorem chk_klMinTree880_t0_b2_c525 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1355 klMinTree880_t0_b2_c525 = true := rfl

private theorem chk_klMinTree880_t0_b2_c526 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2084 klMinTree880_t0_b2_c526 = true := rfl

private theorem chk_klMinTree880_t0_b2_n527 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 626 klMinTree880_t0_b2_n527 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c524 chk_klMinTree880_t0_b2_c525 chk_klMinTree880_t0_b2_c526

private theorem chk_klMinTree880_t0_b2_n528 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 140 klMinTree880_t0_b2_n528 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n519 chk_klMinTree880_t0_b2_n523 chk_klMinTree880_t0_b2_n527

private theorem chk_klMinTree880_t0_b2_c529 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 221 klMinTree880_t0_b2_c529 = true := rfl

private theorem chk_klMinTree880_t0_b2_c530 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 950 klMinTree880_t0_b2_c530 = true := rfl

private theorem chk_klMinTree880_t0_b2_c531 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1679 klMinTree880_t0_b2_c531 = true := rfl

private theorem chk_klMinTree880_t0_b2_n532 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 221 klMinTree880_t0_b2_n532 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c529 chk_klMinTree880_t0_b2_c530 chk_klMinTree880_t0_b2_c531

private theorem chk_klMinTree880_t0_b2_c533 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 464 klMinTree880_t0_b2_c533 = true := rfl

private theorem chk_klMinTree880_t0_b2_c534 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1193 klMinTree880_t0_b2_c534 = true := rfl

private theorem chk_klMinTree880_t0_b2_c535 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1922 klMinTree880_t0_b2_c535 = true := rfl

private theorem chk_klMinTree880_t0_b2_n536 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 464 klMinTree880_t0_b2_n536 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c533 chk_klMinTree880_t0_b2_c534 chk_klMinTree880_t0_b2_c535

private theorem chk_klMinTree880_t0_b2_c537 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 707 klMinTree880_t0_b2_c537 = true := rfl

private theorem chk_klMinTree880_t0_b2_c538 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1436 klMinTree880_t0_b2_c538 = true := rfl

private theorem chk_klMinTree880_t0_b2_c539 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2165 klMinTree880_t0_b2_c539 = true := rfl

private theorem chk_klMinTree880_t0_b2_n540 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 707 klMinTree880_t0_b2_n540 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_c537 chk_klMinTree880_t0_b2_c538 chk_klMinTree880_t0_b2_c539

private theorem chk_klMinTree880_t0_b2_n541 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 221 klMinTree880_t0_b2_n541 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n532 chk_klMinTree880_t0_b2_n536 chk_klMinTree880_t0_b2_n540

private theorem chk_klMinTree880_t0_b2_n542 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 59 klMinTree880_t0_b2_n542 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n512 chk_klMinTree880_t0_b2_n528 chk_klMinTree880_t0_b2_n541

private theorem chk_klMinTree880_t0_p210 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 5 klMinTree880_t0_p210 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b2_n456 chk_klMinTree880_t0_b2_n496 chk_klMinTree880_t0_b2_n542

/-- Verified `klMinCheckSub0` certificate shard `ZeroK` (`63,846` leaves). -/
theorem klMinTree880_checkZeroK :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 20 klMinTree880_t0_p202 = true ∧
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 5 klMinTree880_t0_p210 = true :=
  ⟨chk_klMinTree880_t0_p202, chk_klMinTree880_t0_p210⟩

end
