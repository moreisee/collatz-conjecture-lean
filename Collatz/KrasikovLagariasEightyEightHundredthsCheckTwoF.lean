module

public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeZero
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeTwo

/-!
# Krasikov–Lagarias `γ = 22/25 = 0.880` Check Shard `TwoF`

Kernel-verified `klMinCheckSub2` leaf-inequality shard covering `2` depth-3 subtrees
(`p102`, `p110`; `59,200` leaves) of `klMinTree880_t2`.
-/

@[expose] public section

private theorem chk_klMinTree880_t2_b1_c252 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 19 klMinTree880_t2_b1_c252 = true := rfl

private theorem chk_klMinTree880_t2_b1_c253 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 748 klMinTree880_t2_b1_c253 = true := rfl

private theorem chk_klMinTree880_t2_b1_c254 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1477 klMinTree880_t2_b1_c254 = true := rfl

private theorem chk_klMinTree880_t2_b1_n255 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 19 klMinTree880_t2_b1_n255 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c252 chk_klMinTree880_t2_b1_c253 chk_klMinTree880_t2_b1_c254

private theorem chk_klMinTree880_t2_b1_c256 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 262 klMinTree880_t2_b1_c256 = true := rfl

private theorem chk_klMinTree880_t2_b1_c257 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 991 klMinTree880_t2_b1_c257 = true := rfl

private theorem chk_klMinTree880_t2_b1_c258 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1720 klMinTree880_t2_b1_c258 = true := rfl

private theorem chk_klMinTree880_t2_b1_n259 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 262 klMinTree880_t2_b1_n259 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c256 chk_klMinTree880_t2_b1_c257 chk_klMinTree880_t2_b1_c258

private theorem chk_klMinTree880_t2_b1_c260 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 505 klMinTree880_t2_b1_c260 = true := rfl

private theorem chk_klMinTree880_t2_b1_c261 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1234 klMinTree880_t2_b1_c261 = true := rfl

private theorem chk_klMinTree880_t2_b1_c262 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1963 klMinTree880_t2_b1_c262 = true := rfl

private theorem chk_klMinTree880_t2_b1_n263 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 505 klMinTree880_t2_b1_n263 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c260 chk_klMinTree880_t2_b1_c261 chk_klMinTree880_t2_b1_c262

private theorem chk_klMinTree880_t2_b1_n264 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 19 klMinTree880_t2_b1_n264 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n255 chk_klMinTree880_t2_b1_n259 chk_klMinTree880_t2_b1_n263

private theorem chk_klMinTree880_t2_b1_c265 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 100 klMinTree880_t2_b1_c265 = true := rfl

private theorem chk_klMinTree880_t2_b1_c266 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 829 klMinTree880_t2_b1_c266 = true := rfl

private theorem chk_klMinTree880_t2_b1_c267 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1558 klMinTree880_t2_b1_c267 = true := rfl

private theorem chk_klMinTree880_t2_b1_n268 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 100 klMinTree880_t2_b1_n268 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c265 chk_klMinTree880_t2_b1_c266 chk_klMinTree880_t2_b1_c267

private theorem chk_klMinTree880_t2_b1_c269 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 343 klMinTree880_t2_b1_c269 = true := rfl

private theorem chk_klMinTree880_t2_b1_c270 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1072 klMinTree880_t2_b1_c270 = true := rfl

private theorem chk_klMinTree880_t2_b1_c271 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1801 klMinTree880_t2_b1_c271 = true := rfl

private theorem chk_klMinTree880_t2_b1_n272 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 343 klMinTree880_t2_b1_n272 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c269 chk_klMinTree880_t2_b1_c270 chk_klMinTree880_t2_b1_c271

private theorem chk_klMinTree880_t2_b1_c273 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 586 klMinTree880_t2_b1_c273 = true := rfl

private theorem chk_klMinTree880_t2_b1_c274 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1315 klMinTree880_t2_b1_c274 = true := rfl

private theorem chk_klMinTree880_t2_b1_c275 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2044 klMinTree880_t2_b1_c275 = true := rfl

private theorem chk_klMinTree880_t2_b1_n276 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 586 klMinTree880_t2_b1_n276 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c273 chk_klMinTree880_t2_b1_c274 chk_klMinTree880_t2_b1_c275

private theorem chk_klMinTree880_t2_b1_n277 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 100 klMinTree880_t2_b1_n277 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n268 chk_klMinTree880_t2_b1_n272 chk_klMinTree880_t2_b1_n276

private theorem chk_klMinTree880_t2_b1_c278 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 181 klMinTree880_t2_b1_c278 = true := rfl

private theorem chk_klMinTree880_t2_b1_c279 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 910 klMinTree880_t2_b1_c279 = true := rfl

private theorem chk_klMinTree880_t2_b1_c280 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1639 klMinTree880_t2_b1_c280 = true := rfl

private theorem chk_klMinTree880_t2_b1_n281 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 181 klMinTree880_t2_b1_n281 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c278 chk_klMinTree880_t2_b1_c279 chk_klMinTree880_t2_b1_c280

private theorem chk_klMinTree880_t2_b1_c282 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 424 klMinTree880_t2_b1_c282 = true := rfl

private theorem chk_klMinTree880_t2_b1_c283 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1153 klMinTree880_t2_b1_c283 = true := rfl

private theorem chk_klMinTree880_t2_b1_c284 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1882 klMinTree880_t2_b1_c284 = true := rfl

private theorem chk_klMinTree880_t2_b1_n285 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 424 klMinTree880_t2_b1_n285 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c282 chk_klMinTree880_t2_b1_c283 chk_klMinTree880_t2_b1_c284

private theorem chk_klMinTree880_t2_b1_c286 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 667 klMinTree880_t2_b1_c286 = true := rfl

private theorem chk_klMinTree880_t2_b1_c287 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1396 klMinTree880_t2_b1_c287 = true := rfl

private theorem chk_klMinTree880_t2_b1_c288 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2125 klMinTree880_t2_b1_c288 = true := rfl

private theorem chk_klMinTree880_t2_b1_n289 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 667 klMinTree880_t2_b1_n289 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c286 chk_klMinTree880_t2_b1_c287 chk_klMinTree880_t2_b1_c288

private theorem chk_klMinTree880_t2_b1_n290 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 181 klMinTree880_t2_b1_n290 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n281 chk_klMinTree880_t2_b1_n285 chk_klMinTree880_t2_b1_n289

private theorem chk_klMinTree880_t2_b1_n291 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 19 klMinTree880_t2_b1_n291 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n264 chk_klMinTree880_t2_b1_n277 chk_klMinTree880_t2_b1_n290

private theorem chk_klMinTree880_t2_b1_c292 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 46 klMinTree880_t2_b1_c292 = true := rfl

private theorem chk_klMinTree880_t2_b1_c293 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 775 klMinTree880_t2_b1_c293 = true := rfl

private theorem chk_klMinTree880_t2_b1_c294 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1504 klMinTree880_t2_b1_c294 = true := rfl

private theorem chk_klMinTree880_t2_b1_n295 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 46 klMinTree880_t2_b1_n295 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c292 chk_klMinTree880_t2_b1_c293 chk_klMinTree880_t2_b1_c294

private theorem chk_klMinTree880_t2_b1_c296 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 289 klMinTree880_t2_b1_c296 = true := rfl

private theorem chk_klMinTree880_t2_b1_c297 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1018 klMinTree880_t2_b1_c297 = true := rfl

private theorem chk_klMinTree880_t2_b1_c298 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1747 klMinTree880_t2_b1_c298 = true := rfl

private theorem chk_klMinTree880_t2_b1_n299 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 289 klMinTree880_t2_b1_n299 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c296 chk_klMinTree880_t2_b1_c297 chk_klMinTree880_t2_b1_c298

private theorem chk_klMinTree880_t2_b1_c300 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 532 klMinTree880_t2_b1_c300 = true := rfl

private theorem chk_klMinTree880_t2_b1_c301 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1261 klMinTree880_t2_b1_c301 = true := rfl

private theorem chk_klMinTree880_t2_b1_c302 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1990 klMinTree880_t2_b1_c302 = true := rfl

private theorem chk_klMinTree880_t2_b1_n303 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 532 klMinTree880_t2_b1_n303 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c300 chk_klMinTree880_t2_b1_c301 chk_klMinTree880_t2_b1_c302

private theorem chk_klMinTree880_t2_b1_n304 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 46 klMinTree880_t2_b1_n304 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n295 chk_klMinTree880_t2_b1_n299 chk_klMinTree880_t2_b1_n303

private theorem chk_klMinTree880_t2_b1_c305 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 127 klMinTree880_t2_b1_c305 = true := rfl

private theorem chk_klMinTree880_t2_b1_c306 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 856 klMinTree880_t2_b1_c306 = true := rfl

private theorem chk_klMinTree880_t2_b1_c307 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3043 klMinTree880_t2_b1_c307 = true := rfl

private theorem chk_klMinTree880_t2_b1_c308 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5230 klMinTree880_t2_b1_c308 = true := rfl

private theorem chk_klMinTree880_t2_b1_n309 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 856 klMinTree880_t2_b1_n309 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c306 chk_klMinTree880_t2_b1_c307 chk_klMinTree880_t2_b1_c308

private theorem chk_klMinTree880_t2_b1_c310 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1585 klMinTree880_t2_b1_c310 = true := rfl

private theorem chk_klMinTree880_t2_b1_n311 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 127 klMinTree880_t2_b1_n311 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c305 chk_klMinTree880_t2_b1_n309 chk_klMinTree880_t2_b1_c310

private theorem chk_klMinTree880_t2_b1_c312 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 370 klMinTree880_t2_b1_c312 = true := rfl

private theorem chk_klMinTree880_t2_b1_c313 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1099 klMinTree880_t2_b1_c313 = true := rfl

private theorem chk_klMinTree880_t2_b1_c314 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1828 klMinTree880_t2_b1_c314 = true := rfl

private theorem chk_klMinTree880_t2_b1_n315 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 370 klMinTree880_t2_b1_n315 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c312 chk_klMinTree880_t2_b1_c313 chk_klMinTree880_t2_b1_c314

private theorem chk_klMinTree880_t2_b1_c316 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 613 klMinTree880_t2_b1_c316 = true := rfl

private theorem chk_klMinTree880_t2_b1_c317 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1342 klMinTree880_t2_b1_c317 = true := rfl

private theorem chk_klMinTree880_t2_b1_c318 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2071 klMinTree880_t2_b1_c318 = true := rfl

private theorem chk_klMinTree880_t2_b1_n319 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 613 klMinTree880_t2_b1_n319 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c316 chk_klMinTree880_t2_b1_c317 chk_klMinTree880_t2_b1_c318

private theorem chk_klMinTree880_t2_b1_n320 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 127 klMinTree880_t2_b1_n320 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n311 chk_klMinTree880_t2_b1_n315 chk_klMinTree880_t2_b1_n319

private theorem chk_klMinTree880_t2_b1_c321 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 208 klMinTree880_t2_b1_c321 = true := rfl

private theorem chk_klMinTree880_t2_b1_c322 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 937 klMinTree880_t2_b1_c322 = true := rfl

private theorem chk_klMinTree880_t2_b1_c323 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1666 klMinTree880_t2_b1_c323 = true := rfl

private theorem chk_klMinTree880_t2_b1_n324 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 208 klMinTree880_t2_b1_n324 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c321 chk_klMinTree880_t2_b1_c322 chk_klMinTree880_t2_b1_c323

private theorem chk_klMinTree880_t2_b1_c325 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 451 klMinTree880_t2_b1_c325 = true := rfl

private theorem chk_klMinTree880_t2_b1_c326 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1180 klMinTree880_t2_b1_c326 = true := rfl

private theorem chk_klMinTree880_t2_b1_c327 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1909 klMinTree880_t2_b1_c327 = true := rfl

private theorem chk_klMinTree880_t2_b1_n328 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 451 klMinTree880_t2_b1_n328 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c325 chk_klMinTree880_t2_b1_c326 chk_klMinTree880_t2_b1_c327

private theorem chk_klMinTree880_t2_b1_c329 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 694 klMinTree880_t2_b1_c329 = true := rfl

private theorem chk_klMinTree880_t2_b1_c330 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1423 klMinTree880_t2_b1_c330 = true := rfl

private theorem chk_klMinTree880_t2_b1_c331 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2152 klMinTree880_t2_b1_c331 = true := rfl

private theorem chk_klMinTree880_t2_b1_n332 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 694 klMinTree880_t2_b1_n332 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c329 chk_klMinTree880_t2_b1_c330 chk_klMinTree880_t2_b1_c331

private theorem chk_klMinTree880_t2_b1_n333 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 208 klMinTree880_t2_b1_n333 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n324 chk_klMinTree880_t2_b1_n328 chk_klMinTree880_t2_b1_n332

private theorem chk_klMinTree880_t2_b1_n334 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 46 klMinTree880_t2_b1_n334 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n304 chk_klMinTree880_t2_b1_n320 chk_klMinTree880_t2_b1_n333

private theorem chk_klMinTree880_t2_b1_c335 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 73 klMinTree880_t2_b1_c335 = true := rfl

private theorem chk_klMinTree880_t2_b1_c336 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 802 klMinTree880_t2_b1_c336 = true := rfl

private theorem chk_klMinTree880_t2_b1_c337 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1531 klMinTree880_t2_b1_c337 = true := rfl

private theorem chk_klMinTree880_t2_b1_n338 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 73 klMinTree880_t2_b1_n338 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c335 chk_klMinTree880_t2_b1_c336 chk_klMinTree880_t2_b1_c337

private theorem chk_klMinTree880_t2_b1_c339 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 316 klMinTree880_t2_b1_c339 = true := rfl

private theorem chk_klMinTree880_t2_b1_c340 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1045 klMinTree880_t2_b1_c340 = true := rfl

private theorem chk_klMinTree880_t2_b1_c341 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1774 klMinTree880_t2_b1_c341 = true := rfl

private theorem chk_klMinTree880_t2_b1_n342 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 316 klMinTree880_t2_b1_n342 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c339 chk_klMinTree880_t2_b1_c340 chk_klMinTree880_t2_b1_c341

private theorem chk_klMinTree880_t2_b1_c343 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 559 klMinTree880_t2_b1_c343 = true := rfl

private theorem chk_klMinTree880_t2_b1_c344 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1288 klMinTree880_t2_b1_c344 = true := rfl

private theorem chk_klMinTree880_t2_b1_c345 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2017 klMinTree880_t2_b1_c345 = true := rfl

private theorem chk_klMinTree880_t2_b1_n346 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 559 klMinTree880_t2_b1_n346 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c343 chk_klMinTree880_t2_b1_c344 chk_klMinTree880_t2_b1_c345

private theorem chk_klMinTree880_t2_b1_n347 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 73 klMinTree880_t2_b1_n347 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n338 chk_klMinTree880_t2_b1_n342 chk_klMinTree880_t2_b1_n346

private theorem chk_klMinTree880_t2_b1_c348 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 154 klMinTree880_t2_b1_c348 = true := rfl

private theorem chk_klMinTree880_t2_b1_c349 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 883 klMinTree880_t2_b1_c349 = true := rfl

private theorem chk_klMinTree880_t2_b1_c350 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1612 klMinTree880_t2_b1_c350 = true := rfl

private theorem chk_klMinTree880_t2_b1_n351 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 154 klMinTree880_t2_b1_n351 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c348 chk_klMinTree880_t2_b1_c349 chk_klMinTree880_t2_b1_c350

private theorem chk_klMinTree880_t2_b1_c352 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 397 klMinTree880_t2_b1_c352 = true := rfl

private theorem chk_klMinTree880_t2_b1_c353 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1126 klMinTree880_t2_b1_c353 = true := rfl

private theorem chk_klMinTree880_t2_b1_c354 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1855 klMinTree880_t2_b1_c354 = true := rfl

private theorem chk_klMinTree880_t2_b1_n355 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 397 klMinTree880_t2_b1_n355 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c352 chk_klMinTree880_t2_b1_c353 chk_klMinTree880_t2_b1_c354

private theorem chk_klMinTree880_t2_b1_c356 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 640 klMinTree880_t2_b1_c356 = true := rfl

private theorem chk_klMinTree880_t2_b1_c357 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1369 klMinTree880_t2_b1_c357 = true := rfl

private theorem chk_klMinTree880_t2_b1_c358 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2098 klMinTree880_t2_b1_c358 = true := rfl

private theorem chk_klMinTree880_t2_b1_n359 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 640 klMinTree880_t2_b1_n359 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c356 chk_klMinTree880_t2_b1_c357 chk_klMinTree880_t2_b1_c358

private theorem chk_klMinTree880_t2_b1_n360 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 154 klMinTree880_t2_b1_n360 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n351 chk_klMinTree880_t2_b1_n355 chk_klMinTree880_t2_b1_n359

private theorem chk_klMinTree880_t2_b1_c361 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 235 klMinTree880_t2_b1_c361 = true := rfl

private theorem chk_klMinTree880_t2_b1_c362 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 964 klMinTree880_t2_b1_c362 = true := rfl

private theorem chk_klMinTree880_t2_b1_c363 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1693 klMinTree880_t2_b1_c363 = true := rfl

private theorem chk_klMinTree880_t2_b1_n364 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 235 klMinTree880_t2_b1_n364 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c361 chk_klMinTree880_t2_b1_c362 chk_klMinTree880_t2_b1_c363

private theorem chk_klMinTree880_t2_b1_c365 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 478 klMinTree880_t2_b1_c365 = true := rfl

private theorem chk_klMinTree880_t2_b1_c366 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1207 klMinTree880_t2_b1_c366 = true := rfl

private theorem chk_klMinTree880_t2_b1_c367 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1936 klMinTree880_t2_b1_c367 = true := rfl

private theorem chk_klMinTree880_t2_b1_n368 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 478 klMinTree880_t2_b1_n368 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c365 chk_klMinTree880_t2_b1_c366 chk_klMinTree880_t2_b1_c367

private theorem chk_klMinTree880_t2_b1_c369 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 721 klMinTree880_t2_b1_c369 = true := rfl

private theorem chk_klMinTree880_t2_b1_c370 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1450 klMinTree880_t2_b1_c370 = true := rfl

private theorem chk_klMinTree880_t2_b1_c371 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2179 klMinTree880_t2_b1_c371 = true := rfl

private theorem chk_klMinTree880_t2_b1_n372 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 721 klMinTree880_t2_b1_n372 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c369 chk_klMinTree880_t2_b1_c370 chk_klMinTree880_t2_b1_c371

private theorem chk_klMinTree880_t2_b1_n373 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 235 klMinTree880_t2_b1_n373 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n364 chk_klMinTree880_t2_b1_n368 chk_klMinTree880_t2_b1_n372

private theorem chk_klMinTree880_t2_b1_n374 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 73 klMinTree880_t2_b1_n374 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n347 chk_klMinTree880_t2_b1_n360 chk_klMinTree880_t2_b1_n373

private theorem chk_klMinTree880_t2_p102 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 19 klMinTree880_t2_p102 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n291 chk_klMinTree880_t2_b1_n334 chk_klMinTree880_t2_b1_n374

private theorem chk_klMinTree880_t2_b1_c375 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 4 klMinTree880_t2_b1_c375 = true := rfl

private theorem chk_klMinTree880_t2_b1_c376 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 733 klMinTree880_t2_b1_c376 = true := rfl

private theorem chk_klMinTree880_t2_b1_c377 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1462 klMinTree880_t2_b1_c377 = true := rfl

private theorem chk_klMinTree880_t2_b1_n378 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 4 klMinTree880_t2_b1_n378 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c375 chk_klMinTree880_t2_b1_c376 chk_klMinTree880_t2_b1_c377

private theorem chk_klMinTree880_t2_b1_c379 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 247 klMinTree880_t2_b1_c379 = true := rfl

private theorem chk_klMinTree880_t2_b1_c380 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 976 klMinTree880_t2_b1_c380 = true := rfl

private theorem chk_klMinTree880_t2_b1_c381 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1705 klMinTree880_t2_b1_c381 = true := rfl

private theorem chk_klMinTree880_t2_b1_n382 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 247 klMinTree880_t2_b1_n382 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c379 chk_klMinTree880_t2_b1_c380 chk_klMinTree880_t2_b1_c381

private theorem chk_klMinTree880_t2_b1_c383 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 490 klMinTree880_t2_b1_c383 = true := rfl

private theorem chk_klMinTree880_t2_b1_c384 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1219 klMinTree880_t2_b1_c384 = true := rfl

private theorem chk_klMinTree880_t2_b1_c385 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1948 klMinTree880_t2_b1_c385 = true := rfl

private theorem chk_klMinTree880_t2_b1_n386 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 490 klMinTree880_t2_b1_n386 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c383 chk_klMinTree880_t2_b1_c384 chk_klMinTree880_t2_b1_c385

private theorem chk_klMinTree880_t2_b1_n387 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 4 klMinTree880_t2_b1_n387 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n378 chk_klMinTree880_t2_b1_n382 chk_klMinTree880_t2_b1_n386

private theorem chk_klMinTree880_t2_b1_c388 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 85 klMinTree880_t2_b1_c388 = true := rfl

private theorem chk_klMinTree880_t2_b1_c389 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 814 klMinTree880_t2_b1_c389 = true := rfl

private theorem chk_klMinTree880_t2_b1_c390 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1543 klMinTree880_t2_b1_c390 = true := rfl

private theorem chk_klMinTree880_t2_b1_n391 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 85 klMinTree880_t2_b1_n391 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c388 chk_klMinTree880_t2_b1_c389 chk_klMinTree880_t2_b1_c390

private theorem chk_klMinTree880_t2_b1_c392 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 328 klMinTree880_t2_b1_c392 = true := rfl

private theorem chk_klMinTree880_t2_b1_c393 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1057 klMinTree880_t2_b1_c393 = true := rfl

private theorem chk_klMinTree880_t2_b1_c394 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1786 klMinTree880_t2_b1_c394 = true := rfl

private theorem chk_klMinTree880_t2_b1_n395 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 328 klMinTree880_t2_b1_n395 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c392 chk_klMinTree880_t2_b1_c393 chk_klMinTree880_t2_b1_c394

private theorem chk_klMinTree880_t2_b1_c396 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 571 klMinTree880_t2_b1_c396 = true := rfl

private theorem chk_klMinTree880_t2_b1_c397 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1300 klMinTree880_t2_b1_c397 = true := rfl

private theorem chk_klMinTree880_t2_b1_c398 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2029 klMinTree880_t2_b1_c398 = true := rfl

private theorem chk_klMinTree880_t2_b1_n399 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 571 klMinTree880_t2_b1_n399 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c396 chk_klMinTree880_t2_b1_c397 chk_klMinTree880_t2_b1_c398

private theorem chk_klMinTree880_t2_b1_n400 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 85 klMinTree880_t2_b1_n400 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n391 chk_klMinTree880_t2_b1_n395 chk_klMinTree880_t2_b1_n399

private theorem chk_klMinTree880_t2_b1_c401 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 166 klMinTree880_t2_b1_c401 = true := rfl

private theorem chk_klMinTree880_t2_b1_c402 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 895 klMinTree880_t2_b1_c402 = true := rfl

private theorem chk_klMinTree880_t2_b1_c403 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3082 klMinTree880_t2_b1_c403 = true := rfl

private theorem chk_klMinTree880_t2_b1_c404 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5269 klMinTree880_t2_b1_c404 = true := rfl

private theorem chk_klMinTree880_t2_b1_n405 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 895 klMinTree880_t2_b1_n405 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c402 chk_klMinTree880_t2_b1_c403 chk_klMinTree880_t2_b1_c404

private theorem chk_klMinTree880_t2_b1_c406 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1624 klMinTree880_t2_b1_c406 = true := rfl

private theorem chk_klMinTree880_t2_b1_n407 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 166 klMinTree880_t2_b1_n407 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c401 chk_klMinTree880_t2_b1_n405 chk_klMinTree880_t2_b1_c406

private theorem chk_klMinTree880_t2_b1_c408 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 409 klMinTree880_t2_b1_c408 = true := rfl

private theorem chk_klMinTree880_t2_b1_c409 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1138 klMinTree880_t2_b1_c409 = true := rfl

private theorem chk_klMinTree880_t2_b1_c410 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1867 klMinTree880_t2_b1_c410 = true := rfl

private theorem chk_klMinTree880_t2_b1_n411 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 409 klMinTree880_t2_b1_n411 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c408 chk_klMinTree880_t2_b1_c409 chk_klMinTree880_t2_b1_c410

private theorem chk_klMinTree880_t2_b1_c412 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 652 klMinTree880_t2_b1_c412 = true := rfl

private theorem chk_klMinTree880_t2_b1_c413 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1381 klMinTree880_t2_b1_c413 = true := rfl

private theorem chk_klMinTree880_t2_b1_c414 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2110 klMinTree880_t2_b1_c414 = true := rfl

private theorem chk_klMinTree880_t2_b1_n415 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 652 klMinTree880_t2_b1_n415 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c412 chk_klMinTree880_t2_b1_c413 chk_klMinTree880_t2_b1_c414

private theorem chk_klMinTree880_t2_b1_n416 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 166 klMinTree880_t2_b1_n416 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n407 chk_klMinTree880_t2_b1_n411 chk_klMinTree880_t2_b1_n415

private theorem chk_klMinTree880_t2_b1_n417 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 4 klMinTree880_t2_b1_n417 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n387 chk_klMinTree880_t2_b1_n400 chk_klMinTree880_t2_b1_n416

private theorem chk_klMinTree880_t2_b1_c418 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 31 klMinTree880_t2_b1_c418 = true := rfl

private theorem chk_klMinTree880_t2_b1_c419 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 760 klMinTree880_t2_b1_c419 = true := rfl

private theorem chk_klMinTree880_t2_b1_c420 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1489 klMinTree880_t2_b1_c420 = true := rfl

private theorem chk_klMinTree880_t2_b1_n421 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 31 klMinTree880_t2_b1_n421 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c418 chk_klMinTree880_t2_b1_c419 chk_klMinTree880_t2_b1_c420

private theorem chk_klMinTree880_t2_b1_c422 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 274 klMinTree880_t2_b1_c422 = true := rfl

private theorem chk_klMinTree880_t2_b1_c423 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1003 klMinTree880_t2_b1_c423 = true := rfl

private theorem chk_klMinTree880_t2_b1_c424 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1732 klMinTree880_t2_b1_c424 = true := rfl

private theorem chk_klMinTree880_t2_b1_n425 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 274 klMinTree880_t2_b1_n425 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c422 chk_klMinTree880_t2_b1_c423 chk_klMinTree880_t2_b1_c424

private theorem chk_klMinTree880_t2_b1_c426 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 517 klMinTree880_t2_b1_c426 = true := rfl

private theorem chk_klMinTree880_t2_b1_c427 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1246 klMinTree880_t2_b1_c427 = true := rfl

private theorem chk_klMinTree880_t2_b1_c428 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1975 klMinTree880_t2_b1_c428 = true := rfl

private theorem chk_klMinTree880_t2_b1_n429 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 517 klMinTree880_t2_b1_n429 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c426 chk_klMinTree880_t2_b1_c427 chk_klMinTree880_t2_b1_c428

private theorem chk_klMinTree880_t2_b1_n430 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 31 klMinTree880_t2_b1_n430 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n421 chk_klMinTree880_t2_b1_n425 chk_klMinTree880_t2_b1_n429

private theorem chk_klMinTree880_t2_b1_c431 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 112 klMinTree880_t2_b1_c431 = true := rfl

private theorem chk_klMinTree880_t2_b1_c432 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 841 klMinTree880_t2_b1_c432 = true := rfl

private theorem chk_klMinTree880_t2_b1_c433 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1570 klMinTree880_t2_b1_c433 = true := rfl

private theorem chk_klMinTree880_t2_b1_n434 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 112 klMinTree880_t2_b1_n434 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c431 chk_klMinTree880_t2_b1_c432 chk_klMinTree880_t2_b1_c433

private theorem chk_klMinTree880_t2_b1_c435 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 355 klMinTree880_t2_b1_c435 = true := rfl

private theorem chk_klMinTree880_t2_b1_c436 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1084 klMinTree880_t2_b1_c436 = true := rfl

private theorem chk_klMinTree880_t2_b1_c437 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1813 klMinTree880_t2_b1_c437 = true := rfl

private theorem chk_klMinTree880_t2_b1_n438 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 355 klMinTree880_t2_b1_n438 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c435 chk_klMinTree880_t2_b1_c436 chk_klMinTree880_t2_b1_c437

private theorem chk_klMinTree880_t2_b1_c439 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 598 klMinTree880_t2_b1_c439 = true := rfl

private theorem chk_klMinTree880_t2_b1_c440 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1327 klMinTree880_t2_b1_c440 = true := rfl

private theorem chk_klMinTree880_t2_b1_c441 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2056 klMinTree880_t2_b1_c441 = true := rfl

private theorem chk_klMinTree880_t2_b1_n442 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 598 klMinTree880_t2_b1_n442 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c439 chk_klMinTree880_t2_b1_c440 chk_klMinTree880_t2_b1_c441

private theorem chk_klMinTree880_t2_b1_n443 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 112 klMinTree880_t2_b1_n443 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n434 chk_klMinTree880_t2_b1_n438 chk_klMinTree880_t2_b1_n442

private theorem chk_klMinTree880_t2_b1_c444 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 193 klMinTree880_t2_b1_c444 = true := rfl

private theorem chk_klMinTree880_t2_b1_c445 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 922 klMinTree880_t2_b1_c445 = true := rfl

private theorem chk_klMinTree880_t2_b1_c446 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1651 klMinTree880_t2_b1_c446 = true := rfl

private theorem chk_klMinTree880_t2_b1_n447 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 193 klMinTree880_t2_b1_n447 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c444 chk_klMinTree880_t2_b1_c445 chk_klMinTree880_t2_b1_c446

private theorem chk_klMinTree880_t2_b1_c448 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 436 klMinTree880_t2_b1_c448 = true := rfl

private theorem chk_klMinTree880_t2_b1_c449 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1165 klMinTree880_t2_b1_c449 = true := rfl

private theorem chk_klMinTree880_t2_b1_c450 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1894 klMinTree880_t2_b1_c450 = true := rfl

private theorem chk_klMinTree880_t2_b1_n451 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 436 klMinTree880_t2_b1_n451 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c448 chk_klMinTree880_t2_b1_c449 chk_klMinTree880_t2_b1_c450

private theorem chk_klMinTree880_t2_b1_c452 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 679 klMinTree880_t2_b1_c452 = true := rfl

private theorem chk_klMinTree880_t2_b1_c453 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1408 klMinTree880_t2_b1_c453 = true := rfl

private theorem chk_klMinTree880_t2_b1_c454 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2137 klMinTree880_t2_b1_c454 = true := rfl

private theorem chk_klMinTree880_t2_b1_n455 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 679 klMinTree880_t2_b1_n455 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c452 chk_klMinTree880_t2_b1_c453 chk_klMinTree880_t2_b1_c454

private theorem chk_klMinTree880_t2_b1_n456 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 193 klMinTree880_t2_b1_n456 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n447 chk_klMinTree880_t2_b1_n451 chk_klMinTree880_t2_b1_n455

private theorem chk_klMinTree880_t2_b1_n457 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 31 klMinTree880_t2_b1_n457 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n430 chk_klMinTree880_t2_b1_n443 chk_klMinTree880_t2_b1_n456

private theorem chk_klMinTree880_t2_b1_c458 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 58 klMinTree880_t2_b1_c458 = true := rfl

private theorem chk_klMinTree880_t2_b1_c459 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 787 klMinTree880_t2_b1_c459 = true := rfl

private theorem chk_klMinTree880_t2_b1_c460 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1516 klMinTree880_t2_b1_c460 = true := rfl

private theorem chk_klMinTree880_t2_b1_n461 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 58 klMinTree880_t2_b1_n461 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c458 chk_klMinTree880_t2_b1_c459 chk_klMinTree880_t2_b1_c460

private theorem chk_klMinTree880_t2_b1_c462 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 301 klMinTree880_t2_b1_c462 = true := rfl

private theorem chk_klMinTree880_t2_b1_c463 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1030 klMinTree880_t2_b1_c463 = true := rfl

private theorem chk_klMinTree880_t2_b1_c464 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1759 klMinTree880_t2_b1_c464 = true := rfl

private theorem chk_klMinTree880_t2_b1_n465 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 301 klMinTree880_t2_b1_n465 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c462 chk_klMinTree880_t2_b1_c463 chk_klMinTree880_t2_b1_c464

private theorem chk_klMinTree880_t2_b1_c466 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 544 klMinTree880_t2_b1_c466 = true := rfl

private theorem chk_klMinTree880_t2_b1_c467 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1273 klMinTree880_t2_b1_c467 = true := rfl

private theorem chk_klMinTree880_t2_b1_c468 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2002 klMinTree880_t2_b1_c468 = true := rfl

private theorem chk_klMinTree880_t2_b1_n469 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 544 klMinTree880_t2_b1_n469 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c466 chk_klMinTree880_t2_b1_c467 chk_klMinTree880_t2_b1_c468

private theorem chk_klMinTree880_t2_b1_n470 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 58 klMinTree880_t2_b1_n470 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n461 chk_klMinTree880_t2_b1_n465 chk_klMinTree880_t2_b1_n469

private theorem chk_klMinTree880_t2_b1_c471 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 139 klMinTree880_t2_b1_c471 = true := rfl

private theorem chk_klMinTree880_t2_b1_c472 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 868 klMinTree880_t2_b1_c472 = true := rfl

private theorem chk_klMinTree880_t2_b1_c473 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1597 klMinTree880_t2_b1_c473 = true := rfl

private theorem chk_klMinTree880_t2_b1_n474 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 139 klMinTree880_t2_b1_n474 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c471 chk_klMinTree880_t2_b1_c472 chk_klMinTree880_t2_b1_c473

private theorem chk_klMinTree880_t2_b1_c475 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 382 klMinTree880_t2_b1_c475 = true := rfl

private theorem chk_klMinTree880_t2_b1_c476 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1111 klMinTree880_t2_b1_c476 = true := rfl

private theorem chk_klMinTree880_t2_b1_c477 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1840 klMinTree880_t2_b1_c477 = true := rfl

private theorem chk_klMinTree880_t2_b1_n478 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 382 klMinTree880_t2_b1_n478 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c475 chk_klMinTree880_t2_b1_c476 chk_klMinTree880_t2_b1_c477

private theorem chk_klMinTree880_t2_b1_c479 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 625 klMinTree880_t2_b1_c479 = true := rfl

private theorem chk_klMinTree880_t2_b1_c480 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1354 klMinTree880_t2_b1_c480 = true := rfl

private theorem chk_klMinTree880_t2_b1_c481 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2083 klMinTree880_t2_b1_c481 = true := rfl

private theorem chk_klMinTree880_t2_b1_n482 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 625 klMinTree880_t2_b1_n482 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c479 chk_klMinTree880_t2_b1_c480 chk_klMinTree880_t2_b1_c481

private theorem chk_klMinTree880_t2_b1_n483 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 139 klMinTree880_t2_b1_n483 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n474 chk_klMinTree880_t2_b1_n478 chk_klMinTree880_t2_b1_n482

private theorem chk_klMinTree880_t2_b1_c484 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 220 klMinTree880_t2_b1_c484 = true := rfl

private theorem chk_klMinTree880_t2_b1_c485 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 949 klMinTree880_t2_b1_c485 = true := rfl

private theorem chk_klMinTree880_t2_b1_c486 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1678 klMinTree880_t2_b1_c486 = true := rfl

private theorem chk_klMinTree880_t2_b1_n487 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 220 klMinTree880_t2_b1_n487 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c484 chk_klMinTree880_t2_b1_c485 chk_klMinTree880_t2_b1_c486

private theorem chk_klMinTree880_t2_b1_c488 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 463 klMinTree880_t2_b1_c488 = true := rfl

private theorem chk_klMinTree880_t2_b1_c489 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1192 klMinTree880_t2_b1_c489 = true := rfl

private theorem chk_klMinTree880_t2_b1_c490 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1921 klMinTree880_t2_b1_c490 = true := rfl

private theorem chk_klMinTree880_t2_b1_n491 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 463 klMinTree880_t2_b1_n491 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c488 chk_klMinTree880_t2_b1_c489 chk_klMinTree880_t2_b1_c490

private theorem chk_klMinTree880_t2_b1_c492 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 706 klMinTree880_t2_b1_c492 = true := rfl

private theorem chk_klMinTree880_t2_b1_c493 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1435 klMinTree880_t2_b1_c493 = true := rfl

private theorem chk_klMinTree880_t2_b1_c494 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2164 klMinTree880_t2_b1_c494 = true := rfl

private theorem chk_klMinTree880_t2_b1_n495 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 706 klMinTree880_t2_b1_n495 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_c492 chk_klMinTree880_t2_b1_c493 chk_klMinTree880_t2_b1_c494

private theorem chk_klMinTree880_t2_b1_n496 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 220 klMinTree880_t2_b1_n496 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n487 chk_klMinTree880_t2_b1_n491 chk_klMinTree880_t2_b1_n495

private theorem chk_klMinTree880_t2_b1_n497 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 58 klMinTree880_t2_b1_n497 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n470 chk_klMinTree880_t2_b1_n483 chk_klMinTree880_t2_b1_n496

private theorem chk_klMinTree880_t2_p110 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 4 klMinTree880_t2_p110 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b1_n417 chk_klMinTree880_t2_b1_n457 chk_klMinTree880_t2_b1_n497

/-- Verified `klMinCheckSub2` certificate shard `TwoF` (`59,200` leaves). -/
theorem klMinTree880_checkTwoF :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 19 klMinTree880_t2_p102 = true ∧
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 4 klMinTree880_t2_p110 = true :=
  ⟨chk_klMinTree880_t2_p102, chk_klMinTree880_t2_p110⟩

end
