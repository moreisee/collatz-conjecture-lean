module

public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeZero
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeTwo

/-!
# Krasikov–Lagarias `γ = 22/25 = 0.880` Check Shard `ZeroB`

Kernel-verified `klMinCheckSub0` leaf-inequality shard covering `2` depth-3 subtrees
(`p002`, `p010`; `58,120` leaves) of `klMinTree880_t0`.
-/

@[expose] public section

private theorem chk_klMinTree880_t0_b0_c243 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 18 klMinTree880_t0_b0_c243 = true := rfl

private theorem chk_klMinTree880_t0_b0_c244 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 747 klMinTree880_t0_b0_c244 = true := rfl

private theorem chk_klMinTree880_t0_b0_c245 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1476 klMinTree880_t0_b0_c245 = true := rfl

private theorem chk_klMinTree880_t0_b0_n246 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 18 klMinTree880_t0_b0_n246 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c243 chk_klMinTree880_t0_b0_c244 chk_klMinTree880_t0_b0_c245

private theorem chk_klMinTree880_t0_b0_c247 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 261 klMinTree880_t0_b0_c247 = true := rfl

private theorem chk_klMinTree880_t0_b0_c248 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 990 klMinTree880_t0_b0_c248 = true := rfl

private theorem chk_klMinTree880_t0_b0_c249 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1719 klMinTree880_t0_b0_c249 = true := rfl

private theorem chk_klMinTree880_t0_b0_n250 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 261 klMinTree880_t0_b0_n250 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c247 chk_klMinTree880_t0_b0_c248 chk_klMinTree880_t0_b0_c249

private theorem chk_klMinTree880_t0_b0_c251 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 504 klMinTree880_t0_b0_c251 = true := rfl

private theorem chk_klMinTree880_t0_b0_c252 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1233 klMinTree880_t0_b0_c252 = true := rfl

private theorem chk_klMinTree880_t0_b0_c253 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1962 klMinTree880_t0_b0_c253 = true := rfl

private theorem chk_klMinTree880_t0_b0_n254 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 504 klMinTree880_t0_b0_n254 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c251 chk_klMinTree880_t0_b0_c252 chk_klMinTree880_t0_b0_c253

private theorem chk_klMinTree880_t0_b0_n255 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 18 klMinTree880_t0_b0_n255 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n246 chk_klMinTree880_t0_b0_n250 chk_klMinTree880_t0_b0_n254

private theorem chk_klMinTree880_t0_b0_c256 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 99 klMinTree880_t0_b0_c256 = true := rfl

private theorem chk_klMinTree880_t0_b0_c257 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 828 klMinTree880_t0_b0_c257 = true := rfl

private theorem chk_klMinTree880_t0_b0_c258 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1557 klMinTree880_t0_b0_c258 = true := rfl

private theorem chk_klMinTree880_t0_b0_n259 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 99 klMinTree880_t0_b0_n259 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c256 chk_klMinTree880_t0_b0_c257 chk_klMinTree880_t0_b0_c258

private theorem chk_klMinTree880_t0_b0_c260 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 342 klMinTree880_t0_b0_c260 = true := rfl

private theorem chk_klMinTree880_t0_b0_c261 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1071 klMinTree880_t0_b0_c261 = true := rfl

private theorem chk_klMinTree880_t0_b0_c262 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1800 klMinTree880_t0_b0_c262 = true := rfl

private theorem chk_klMinTree880_t0_b0_n263 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 342 klMinTree880_t0_b0_n263 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c260 chk_klMinTree880_t0_b0_c261 chk_klMinTree880_t0_b0_c262

private theorem chk_klMinTree880_t0_b0_c264 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 585 klMinTree880_t0_b0_c264 = true := rfl

private theorem chk_klMinTree880_t0_b0_c265 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1314 klMinTree880_t0_b0_c265 = true := rfl

private theorem chk_klMinTree880_t0_b0_c266 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2043 klMinTree880_t0_b0_c266 = true := rfl

private theorem chk_klMinTree880_t0_b0_n267 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 585 klMinTree880_t0_b0_n267 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c264 chk_klMinTree880_t0_b0_c265 chk_klMinTree880_t0_b0_c266

private theorem chk_klMinTree880_t0_b0_n268 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 99 klMinTree880_t0_b0_n268 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n259 chk_klMinTree880_t0_b0_n263 chk_klMinTree880_t0_b0_n267

private theorem chk_klMinTree880_t0_b0_c269 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 180 klMinTree880_t0_b0_c269 = true := rfl

private theorem chk_klMinTree880_t0_b0_c270 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 909 klMinTree880_t0_b0_c270 = true := rfl

private theorem chk_klMinTree880_t0_b0_c271 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1638 klMinTree880_t0_b0_c271 = true := rfl

private theorem chk_klMinTree880_t0_b0_n272 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 180 klMinTree880_t0_b0_n272 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c269 chk_klMinTree880_t0_b0_c270 chk_klMinTree880_t0_b0_c271

private theorem chk_klMinTree880_t0_b0_c273 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 423 klMinTree880_t0_b0_c273 = true := rfl

private theorem chk_klMinTree880_t0_b0_c274 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1152 klMinTree880_t0_b0_c274 = true := rfl

private theorem chk_klMinTree880_t0_b0_c275 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1881 klMinTree880_t0_b0_c275 = true := rfl

private theorem chk_klMinTree880_t0_b0_n276 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 423 klMinTree880_t0_b0_n276 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c273 chk_klMinTree880_t0_b0_c274 chk_klMinTree880_t0_b0_c275

private theorem chk_klMinTree880_t0_b0_c277 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 666 klMinTree880_t0_b0_c277 = true := rfl

private theorem chk_klMinTree880_t0_b0_c278 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1395 klMinTree880_t0_b0_c278 = true := rfl

private theorem chk_klMinTree880_t0_b0_c279 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2124 klMinTree880_t0_b0_c279 = true := rfl

private theorem chk_klMinTree880_t0_b0_n280 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 666 klMinTree880_t0_b0_n280 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c277 chk_klMinTree880_t0_b0_c278 chk_klMinTree880_t0_b0_c279

private theorem chk_klMinTree880_t0_b0_n281 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 180 klMinTree880_t0_b0_n281 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n272 chk_klMinTree880_t0_b0_n276 chk_klMinTree880_t0_b0_n280

private theorem chk_klMinTree880_t0_b0_n282 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 18 klMinTree880_t0_b0_n282 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n255 chk_klMinTree880_t0_b0_n268 chk_klMinTree880_t0_b0_n281

private theorem chk_klMinTree880_t0_b0_c283 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 45 klMinTree880_t0_b0_c283 = true := rfl

private theorem chk_klMinTree880_t0_b0_c284 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 774 klMinTree880_t0_b0_c284 = true := rfl

private theorem chk_klMinTree880_t0_b0_c285 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1503 klMinTree880_t0_b0_c285 = true := rfl

private theorem chk_klMinTree880_t0_b0_n286 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 45 klMinTree880_t0_b0_n286 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c283 chk_klMinTree880_t0_b0_c284 chk_klMinTree880_t0_b0_c285

private theorem chk_klMinTree880_t0_b0_c287 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 288 klMinTree880_t0_b0_c287 = true := rfl

private theorem chk_klMinTree880_t0_b0_c288 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1017 klMinTree880_t0_b0_c288 = true := rfl

private theorem chk_klMinTree880_t0_b0_c289 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1746 klMinTree880_t0_b0_c289 = true := rfl

private theorem chk_klMinTree880_t0_b0_n290 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 288 klMinTree880_t0_b0_n290 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c287 chk_klMinTree880_t0_b0_c288 chk_klMinTree880_t0_b0_c289

private theorem chk_klMinTree880_t0_b0_c291 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 531 klMinTree880_t0_b0_c291 = true := rfl

private theorem chk_klMinTree880_t0_b0_c292 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1260 klMinTree880_t0_b0_c292 = true := rfl

private theorem chk_klMinTree880_t0_b0_c293 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1989 klMinTree880_t0_b0_c293 = true := rfl

private theorem chk_klMinTree880_t0_b0_n294 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 531 klMinTree880_t0_b0_n294 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c291 chk_klMinTree880_t0_b0_c292 chk_klMinTree880_t0_b0_c293

private theorem chk_klMinTree880_t0_b0_n295 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 45 klMinTree880_t0_b0_n295 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n286 chk_klMinTree880_t0_b0_n290 chk_klMinTree880_t0_b0_n294

private theorem chk_klMinTree880_t0_b0_c296 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 126 klMinTree880_t0_b0_c296 = true := rfl

private theorem chk_klMinTree880_t0_b0_c297 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 855 klMinTree880_t0_b0_c297 = true := rfl

private theorem chk_klMinTree880_t0_b0_c298 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1584 klMinTree880_t0_b0_c298 = true := rfl

private theorem chk_klMinTree880_t0_b0_n299 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 126 klMinTree880_t0_b0_n299 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c296 chk_klMinTree880_t0_b0_c297 chk_klMinTree880_t0_b0_c298

private theorem chk_klMinTree880_t0_b0_c300 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 369 klMinTree880_t0_b0_c300 = true := rfl

private theorem chk_klMinTree880_t0_b0_c301 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1098 klMinTree880_t0_b0_c301 = true := rfl

private theorem chk_klMinTree880_t0_b0_c302 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1827 klMinTree880_t0_b0_c302 = true := rfl

private theorem chk_klMinTree880_t0_b0_n303 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 369 klMinTree880_t0_b0_n303 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c300 chk_klMinTree880_t0_b0_c301 chk_klMinTree880_t0_b0_c302

private theorem chk_klMinTree880_t0_b0_c304 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 612 klMinTree880_t0_b0_c304 = true := rfl

private theorem chk_klMinTree880_t0_b0_c305 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1341 klMinTree880_t0_b0_c305 = true := rfl

private theorem chk_klMinTree880_t0_b0_c306 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2070 klMinTree880_t0_b0_c306 = true := rfl

private theorem chk_klMinTree880_t0_b0_n307 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 612 klMinTree880_t0_b0_n307 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c304 chk_klMinTree880_t0_b0_c305 chk_klMinTree880_t0_b0_c306

private theorem chk_klMinTree880_t0_b0_n308 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 126 klMinTree880_t0_b0_n308 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n299 chk_klMinTree880_t0_b0_n303 chk_klMinTree880_t0_b0_n307

private theorem chk_klMinTree880_t0_b0_c309 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 207 klMinTree880_t0_b0_c309 = true := rfl

private theorem chk_klMinTree880_t0_b0_c310 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 936 klMinTree880_t0_b0_c310 = true := rfl

private theorem chk_klMinTree880_t0_b0_c311 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1665 klMinTree880_t0_b0_c311 = true := rfl

private theorem chk_klMinTree880_t0_b0_n312 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 207 klMinTree880_t0_b0_n312 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c309 chk_klMinTree880_t0_b0_c310 chk_klMinTree880_t0_b0_c311

private theorem chk_klMinTree880_t0_b0_c313 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 450 klMinTree880_t0_b0_c313 = true := rfl

private theorem chk_klMinTree880_t0_b0_c314 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1179 klMinTree880_t0_b0_c314 = true := rfl

private theorem chk_klMinTree880_t0_b0_c315 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1908 klMinTree880_t0_b0_c315 = true := rfl

private theorem chk_klMinTree880_t0_b0_n316 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 450 klMinTree880_t0_b0_n316 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c313 chk_klMinTree880_t0_b0_c314 chk_klMinTree880_t0_b0_c315

private theorem chk_klMinTree880_t0_b0_c317 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 693 klMinTree880_t0_b0_c317 = true := rfl

private theorem chk_klMinTree880_t0_b0_c318 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1422 klMinTree880_t0_b0_c318 = true := rfl

private theorem chk_klMinTree880_t0_b0_c319 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2151 klMinTree880_t0_b0_c319 = true := rfl

private theorem chk_klMinTree880_t0_b0_n320 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 693 klMinTree880_t0_b0_n320 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c317 chk_klMinTree880_t0_b0_c318 chk_klMinTree880_t0_b0_c319

private theorem chk_klMinTree880_t0_b0_n321 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 207 klMinTree880_t0_b0_n321 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n312 chk_klMinTree880_t0_b0_n316 chk_klMinTree880_t0_b0_n320

private theorem chk_klMinTree880_t0_b0_n322 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 45 klMinTree880_t0_b0_n322 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n295 chk_klMinTree880_t0_b0_n308 chk_klMinTree880_t0_b0_n321

private theorem chk_klMinTree880_t0_b0_c323 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 72 klMinTree880_t0_b0_c323 = true := rfl

private theorem chk_klMinTree880_t0_b0_c324 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 801 klMinTree880_t0_b0_c324 = true := rfl

private theorem chk_klMinTree880_t0_b0_c325 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1530 klMinTree880_t0_b0_c325 = true := rfl

private theorem chk_klMinTree880_t0_b0_n326 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 72 klMinTree880_t0_b0_n326 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c323 chk_klMinTree880_t0_b0_c324 chk_klMinTree880_t0_b0_c325

private theorem chk_klMinTree880_t0_b0_c327 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 315 klMinTree880_t0_b0_c327 = true := rfl

private theorem chk_klMinTree880_t0_b0_c328 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1044 klMinTree880_t0_b0_c328 = true := rfl

private theorem chk_klMinTree880_t0_b0_c329 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1773 klMinTree880_t0_b0_c329 = true := rfl

private theorem chk_klMinTree880_t0_b0_n330 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 315 klMinTree880_t0_b0_n330 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c327 chk_klMinTree880_t0_b0_c328 chk_klMinTree880_t0_b0_c329

private theorem chk_klMinTree880_t0_b0_c331 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 558 klMinTree880_t0_b0_c331 = true := rfl

private theorem chk_klMinTree880_t0_b0_c332 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1287 klMinTree880_t0_b0_c332 = true := rfl

private theorem chk_klMinTree880_t0_b0_c333 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2016 klMinTree880_t0_b0_c333 = true := rfl

private theorem chk_klMinTree880_t0_b0_n334 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 558 klMinTree880_t0_b0_n334 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c331 chk_klMinTree880_t0_b0_c332 chk_klMinTree880_t0_b0_c333

private theorem chk_klMinTree880_t0_b0_n335 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 72 klMinTree880_t0_b0_n335 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n326 chk_klMinTree880_t0_b0_n330 chk_klMinTree880_t0_b0_n334

private theorem chk_klMinTree880_t0_b0_c336 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 153 klMinTree880_t0_b0_c336 = true := rfl

private theorem chk_klMinTree880_t0_b0_c337 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 882 klMinTree880_t0_b0_c337 = true := rfl

private theorem chk_klMinTree880_t0_b0_c338 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1611 klMinTree880_t0_b0_c338 = true := rfl

private theorem chk_klMinTree880_t0_b0_n339 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 153 klMinTree880_t0_b0_n339 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c336 chk_klMinTree880_t0_b0_c337 chk_klMinTree880_t0_b0_c338

private theorem chk_klMinTree880_t0_b0_c340 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 396 klMinTree880_t0_b0_c340 = true := rfl

private theorem chk_klMinTree880_t0_b0_c341 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1125 klMinTree880_t0_b0_c341 = true := rfl

private theorem chk_klMinTree880_t0_b0_c342 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1854 klMinTree880_t0_b0_c342 = true := rfl

private theorem chk_klMinTree880_t0_b0_n343 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 396 klMinTree880_t0_b0_n343 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c340 chk_klMinTree880_t0_b0_c341 chk_klMinTree880_t0_b0_c342

private theorem chk_klMinTree880_t0_b0_c344 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 639 klMinTree880_t0_b0_c344 = true := rfl

private theorem chk_klMinTree880_t0_b0_c345 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1368 klMinTree880_t0_b0_c345 = true := rfl

private theorem chk_klMinTree880_t0_b0_c346 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2097 klMinTree880_t0_b0_c346 = true := rfl

private theorem chk_klMinTree880_t0_b0_n347 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 639 klMinTree880_t0_b0_n347 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c344 chk_klMinTree880_t0_b0_c345 chk_klMinTree880_t0_b0_c346

private theorem chk_klMinTree880_t0_b0_n348 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 153 klMinTree880_t0_b0_n348 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n339 chk_klMinTree880_t0_b0_n343 chk_klMinTree880_t0_b0_n347

private theorem chk_klMinTree880_t0_b0_c349 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 234 klMinTree880_t0_b0_c349 = true := rfl

private theorem chk_klMinTree880_t0_b0_c350 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 963 klMinTree880_t0_b0_c350 = true := rfl

private theorem chk_klMinTree880_t0_b0_c351 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1692 klMinTree880_t0_b0_c351 = true := rfl

private theorem chk_klMinTree880_t0_b0_n352 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 234 klMinTree880_t0_b0_n352 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c349 chk_klMinTree880_t0_b0_c350 chk_klMinTree880_t0_b0_c351

private theorem chk_klMinTree880_t0_b0_c353 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 477 klMinTree880_t0_b0_c353 = true := rfl

private theorem chk_klMinTree880_t0_b0_c354 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1206 klMinTree880_t0_b0_c354 = true := rfl

private theorem chk_klMinTree880_t0_b0_c355 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1935 klMinTree880_t0_b0_c355 = true := rfl

private theorem chk_klMinTree880_t0_b0_n356 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 477 klMinTree880_t0_b0_n356 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c353 chk_klMinTree880_t0_b0_c354 chk_klMinTree880_t0_b0_c355

private theorem chk_klMinTree880_t0_b0_c357 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 720 klMinTree880_t0_b0_c357 = true := rfl

private theorem chk_klMinTree880_t0_b0_c358 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1449 klMinTree880_t0_b0_c358 = true := rfl

private theorem chk_klMinTree880_t0_b0_c359 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2178 klMinTree880_t0_b0_c359 = true := rfl

private theorem chk_klMinTree880_t0_b0_n360 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 720 klMinTree880_t0_b0_n360 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c357 chk_klMinTree880_t0_b0_c358 chk_klMinTree880_t0_b0_c359

private theorem chk_klMinTree880_t0_b0_n361 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 234 klMinTree880_t0_b0_n361 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n352 chk_klMinTree880_t0_b0_n356 chk_klMinTree880_t0_b0_n360

private theorem chk_klMinTree880_t0_b0_n362 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 72 klMinTree880_t0_b0_n362 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n335 chk_klMinTree880_t0_b0_n348 chk_klMinTree880_t0_b0_n361

private theorem chk_klMinTree880_t0_p002 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 18 klMinTree880_t0_p002 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n282 chk_klMinTree880_t0_b0_n322 chk_klMinTree880_t0_b0_n362

private theorem chk_klMinTree880_t0_b0_c363 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 3 klMinTree880_t0_b0_c363 = true := rfl

private theorem chk_klMinTree880_t0_b0_c364 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 732 klMinTree880_t0_b0_c364 = true := rfl

private theorem chk_klMinTree880_t0_b0_c365 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1461 klMinTree880_t0_b0_c365 = true := rfl

private theorem chk_klMinTree880_t0_b0_n366 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 3 klMinTree880_t0_b0_n366 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c363 chk_klMinTree880_t0_b0_c364 chk_klMinTree880_t0_b0_c365

private theorem chk_klMinTree880_t0_b0_c367 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 246 klMinTree880_t0_b0_c367 = true := rfl

private theorem chk_klMinTree880_t0_b0_c368 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 975 klMinTree880_t0_b0_c368 = true := rfl

private theorem chk_klMinTree880_t0_b0_c369 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1704 klMinTree880_t0_b0_c369 = true := rfl

private theorem chk_klMinTree880_t0_b0_n370 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 246 klMinTree880_t0_b0_n370 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c367 chk_klMinTree880_t0_b0_c368 chk_klMinTree880_t0_b0_c369

private theorem chk_klMinTree880_t0_b0_c371 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 489 klMinTree880_t0_b0_c371 = true := rfl

private theorem chk_klMinTree880_t0_b0_c372 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1218 klMinTree880_t0_b0_c372 = true := rfl

private theorem chk_klMinTree880_t0_b0_c373 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1947 klMinTree880_t0_b0_c373 = true := rfl

private theorem chk_klMinTree880_t0_b0_n374 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 489 klMinTree880_t0_b0_n374 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c371 chk_klMinTree880_t0_b0_c372 chk_klMinTree880_t0_b0_c373

private theorem chk_klMinTree880_t0_b0_n375 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 3 klMinTree880_t0_b0_n375 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n366 chk_klMinTree880_t0_b0_n370 chk_klMinTree880_t0_b0_n374

private theorem chk_klMinTree880_t0_b0_c376 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 84 klMinTree880_t0_b0_c376 = true := rfl

private theorem chk_klMinTree880_t0_b0_c377 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 813 klMinTree880_t0_b0_c377 = true := rfl

private theorem chk_klMinTree880_t0_b0_c378 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1542 klMinTree880_t0_b0_c378 = true := rfl

private theorem chk_klMinTree880_t0_b0_n379 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 84 klMinTree880_t0_b0_n379 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c376 chk_klMinTree880_t0_b0_c377 chk_klMinTree880_t0_b0_c378

private theorem chk_klMinTree880_t0_b0_c380 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 327 klMinTree880_t0_b0_c380 = true := rfl

private theorem chk_klMinTree880_t0_b0_c381 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1056 klMinTree880_t0_b0_c381 = true := rfl

private theorem chk_klMinTree880_t0_b0_c382 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1785 klMinTree880_t0_b0_c382 = true := rfl

private theorem chk_klMinTree880_t0_b0_n383 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 327 klMinTree880_t0_b0_n383 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c380 chk_klMinTree880_t0_b0_c381 chk_klMinTree880_t0_b0_c382

private theorem chk_klMinTree880_t0_b0_c384 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 570 klMinTree880_t0_b0_c384 = true := rfl

private theorem chk_klMinTree880_t0_b0_c385 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1299 klMinTree880_t0_b0_c385 = true := rfl

private theorem chk_klMinTree880_t0_b0_c386 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2028 klMinTree880_t0_b0_c386 = true := rfl

private theorem chk_klMinTree880_t0_b0_n387 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 570 klMinTree880_t0_b0_n387 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c384 chk_klMinTree880_t0_b0_c385 chk_klMinTree880_t0_b0_c386

private theorem chk_klMinTree880_t0_b0_n388 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 84 klMinTree880_t0_b0_n388 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n379 chk_klMinTree880_t0_b0_n383 chk_klMinTree880_t0_b0_n387

private theorem chk_klMinTree880_t0_b0_c389 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 165 klMinTree880_t0_b0_c389 = true := rfl

private theorem chk_klMinTree880_t0_b0_c390 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 894 klMinTree880_t0_b0_c390 = true := rfl

private theorem chk_klMinTree880_t0_b0_c391 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1623 klMinTree880_t0_b0_c391 = true := rfl

private theorem chk_klMinTree880_t0_b0_n392 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 165 klMinTree880_t0_b0_n392 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c389 chk_klMinTree880_t0_b0_c390 chk_klMinTree880_t0_b0_c391

private theorem chk_klMinTree880_t0_b0_c393 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 408 klMinTree880_t0_b0_c393 = true := rfl

private theorem chk_klMinTree880_t0_b0_c394 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1137 klMinTree880_t0_b0_c394 = true := rfl

private theorem chk_klMinTree880_t0_b0_c395 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1866 klMinTree880_t0_b0_c395 = true := rfl

private theorem chk_klMinTree880_t0_b0_n396 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 408 klMinTree880_t0_b0_n396 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c393 chk_klMinTree880_t0_b0_c394 chk_klMinTree880_t0_b0_c395

private theorem chk_klMinTree880_t0_b0_c397 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 651 klMinTree880_t0_b0_c397 = true := rfl

private theorem chk_klMinTree880_t0_b0_c398 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1380 klMinTree880_t0_b0_c398 = true := rfl

private theorem chk_klMinTree880_t0_b0_c399 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2109 klMinTree880_t0_b0_c399 = true := rfl

private theorem chk_klMinTree880_t0_b0_n400 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 651 klMinTree880_t0_b0_n400 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c397 chk_klMinTree880_t0_b0_c398 chk_klMinTree880_t0_b0_c399

private theorem chk_klMinTree880_t0_b0_n401 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 165 klMinTree880_t0_b0_n401 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n392 chk_klMinTree880_t0_b0_n396 chk_klMinTree880_t0_b0_n400

private theorem chk_klMinTree880_t0_b0_n402 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 3 klMinTree880_t0_b0_n402 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n375 chk_klMinTree880_t0_b0_n388 chk_klMinTree880_t0_b0_n401

private theorem chk_klMinTree880_t0_b0_c403 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 30 klMinTree880_t0_b0_c403 = true := rfl

private theorem chk_klMinTree880_t0_b0_c404 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 759 klMinTree880_t0_b0_c404 = true := rfl

private theorem chk_klMinTree880_t0_b0_c405 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1488 klMinTree880_t0_b0_c405 = true := rfl

private theorem chk_klMinTree880_t0_b0_n406 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 30 klMinTree880_t0_b0_n406 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c403 chk_klMinTree880_t0_b0_c404 chk_klMinTree880_t0_b0_c405

private theorem chk_klMinTree880_t0_b0_c407 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 273 klMinTree880_t0_b0_c407 = true := rfl

private theorem chk_klMinTree880_t0_b0_c408 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1002 klMinTree880_t0_b0_c408 = true := rfl

private theorem chk_klMinTree880_t0_b0_c409 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1731 klMinTree880_t0_b0_c409 = true := rfl

private theorem chk_klMinTree880_t0_b0_n410 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 273 klMinTree880_t0_b0_n410 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c407 chk_klMinTree880_t0_b0_c408 chk_klMinTree880_t0_b0_c409

private theorem chk_klMinTree880_t0_b0_c411 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 516 klMinTree880_t0_b0_c411 = true := rfl

private theorem chk_klMinTree880_t0_b0_c412 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1245 klMinTree880_t0_b0_c412 = true := rfl

private theorem chk_klMinTree880_t0_b0_c413 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1974 klMinTree880_t0_b0_c413 = true := rfl

private theorem chk_klMinTree880_t0_b0_n414 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 516 klMinTree880_t0_b0_n414 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c411 chk_klMinTree880_t0_b0_c412 chk_klMinTree880_t0_b0_c413

private theorem chk_klMinTree880_t0_b0_n415 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 30 klMinTree880_t0_b0_n415 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n406 chk_klMinTree880_t0_b0_n410 chk_klMinTree880_t0_b0_n414

private theorem chk_klMinTree880_t0_b0_c416 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 111 klMinTree880_t0_b0_c416 = true := rfl

private theorem chk_klMinTree880_t0_b0_c417 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 840 klMinTree880_t0_b0_c417 = true := rfl

private theorem chk_klMinTree880_t0_b0_c418 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1569 klMinTree880_t0_b0_c418 = true := rfl

private theorem chk_klMinTree880_t0_b0_n419 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 111 klMinTree880_t0_b0_n419 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c416 chk_klMinTree880_t0_b0_c417 chk_klMinTree880_t0_b0_c418

private theorem chk_klMinTree880_t0_b0_c420 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 354 klMinTree880_t0_b0_c420 = true := rfl

private theorem chk_klMinTree880_t0_b0_c421 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1083 klMinTree880_t0_b0_c421 = true := rfl

private theorem chk_klMinTree880_t0_b0_c422 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1812 klMinTree880_t0_b0_c422 = true := rfl

private theorem chk_klMinTree880_t0_b0_n423 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 354 klMinTree880_t0_b0_n423 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c420 chk_klMinTree880_t0_b0_c421 chk_klMinTree880_t0_b0_c422

private theorem chk_klMinTree880_t0_b0_c424 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 597 klMinTree880_t0_b0_c424 = true := rfl

private theorem chk_klMinTree880_t0_b0_c425 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1326 klMinTree880_t0_b0_c425 = true := rfl

private theorem chk_klMinTree880_t0_b0_c426 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2055 klMinTree880_t0_b0_c426 = true := rfl

private theorem chk_klMinTree880_t0_b0_n427 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 597 klMinTree880_t0_b0_n427 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c424 chk_klMinTree880_t0_b0_c425 chk_klMinTree880_t0_b0_c426

private theorem chk_klMinTree880_t0_b0_n428 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 111 klMinTree880_t0_b0_n428 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n419 chk_klMinTree880_t0_b0_n423 chk_klMinTree880_t0_b0_n427

private theorem chk_klMinTree880_t0_b0_c429 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 192 klMinTree880_t0_b0_c429 = true := rfl

private theorem chk_klMinTree880_t0_b0_c430 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 921 klMinTree880_t0_b0_c430 = true := rfl

private theorem chk_klMinTree880_t0_b0_c431 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1650 klMinTree880_t0_b0_c431 = true := rfl

private theorem chk_klMinTree880_t0_b0_n432 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 192 klMinTree880_t0_b0_n432 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c429 chk_klMinTree880_t0_b0_c430 chk_klMinTree880_t0_b0_c431

private theorem chk_klMinTree880_t0_b0_c433 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 435 klMinTree880_t0_b0_c433 = true := rfl

private theorem chk_klMinTree880_t0_b0_c434 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1164 klMinTree880_t0_b0_c434 = true := rfl

private theorem chk_klMinTree880_t0_b0_c435 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1893 klMinTree880_t0_b0_c435 = true := rfl

private theorem chk_klMinTree880_t0_b0_n436 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 435 klMinTree880_t0_b0_n436 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c433 chk_klMinTree880_t0_b0_c434 chk_klMinTree880_t0_b0_c435

private theorem chk_klMinTree880_t0_b0_c437 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 678 klMinTree880_t0_b0_c437 = true := rfl

private theorem chk_klMinTree880_t0_b0_c438 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1407 klMinTree880_t0_b0_c438 = true := rfl

private theorem chk_klMinTree880_t0_b0_c439 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2136 klMinTree880_t0_b0_c439 = true := rfl

private theorem chk_klMinTree880_t0_b0_n440 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 678 klMinTree880_t0_b0_n440 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c437 chk_klMinTree880_t0_b0_c438 chk_klMinTree880_t0_b0_c439

private theorem chk_klMinTree880_t0_b0_n441 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 192 klMinTree880_t0_b0_n441 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n432 chk_klMinTree880_t0_b0_n436 chk_klMinTree880_t0_b0_n440

private theorem chk_klMinTree880_t0_b0_n442 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 30 klMinTree880_t0_b0_n442 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n415 chk_klMinTree880_t0_b0_n428 chk_klMinTree880_t0_b0_n441

private theorem chk_klMinTree880_t0_b0_c443 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 57 klMinTree880_t0_b0_c443 = true := rfl

private theorem chk_klMinTree880_t0_b0_c444 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 786 klMinTree880_t0_b0_c444 = true := rfl

private theorem chk_klMinTree880_t0_b0_c445 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1515 klMinTree880_t0_b0_c445 = true := rfl

private theorem chk_klMinTree880_t0_b0_n446 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 57 klMinTree880_t0_b0_n446 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c443 chk_klMinTree880_t0_b0_c444 chk_klMinTree880_t0_b0_c445

private theorem chk_klMinTree880_t0_b0_c447 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 300 klMinTree880_t0_b0_c447 = true := rfl

private theorem chk_klMinTree880_t0_b0_c448 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1029 klMinTree880_t0_b0_c448 = true := rfl

private theorem chk_klMinTree880_t0_b0_c449 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1758 klMinTree880_t0_b0_c449 = true := rfl

private theorem chk_klMinTree880_t0_b0_n450 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 300 klMinTree880_t0_b0_n450 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c447 chk_klMinTree880_t0_b0_c448 chk_klMinTree880_t0_b0_c449

private theorem chk_klMinTree880_t0_b0_c451 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 543 klMinTree880_t0_b0_c451 = true := rfl

private theorem chk_klMinTree880_t0_b0_c452 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1272 klMinTree880_t0_b0_c452 = true := rfl

private theorem chk_klMinTree880_t0_b0_c453 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2001 klMinTree880_t0_b0_c453 = true := rfl

private theorem chk_klMinTree880_t0_b0_n454 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 543 klMinTree880_t0_b0_n454 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c451 chk_klMinTree880_t0_b0_c452 chk_klMinTree880_t0_b0_c453

private theorem chk_klMinTree880_t0_b0_n455 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 57 klMinTree880_t0_b0_n455 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n446 chk_klMinTree880_t0_b0_n450 chk_klMinTree880_t0_b0_n454

private theorem chk_klMinTree880_t0_b0_c456 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 138 klMinTree880_t0_b0_c456 = true := rfl

private theorem chk_klMinTree880_t0_b0_c457 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 867 klMinTree880_t0_b0_c457 = true := rfl

private theorem chk_klMinTree880_t0_b0_c458 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1596 klMinTree880_t0_b0_c458 = true := rfl

private theorem chk_klMinTree880_t0_b0_n459 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 138 klMinTree880_t0_b0_n459 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c456 chk_klMinTree880_t0_b0_c457 chk_klMinTree880_t0_b0_c458

private theorem chk_klMinTree880_t0_b0_c460 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 381 klMinTree880_t0_b0_c460 = true := rfl

private theorem chk_klMinTree880_t0_b0_c461 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1110 klMinTree880_t0_b0_c461 = true := rfl

private theorem chk_klMinTree880_t0_b0_c462 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1839 klMinTree880_t0_b0_c462 = true := rfl

private theorem chk_klMinTree880_t0_b0_n463 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 381 klMinTree880_t0_b0_n463 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c460 chk_klMinTree880_t0_b0_c461 chk_klMinTree880_t0_b0_c462

private theorem chk_klMinTree880_t0_b0_c464 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 624 klMinTree880_t0_b0_c464 = true := rfl

private theorem chk_klMinTree880_t0_b0_c465 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1353 klMinTree880_t0_b0_c465 = true := rfl

private theorem chk_klMinTree880_t0_b0_c466 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2082 klMinTree880_t0_b0_c466 = true := rfl

private theorem chk_klMinTree880_t0_b0_n467 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 624 klMinTree880_t0_b0_n467 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c464 chk_klMinTree880_t0_b0_c465 chk_klMinTree880_t0_b0_c466

private theorem chk_klMinTree880_t0_b0_n468 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 138 klMinTree880_t0_b0_n468 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n459 chk_klMinTree880_t0_b0_n463 chk_klMinTree880_t0_b0_n467

private theorem chk_klMinTree880_t0_b0_c469 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 219 klMinTree880_t0_b0_c469 = true := rfl

private theorem chk_klMinTree880_t0_b0_c470 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 948 klMinTree880_t0_b0_c470 = true := rfl

private theorem chk_klMinTree880_t0_b0_c471 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1677 klMinTree880_t0_b0_c471 = true := rfl

private theorem chk_klMinTree880_t0_b0_n472 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 219 klMinTree880_t0_b0_n472 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c469 chk_klMinTree880_t0_b0_c470 chk_klMinTree880_t0_b0_c471

private theorem chk_klMinTree880_t0_b0_c473 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 462 klMinTree880_t0_b0_c473 = true := rfl

private theorem chk_klMinTree880_t0_b0_c474 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1191 klMinTree880_t0_b0_c474 = true := rfl

private theorem chk_klMinTree880_t0_b0_c475 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1920 klMinTree880_t0_b0_c475 = true := rfl

private theorem chk_klMinTree880_t0_b0_n476 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 462 klMinTree880_t0_b0_n476 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c473 chk_klMinTree880_t0_b0_c474 chk_klMinTree880_t0_b0_c475

private theorem chk_klMinTree880_t0_b0_c477 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 705 klMinTree880_t0_b0_c477 = true := rfl

private theorem chk_klMinTree880_t0_b0_c478 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1434 klMinTree880_t0_b0_c478 = true := rfl

private theorem chk_klMinTree880_t0_b0_c479 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2163 klMinTree880_t0_b0_c479 = true := rfl

private theorem chk_klMinTree880_t0_b0_n480 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 705 klMinTree880_t0_b0_n480 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_c477 chk_klMinTree880_t0_b0_c478 chk_klMinTree880_t0_b0_c479

private theorem chk_klMinTree880_t0_b0_n481 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 219 klMinTree880_t0_b0_n481 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n472 chk_klMinTree880_t0_b0_n476 chk_klMinTree880_t0_b0_n480

private theorem chk_klMinTree880_t0_b0_n482 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 57 klMinTree880_t0_b0_n482 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n455 chk_klMinTree880_t0_b0_n468 chk_klMinTree880_t0_b0_n481

private theorem chk_klMinTree880_t0_p010 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 3 klMinTree880_t0_p010 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b0_n402 chk_klMinTree880_t0_b0_n442 chk_klMinTree880_t0_b0_n482

/-- Verified `klMinCheckSub0` certificate shard `ZeroB` (`58,120` leaves). -/
theorem klMinTree880_checkZeroB :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 18 klMinTree880_t0_p002 = true ∧
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 3 klMinTree880_t0_p010 = true :=
  ⟨chk_klMinTree880_t0_p002, chk_klMinTree880_t0_p010⟩

end
