module

public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeZero
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeTwo

/-!
# Krasikov–Lagarias `γ = 22/25 = 0.880` Check Shard `TwoB`

Kernel-verified `klMinCheckSub2` leaf-inequality shard covering `3` depth-3 subtrees
(`p002`, `p010`, `p011`; `79,025` leaves) of `klMinTree880_t2`.
-/

@[expose] public section

private theorem chk_klMinTree880_t2_b0_c243 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 18 klMinTree880_t2_b0_c243 = true := rfl

private theorem chk_klMinTree880_t2_b0_c244 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 747 klMinTree880_t2_b0_c244 = true := rfl

private theorem chk_klMinTree880_t2_b0_c245 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1476 klMinTree880_t2_b0_c245 = true := rfl

private theorem chk_klMinTree880_t2_b0_n246 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 18 klMinTree880_t2_b0_n246 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c243 chk_klMinTree880_t2_b0_c244 chk_klMinTree880_t2_b0_c245

private theorem chk_klMinTree880_t2_b0_c247 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 261 klMinTree880_t2_b0_c247 = true := rfl

private theorem chk_klMinTree880_t2_b0_c248 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 990 klMinTree880_t2_b0_c248 = true := rfl

private theorem chk_klMinTree880_t2_b0_c249 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1719 klMinTree880_t2_b0_c249 = true := rfl

private theorem chk_klMinTree880_t2_b0_n250 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 261 klMinTree880_t2_b0_n250 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c247 chk_klMinTree880_t2_b0_c248 chk_klMinTree880_t2_b0_c249

private theorem chk_klMinTree880_t2_b0_c251 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 504 klMinTree880_t2_b0_c251 = true := rfl

private theorem chk_klMinTree880_t2_b0_c252 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1233 klMinTree880_t2_b0_c252 = true := rfl

private theorem chk_klMinTree880_t2_b0_c253 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1962 klMinTree880_t2_b0_c253 = true := rfl

private theorem chk_klMinTree880_t2_b0_n254 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 504 klMinTree880_t2_b0_n254 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c251 chk_klMinTree880_t2_b0_c252 chk_klMinTree880_t2_b0_c253

private theorem chk_klMinTree880_t2_b0_n255 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 18 klMinTree880_t2_b0_n255 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n246 chk_klMinTree880_t2_b0_n250 chk_klMinTree880_t2_b0_n254

private theorem chk_klMinTree880_t2_b0_c256 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 99 klMinTree880_t2_b0_c256 = true := rfl

private theorem chk_klMinTree880_t2_b0_c257 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 828 klMinTree880_t2_b0_c257 = true := rfl

private theorem chk_klMinTree880_t2_b0_c258 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1557 klMinTree880_t2_b0_c258 = true := rfl

private theorem chk_klMinTree880_t2_b0_n259 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 99 klMinTree880_t2_b0_n259 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c256 chk_klMinTree880_t2_b0_c257 chk_klMinTree880_t2_b0_c258

private theorem chk_klMinTree880_t2_b0_c260 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 342 klMinTree880_t2_b0_c260 = true := rfl

private theorem chk_klMinTree880_t2_b0_c261 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1071 klMinTree880_t2_b0_c261 = true := rfl

private theorem chk_klMinTree880_t2_b0_c262 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1800 klMinTree880_t2_b0_c262 = true := rfl

private theorem chk_klMinTree880_t2_b0_n263 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 342 klMinTree880_t2_b0_n263 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c260 chk_klMinTree880_t2_b0_c261 chk_klMinTree880_t2_b0_c262

private theorem chk_klMinTree880_t2_b0_c264 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 585 klMinTree880_t2_b0_c264 = true := rfl

private theorem chk_klMinTree880_t2_b0_c265 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1314 klMinTree880_t2_b0_c265 = true := rfl

private theorem chk_klMinTree880_t2_b0_c266 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2043 klMinTree880_t2_b0_c266 = true := rfl

private theorem chk_klMinTree880_t2_b0_n267 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 585 klMinTree880_t2_b0_n267 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c264 chk_klMinTree880_t2_b0_c265 chk_klMinTree880_t2_b0_c266

private theorem chk_klMinTree880_t2_b0_n268 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 99 klMinTree880_t2_b0_n268 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n259 chk_klMinTree880_t2_b0_n263 chk_klMinTree880_t2_b0_n267

private theorem chk_klMinTree880_t2_b0_c269 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 180 klMinTree880_t2_b0_c269 = true := rfl

private theorem chk_klMinTree880_t2_b0_c270 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 909 klMinTree880_t2_b0_c270 = true := rfl

private theorem chk_klMinTree880_t2_b0_c271 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1638 klMinTree880_t2_b0_c271 = true := rfl

private theorem chk_klMinTree880_t2_b0_n272 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 180 klMinTree880_t2_b0_n272 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c269 chk_klMinTree880_t2_b0_c270 chk_klMinTree880_t2_b0_c271

private theorem chk_klMinTree880_t2_b0_c273 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 423 klMinTree880_t2_b0_c273 = true := rfl

private theorem chk_klMinTree880_t2_b0_c274 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1152 klMinTree880_t2_b0_c274 = true := rfl

private theorem chk_klMinTree880_t2_b0_c275 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1881 klMinTree880_t2_b0_c275 = true := rfl

private theorem chk_klMinTree880_t2_b0_n276 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 423 klMinTree880_t2_b0_n276 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c273 chk_klMinTree880_t2_b0_c274 chk_klMinTree880_t2_b0_c275

private theorem chk_klMinTree880_t2_b0_c277 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 666 klMinTree880_t2_b0_c277 = true := rfl

private theorem chk_klMinTree880_t2_b0_c278 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1395 klMinTree880_t2_b0_c278 = true := rfl

private theorem chk_klMinTree880_t2_b0_c279 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2124 klMinTree880_t2_b0_c279 = true := rfl

private theorem chk_klMinTree880_t2_b0_n280 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 666 klMinTree880_t2_b0_n280 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c277 chk_klMinTree880_t2_b0_c278 chk_klMinTree880_t2_b0_c279

private theorem chk_klMinTree880_t2_b0_n281 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 180 klMinTree880_t2_b0_n281 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n272 chk_klMinTree880_t2_b0_n276 chk_klMinTree880_t2_b0_n280

private theorem chk_klMinTree880_t2_b0_n282 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 18 klMinTree880_t2_b0_n282 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n255 chk_klMinTree880_t2_b0_n268 chk_klMinTree880_t2_b0_n281

private theorem chk_klMinTree880_t2_b0_c283 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 45 klMinTree880_t2_b0_c283 = true := rfl

private theorem chk_klMinTree880_t2_b0_c284 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 774 klMinTree880_t2_b0_c284 = true := rfl

private theorem chk_klMinTree880_t2_b0_c285 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1503 klMinTree880_t2_b0_c285 = true := rfl

private theorem chk_klMinTree880_t2_b0_n286 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 45 klMinTree880_t2_b0_n286 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c283 chk_klMinTree880_t2_b0_c284 chk_klMinTree880_t2_b0_c285

private theorem chk_klMinTree880_t2_b0_c287 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 288 klMinTree880_t2_b0_c287 = true := rfl

private theorem chk_klMinTree880_t2_b0_c288 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1017 klMinTree880_t2_b0_c288 = true := rfl

private theorem chk_klMinTree880_t2_b0_c289 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1746 klMinTree880_t2_b0_c289 = true := rfl

private theorem chk_klMinTree880_t2_b0_n290 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 288 klMinTree880_t2_b0_n290 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c287 chk_klMinTree880_t2_b0_c288 chk_klMinTree880_t2_b0_c289

private theorem chk_klMinTree880_t2_b0_c291 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 531 klMinTree880_t2_b0_c291 = true := rfl

private theorem chk_klMinTree880_t2_b0_c292 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1260 klMinTree880_t2_b0_c292 = true := rfl

private theorem chk_klMinTree880_t2_b0_c293 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1989 klMinTree880_t2_b0_c293 = true := rfl

private theorem chk_klMinTree880_t2_b0_n294 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 531 klMinTree880_t2_b0_n294 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c291 chk_klMinTree880_t2_b0_c292 chk_klMinTree880_t2_b0_c293

private theorem chk_klMinTree880_t2_b0_n295 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 45 klMinTree880_t2_b0_n295 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n286 chk_klMinTree880_t2_b0_n290 chk_klMinTree880_t2_b0_n294

private theorem chk_klMinTree880_t2_b0_c296 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 126 klMinTree880_t2_b0_c296 = true := rfl

private theorem chk_klMinTree880_t2_b0_c297 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 855 klMinTree880_t2_b0_c297 = true := rfl

private theorem chk_klMinTree880_t2_b0_c298 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1584 klMinTree880_t2_b0_c298 = true := rfl

private theorem chk_klMinTree880_t2_b0_n299 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 126 klMinTree880_t2_b0_n299 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c296 chk_klMinTree880_t2_b0_c297 chk_klMinTree880_t2_b0_c298

private theorem chk_klMinTree880_t2_b0_c300 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 369 klMinTree880_t2_b0_c300 = true := rfl

private theorem chk_klMinTree880_t2_b0_c301 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1098 klMinTree880_t2_b0_c301 = true := rfl

private theorem chk_klMinTree880_t2_b0_c302 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1827 klMinTree880_t2_b0_c302 = true := rfl

private theorem chk_klMinTree880_t2_b0_n303 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 369 klMinTree880_t2_b0_n303 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c300 chk_klMinTree880_t2_b0_c301 chk_klMinTree880_t2_b0_c302

private theorem chk_klMinTree880_t2_b0_c304 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 612 klMinTree880_t2_b0_c304 = true := rfl

private theorem chk_klMinTree880_t2_b0_c305 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1341 klMinTree880_t2_b0_c305 = true := rfl

private theorem chk_klMinTree880_t2_b0_c306 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2070 klMinTree880_t2_b0_c306 = true := rfl

private theorem chk_klMinTree880_t2_b0_n307 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 612 klMinTree880_t2_b0_n307 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c304 chk_klMinTree880_t2_b0_c305 chk_klMinTree880_t2_b0_c306

private theorem chk_klMinTree880_t2_b0_n308 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 126 klMinTree880_t2_b0_n308 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n299 chk_klMinTree880_t2_b0_n303 chk_klMinTree880_t2_b0_n307

private theorem chk_klMinTree880_t2_b0_c309 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 207 klMinTree880_t2_b0_c309 = true := rfl

private theorem chk_klMinTree880_t2_b0_c310 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 936 klMinTree880_t2_b0_c310 = true := rfl

private theorem chk_klMinTree880_t2_b0_c311 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1665 klMinTree880_t2_b0_c311 = true := rfl

private theorem chk_klMinTree880_t2_b0_n312 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 207 klMinTree880_t2_b0_n312 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c309 chk_klMinTree880_t2_b0_c310 chk_klMinTree880_t2_b0_c311

private theorem chk_klMinTree880_t2_b0_c313 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 450 klMinTree880_t2_b0_c313 = true := rfl

private theorem chk_klMinTree880_t2_b0_c314 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1179 klMinTree880_t2_b0_c314 = true := rfl

private theorem chk_klMinTree880_t2_b0_c315 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1908 klMinTree880_t2_b0_c315 = true := rfl

private theorem chk_klMinTree880_t2_b0_n316 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 450 klMinTree880_t2_b0_n316 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c313 chk_klMinTree880_t2_b0_c314 chk_klMinTree880_t2_b0_c315

private theorem chk_klMinTree880_t2_b0_c317 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 693 klMinTree880_t2_b0_c317 = true := rfl

private theorem chk_klMinTree880_t2_b0_c318 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1422 klMinTree880_t2_b0_c318 = true := rfl

private theorem chk_klMinTree880_t2_b0_c319 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2151 klMinTree880_t2_b0_c319 = true := rfl

private theorem chk_klMinTree880_t2_b0_n320 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 693 klMinTree880_t2_b0_n320 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c317 chk_klMinTree880_t2_b0_c318 chk_klMinTree880_t2_b0_c319

private theorem chk_klMinTree880_t2_b0_n321 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 207 klMinTree880_t2_b0_n321 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n312 chk_klMinTree880_t2_b0_n316 chk_klMinTree880_t2_b0_n320

private theorem chk_klMinTree880_t2_b0_n322 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 45 klMinTree880_t2_b0_n322 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n295 chk_klMinTree880_t2_b0_n308 chk_klMinTree880_t2_b0_n321

private theorem chk_klMinTree880_t2_b0_c323 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 72 klMinTree880_t2_b0_c323 = true := rfl

private theorem chk_klMinTree880_t2_b0_c324 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 801 klMinTree880_t2_b0_c324 = true := rfl

private theorem chk_klMinTree880_t2_b0_c325 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1530 klMinTree880_t2_b0_c325 = true := rfl

private theorem chk_klMinTree880_t2_b0_n326 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 72 klMinTree880_t2_b0_n326 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c323 chk_klMinTree880_t2_b0_c324 chk_klMinTree880_t2_b0_c325

private theorem chk_klMinTree880_t2_b0_c327 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 315 klMinTree880_t2_b0_c327 = true := rfl

private theorem chk_klMinTree880_t2_b0_c328 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1044 klMinTree880_t2_b0_c328 = true := rfl

private theorem chk_klMinTree880_t2_b0_c329 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1773 klMinTree880_t2_b0_c329 = true := rfl

private theorem chk_klMinTree880_t2_b0_n330 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 315 klMinTree880_t2_b0_n330 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c327 chk_klMinTree880_t2_b0_c328 chk_klMinTree880_t2_b0_c329

private theorem chk_klMinTree880_t2_b0_c331 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 558 klMinTree880_t2_b0_c331 = true := rfl

private theorem chk_klMinTree880_t2_b0_c332 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1287 klMinTree880_t2_b0_c332 = true := rfl

private theorem chk_klMinTree880_t2_b0_c333 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2016 klMinTree880_t2_b0_c333 = true := rfl

private theorem chk_klMinTree880_t2_b0_n334 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 558 klMinTree880_t2_b0_n334 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c331 chk_klMinTree880_t2_b0_c332 chk_klMinTree880_t2_b0_c333

private theorem chk_klMinTree880_t2_b0_n335 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 72 klMinTree880_t2_b0_n335 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n326 chk_klMinTree880_t2_b0_n330 chk_klMinTree880_t2_b0_n334

private theorem chk_klMinTree880_t2_b0_c336 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 153 klMinTree880_t2_b0_c336 = true := rfl

private theorem chk_klMinTree880_t2_b0_c337 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 882 klMinTree880_t2_b0_c337 = true := rfl

private theorem chk_klMinTree880_t2_b0_c338 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1611 klMinTree880_t2_b0_c338 = true := rfl

private theorem chk_klMinTree880_t2_b0_n339 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 153 klMinTree880_t2_b0_n339 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c336 chk_klMinTree880_t2_b0_c337 chk_klMinTree880_t2_b0_c338

private theorem chk_klMinTree880_t2_b0_c340 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 396 klMinTree880_t2_b0_c340 = true := rfl

private theorem chk_klMinTree880_t2_b0_c341 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1125 klMinTree880_t2_b0_c341 = true := rfl

private theorem chk_klMinTree880_t2_b0_c342 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1854 klMinTree880_t2_b0_c342 = true := rfl

private theorem chk_klMinTree880_t2_b0_n343 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 396 klMinTree880_t2_b0_n343 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c340 chk_klMinTree880_t2_b0_c341 chk_klMinTree880_t2_b0_c342

private theorem chk_klMinTree880_t2_b0_c344 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 639 klMinTree880_t2_b0_c344 = true := rfl

private theorem chk_klMinTree880_t2_b0_c345 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1368 klMinTree880_t2_b0_c345 = true := rfl

private theorem chk_klMinTree880_t2_b0_c346 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2097 klMinTree880_t2_b0_c346 = true := rfl

private theorem chk_klMinTree880_t2_b0_n347 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 639 klMinTree880_t2_b0_n347 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c344 chk_klMinTree880_t2_b0_c345 chk_klMinTree880_t2_b0_c346

private theorem chk_klMinTree880_t2_b0_n348 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 153 klMinTree880_t2_b0_n348 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n339 chk_klMinTree880_t2_b0_n343 chk_klMinTree880_t2_b0_n347

private theorem chk_klMinTree880_t2_b0_c349 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 234 klMinTree880_t2_b0_c349 = true := rfl

private theorem chk_klMinTree880_t2_b0_c350 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 963 klMinTree880_t2_b0_c350 = true := rfl

private theorem chk_klMinTree880_t2_b0_c351 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1692 klMinTree880_t2_b0_c351 = true := rfl

private theorem chk_klMinTree880_t2_b0_n352 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 234 klMinTree880_t2_b0_n352 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c349 chk_klMinTree880_t2_b0_c350 chk_klMinTree880_t2_b0_c351

private theorem chk_klMinTree880_t2_b0_c353 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 477 klMinTree880_t2_b0_c353 = true := rfl

private theorem chk_klMinTree880_t2_b0_c354 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1206 klMinTree880_t2_b0_c354 = true := rfl

private theorem chk_klMinTree880_t2_b0_c355 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1935 klMinTree880_t2_b0_c355 = true := rfl

private theorem chk_klMinTree880_t2_b0_n356 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 477 klMinTree880_t2_b0_n356 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c353 chk_klMinTree880_t2_b0_c354 chk_klMinTree880_t2_b0_c355

private theorem chk_klMinTree880_t2_b0_c357 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 720 klMinTree880_t2_b0_c357 = true := rfl

private theorem chk_klMinTree880_t2_b0_c358 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1449 klMinTree880_t2_b0_c358 = true := rfl

private theorem chk_klMinTree880_t2_b0_c359 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2178 klMinTree880_t2_b0_c359 = true := rfl

private theorem chk_klMinTree880_t2_b0_n360 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 720 klMinTree880_t2_b0_n360 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c357 chk_klMinTree880_t2_b0_c358 chk_klMinTree880_t2_b0_c359

private theorem chk_klMinTree880_t2_b0_n361 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 234 klMinTree880_t2_b0_n361 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n352 chk_klMinTree880_t2_b0_n356 chk_klMinTree880_t2_b0_n360

private theorem chk_klMinTree880_t2_b0_n362 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 72 klMinTree880_t2_b0_n362 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n335 chk_klMinTree880_t2_b0_n348 chk_klMinTree880_t2_b0_n361

private theorem chk_klMinTree880_t2_p002 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 18 klMinTree880_t2_p002 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n282 chk_klMinTree880_t2_b0_n322 chk_klMinTree880_t2_b0_n362

private theorem chk_klMinTree880_t2_b0_c363 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 3 klMinTree880_t2_b0_c363 = true := rfl

private theorem chk_klMinTree880_t2_b0_c364 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 732 klMinTree880_t2_b0_c364 = true := rfl

private theorem chk_klMinTree880_t2_b0_c365 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1461 klMinTree880_t2_b0_c365 = true := rfl

private theorem chk_klMinTree880_t2_b0_n366 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 3 klMinTree880_t2_b0_n366 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c363 chk_klMinTree880_t2_b0_c364 chk_klMinTree880_t2_b0_c365

private theorem chk_klMinTree880_t2_b0_c367 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 246 klMinTree880_t2_b0_c367 = true := rfl

private theorem chk_klMinTree880_t2_b0_c368 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 975 klMinTree880_t2_b0_c368 = true := rfl

private theorem chk_klMinTree880_t2_b0_c369 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1704 klMinTree880_t2_b0_c369 = true := rfl

private theorem chk_klMinTree880_t2_b0_n370 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 246 klMinTree880_t2_b0_n370 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c367 chk_klMinTree880_t2_b0_c368 chk_klMinTree880_t2_b0_c369

private theorem chk_klMinTree880_t2_b0_c371 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 489 klMinTree880_t2_b0_c371 = true := rfl

private theorem chk_klMinTree880_t2_b0_c372 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1218 klMinTree880_t2_b0_c372 = true := rfl

private theorem chk_klMinTree880_t2_b0_c373 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1947 klMinTree880_t2_b0_c373 = true := rfl

private theorem chk_klMinTree880_t2_b0_n374 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 489 klMinTree880_t2_b0_n374 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c371 chk_klMinTree880_t2_b0_c372 chk_klMinTree880_t2_b0_c373

private theorem chk_klMinTree880_t2_b0_n375 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 3 klMinTree880_t2_b0_n375 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n366 chk_klMinTree880_t2_b0_n370 chk_klMinTree880_t2_b0_n374

private theorem chk_klMinTree880_t2_b0_c376 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 84 klMinTree880_t2_b0_c376 = true := rfl

private theorem chk_klMinTree880_t2_b0_c377 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 813 klMinTree880_t2_b0_c377 = true := rfl

private theorem chk_klMinTree880_t2_b0_c378 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1542 klMinTree880_t2_b0_c378 = true := rfl

private theorem chk_klMinTree880_t2_b0_n379 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 84 klMinTree880_t2_b0_n379 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c376 chk_klMinTree880_t2_b0_c377 chk_klMinTree880_t2_b0_c378

private theorem chk_klMinTree880_t2_b0_c380 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 327 klMinTree880_t2_b0_c380 = true := rfl

private theorem chk_klMinTree880_t2_b0_c381 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1056 klMinTree880_t2_b0_c381 = true := rfl

private theorem chk_klMinTree880_t2_b0_c382 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1785 klMinTree880_t2_b0_c382 = true := rfl

private theorem chk_klMinTree880_t2_b0_n383 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 327 klMinTree880_t2_b0_n383 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c380 chk_klMinTree880_t2_b0_c381 chk_klMinTree880_t2_b0_c382

private theorem chk_klMinTree880_t2_b0_c384 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 570 klMinTree880_t2_b0_c384 = true := rfl

private theorem chk_klMinTree880_t2_b0_c385 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1299 klMinTree880_t2_b0_c385 = true := rfl

private theorem chk_klMinTree880_t2_b0_c386 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2028 klMinTree880_t2_b0_c386 = true := rfl

private theorem chk_klMinTree880_t2_b0_n387 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 570 klMinTree880_t2_b0_n387 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c384 chk_klMinTree880_t2_b0_c385 chk_klMinTree880_t2_b0_c386

private theorem chk_klMinTree880_t2_b0_n388 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 84 klMinTree880_t2_b0_n388 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n379 chk_klMinTree880_t2_b0_n383 chk_klMinTree880_t2_b0_n387

private theorem chk_klMinTree880_t2_b0_c389 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 165 klMinTree880_t2_b0_c389 = true := rfl

private theorem chk_klMinTree880_t2_b0_c390 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 894 klMinTree880_t2_b0_c390 = true := rfl

private theorem chk_klMinTree880_t2_b0_c391 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1623 klMinTree880_t2_b0_c391 = true := rfl

private theorem chk_klMinTree880_t2_b0_n392 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 165 klMinTree880_t2_b0_n392 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c389 chk_klMinTree880_t2_b0_c390 chk_klMinTree880_t2_b0_c391

private theorem chk_klMinTree880_t2_b0_c393 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 408 klMinTree880_t2_b0_c393 = true := rfl

private theorem chk_klMinTree880_t2_b0_c394 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1137 klMinTree880_t2_b0_c394 = true := rfl

private theorem chk_klMinTree880_t2_b0_c395 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1866 klMinTree880_t2_b0_c395 = true := rfl

private theorem chk_klMinTree880_t2_b0_n396 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 408 klMinTree880_t2_b0_n396 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c393 chk_klMinTree880_t2_b0_c394 chk_klMinTree880_t2_b0_c395

private theorem chk_klMinTree880_t2_b0_c397 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 651 klMinTree880_t2_b0_c397 = true := rfl

private theorem chk_klMinTree880_t2_b0_c398 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1380 klMinTree880_t2_b0_c398 = true := rfl

private theorem chk_klMinTree880_t2_b0_c399 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2109 klMinTree880_t2_b0_c399 = true := rfl

private theorem chk_klMinTree880_t2_b0_n400 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 651 klMinTree880_t2_b0_n400 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c397 chk_klMinTree880_t2_b0_c398 chk_klMinTree880_t2_b0_c399

private theorem chk_klMinTree880_t2_b0_n401 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 165 klMinTree880_t2_b0_n401 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n392 chk_klMinTree880_t2_b0_n396 chk_klMinTree880_t2_b0_n400

private theorem chk_klMinTree880_t2_b0_n402 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 3 klMinTree880_t2_b0_n402 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n375 chk_klMinTree880_t2_b0_n388 chk_klMinTree880_t2_b0_n401

private theorem chk_klMinTree880_t2_b0_c403 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 30 klMinTree880_t2_b0_c403 = true := rfl

private theorem chk_klMinTree880_t2_b0_c404 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 759 klMinTree880_t2_b0_c404 = true := rfl

private theorem chk_klMinTree880_t2_b0_c405 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1488 klMinTree880_t2_b0_c405 = true := rfl

private theorem chk_klMinTree880_t2_b0_n406 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 30 klMinTree880_t2_b0_n406 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c403 chk_klMinTree880_t2_b0_c404 chk_klMinTree880_t2_b0_c405

private theorem chk_klMinTree880_t2_b0_c407 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 273 klMinTree880_t2_b0_c407 = true := rfl

private theorem chk_klMinTree880_t2_b0_c408 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1002 klMinTree880_t2_b0_c408 = true := rfl

private theorem chk_klMinTree880_t2_b0_c409 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1731 klMinTree880_t2_b0_c409 = true := rfl

private theorem chk_klMinTree880_t2_b0_n410 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 273 klMinTree880_t2_b0_n410 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c407 chk_klMinTree880_t2_b0_c408 chk_klMinTree880_t2_b0_c409

private theorem chk_klMinTree880_t2_b0_c411 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 516 klMinTree880_t2_b0_c411 = true := rfl

private theorem chk_klMinTree880_t2_b0_c412 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1245 klMinTree880_t2_b0_c412 = true := rfl

private theorem chk_klMinTree880_t2_b0_c413 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1974 klMinTree880_t2_b0_c413 = true := rfl

private theorem chk_klMinTree880_t2_b0_n414 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 516 klMinTree880_t2_b0_n414 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c411 chk_klMinTree880_t2_b0_c412 chk_klMinTree880_t2_b0_c413

private theorem chk_klMinTree880_t2_b0_n415 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 30 klMinTree880_t2_b0_n415 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n406 chk_klMinTree880_t2_b0_n410 chk_klMinTree880_t2_b0_n414

private theorem chk_klMinTree880_t2_b0_c416 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 111 klMinTree880_t2_b0_c416 = true := rfl

private theorem chk_klMinTree880_t2_b0_c417 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 840 klMinTree880_t2_b0_c417 = true := rfl

private theorem chk_klMinTree880_t2_b0_c418 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1569 klMinTree880_t2_b0_c418 = true := rfl

private theorem chk_klMinTree880_t2_b0_n419 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 111 klMinTree880_t2_b0_n419 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c416 chk_klMinTree880_t2_b0_c417 chk_klMinTree880_t2_b0_c418

private theorem chk_klMinTree880_t2_b0_c420 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 354 klMinTree880_t2_b0_c420 = true := rfl

private theorem chk_klMinTree880_t2_b0_c421 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1083 klMinTree880_t2_b0_c421 = true := rfl

private theorem chk_klMinTree880_t2_b0_c422 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1812 klMinTree880_t2_b0_c422 = true := rfl

private theorem chk_klMinTree880_t2_b0_n423 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 354 klMinTree880_t2_b0_n423 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c420 chk_klMinTree880_t2_b0_c421 chk_klMinTree880_t2_b0_c422

private theorem chk_klMinTree880_t2_b0_c424 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 597 klMinTree880_t2_b0_c424 = true := rfl

private theorem chk_klMinTree880_t2_b0_c425 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1326 klMinTree880_t2_b0_c425 = true := rfl

private theorem chk_klMinTree880_t2_b0_c426 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2055 klMinTree880_t2_b0_c426 = true := rfl

private theorem chk_klMinTree880_t2_b0_n427 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 597 klMinTree880_t2_b0_n427 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c424 chk_klMinTree880_t2_b0_c425 chk_klMinTree880_t2_b0_c426

private theorem chk_klMinTree880_t2_b0_n428 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 111 klMinTree880_t2_b0_n428 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n419 chk_klMinTree880_t2_b0_n423 chk_klMinTree880_t2_b0_n427

private theorem chk_klMinTree880_t2_b0_c429 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 192 klMinTree880_t2_b0_c429 = true := rfl

private theorem chk_klMinTree880_t2_b0_c430 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 921 klMinTree880_t2_b0_c430 = true := rfl

private theorem chk_klMinTree880_t2_b0_c431 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1650 klMinTree880_t2_b0_c431 = true := rfl

private theorem chk_klMinTree880_t2_b0_n432 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 192 klMinTree880_t2_b0_n432 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c429 chk_klMinTree880_t2_b0_c430 chk_klMinTree880_t2_b0_c431

private theorem chk_klMinTree880_t2_b0_c433 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 435 klMinTree880_t2_b0_c433 = true := rfl

private theorem chk_klMinTree880_t2_b0_c434 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1164 klMinTree880_t2_b0_c434 = true := rfl

private theorem chk_klMinTree880_t2_b0_c435 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1893 klMinTree880_t2_b0_c435 = true := rfl

private theorem chk_klMinTree880_t2_b0_n436 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 435 klMinTree880_t2_b0_n436 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c433 chk_klMinTree880_t2_b0_c434 chk_klMinTree880_t2_b0_c435

private theorem chk_klMinTree880_t2_b0_c437 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 678 klMinTree880_t2_b0_c437 = true := rfl

private theorem chk_klMinTree880_t2_b0_c438 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1407 klMinTree880_t2_b0_c438 = true := rfl

private theorem chk_klMinTree880_t2_b0_c439 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2136 klMinTree880_t2_b0_c439 = true := rfl

private theorem chk_klMinTree880_t2_b0_n440 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 678 klMinTree880_t2_b0_n440 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c437 chk_klMinTree880_t2_b0_c438 chk_klMinTree880_t2_b0_c439

private theorem chk_klMinTree880_t2_b0_n441 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 192 klMinTree880_t2_b0_n441 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n432 chk_klMinTree880_t2_b0_n436 chk_klMinTree880_t2_b0_n440

private theorem chk_klMinTree880_t2_b0_n442 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 30 klMinTree880_t2_b0_n442 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n415 chk_klMinTree880_t2_b0_n428 chk_klMinTree880_t2_b0_n441

private theorem chk_klMinTree880_t2_b0_c443 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 57 klMinTree880_t2_b0_c443 = true := rfl

private theorem chk_klMinTree880_t2_b0_c444 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 786 klMinTree880_t2_b0_c444 = true := rfl

private theorem chk_klMinTree880_t2_b0_c445 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1515 klMinTree880_t2_b0_c445 = true := rfl

private theorem chk_klMinTree880_t2_b0_n446 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 57 klMinTree880_t2_b0_n446 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c443 chk_klMinTree880_t2_b0_c444 chk_klMinTree880_t2_b0_c445

private theorem chk_klMinTree880_t2_b0_c447 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 300 klMinTree880_t2_b0_c447 = true := rfl

private theorem chk_klMinTree880_t2_b0_c448 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1029 klMinTree880_t2_b0_c448 = true := rfl

private theorem chk_klMinTree880_t2_b0_c449 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1758 klMinTree880_t2_b0_c449 = true := rfl

private theorem chk_klMinTree880_t2_b0_n450 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 300 klMinTree880_t2_b0_n450 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c447 chk_klMinTree880_t2_b0_c448 chk_klMinTree880_t2_b0_c449

private theorem chk_klMinTree880_t2_b0_c451 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 543 klMinTree880_t2_b0_c451 = true := rfl

private theorem chk_klMinTree880_t2_b0_c452 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1272 klMinTree880_t2_b0_c452 = true := rfl

private theorem chk_klMinTree880_t2_b0_c453 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2001 klMinTree880_t2_b0_c453 = true := rfl

private theorem chk_klMinTree880_t2_b0_n454 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 543 klMinTree880_t2_b0_n454 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c451 chk_klMinTree880_t2_b0_c452 chk_klMinTree880_t2_b0_c453

private theorem chk_klMinTree880_t2_b0_n455 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 57 klMinTree880_t2_b0_n455 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n446 chk_klMinTree880_t2_b0_n450 chk_klMinTree880_t2_b0_n454

private theorem chk_klMinTree880_t2_b0_c456 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 138 klMinTree880_t2_b0_c456 = true := rfl

private theorem chk_klMinTree880_t2_b0_c457 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 867 klMinTree880_t2_b0_c457 = true := rfl

private theorem chk_klMinTree880_t2_b0_c458 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1596 klMinTree880_t2_b0_c458 = true := rfl

private theorem chk_klMinTree880_t2_b0_n459 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 138 klMinTree880_t2_b0_n459 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c456 chk_klMinTree880_t2_b0_c457 chk_klMinTree880_t2_b0_c458

private theorem chk_klMinTree880_t2_b0_c460 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 381 klMinTree880_t2_b0_c460 = true := rfl

private theorem chk_klMinTree880_t2_b0_c461 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1110 klMinTree880_t2_b0_c461 = true := rfl

private theorem chk_klMinTree880_t2_b0_c462 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1839 klMinTree880_t2_b0_c462 = true := rfl

private theorem chk_klMinTree880_t2_b0_n463 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 381 klMinTree880_t2_b0_n463 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c460 chk_klMinTree880_t2_b0_c461 chk_klMinTree880_t2_b0_c462

private theorem chk_klMinTree880_t2_b0_c464 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 624 klMinTree880_t2_b0_c464 = true := rfl

private theorem chk_klMinTree880_t2_b0_c465 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1353 klMinTree880_t2_b0_c465 = true := rfl

private theorem chk_klMinTree880_t2_b0_c466 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2082 klMinTree880_t2_b0_c466 = true := rfl

private theorem chk_klMinTree880_t2_b0_n467 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 624 klMinTree880_t2_b0_n467 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c464 chk_klMinTree880_t2_b0_c465 chk_klMinTree880_t2_b0_c466

private theorem chk_klMinTree880_t2_b0_n468 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 138 klMinTree880_t2_b0_n468 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n459 chk_klMinTree880_t2_b0_n463 chk_klMinTree880_t2_b0_n467

private theorem chk_klMinTree880_t2_b0_c469 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 219 klMinTree880_t2_b0_c469 = true := rfl

private theorem chk_klMinTree880_t2_b0_c470 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 948 klMinTree880_t2_b0_c470 = true := rfl

private theorem chk_klMinTree880_t2_b0_c471 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1677 klMinTree880_t2_b0_c471 = true := rfl

private theorem chk_klMinTree880_t2_b0_n472 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 219 klMinTree880_t2_b0_n472 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c469 chk_klMinTree880_t2_b0_c470 chk_klMinTree880_t2_b0_c471

private theorem chk_klMinTree880_t2_b0_c473 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 462 klMinTree880_t2_b0_c473 = true := rfl

private theorem chk_klMinTree880_t2_b0_c474 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1191 klMinTree880_t2_b0_c474 = true := rfl

private theorem chk_klMinTree880_t2_b0_c475 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1920 klMinTree880_t2_b0_c475 = true := rfl

private theorem chk_klMinTree880_t2_b0_n476 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 462 klMinTree880_t2_b0_n476 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c473 chk_klMinTree880_t2_b0_c474 chk_klMinTree880_t2_b0_c475

private theorem chk_klMinTree880_t2_b0_c477 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 705 klMinTree880_t2_b0_c477 = true := rfl

private theorem chk_klMinTree880_t2_b0_c478 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1434 klMinTree880_t2_b0_c478 = true := rfl

private theorem chk_klMinTree880_t2_b0_c479 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2163 klMinTree880_t2_b0_c479 = true := rfl

private theorem chk_klMinTree880_t2_b0_n480 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 705 klMinTree880_t2_b0_n480 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c477 chk_klMinTree880_t2_b0_c478 chk_klMinTree880_t2_b0_c479

private theorem chk_klMinTree880_t2_b0_n481 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 219 klMinTree880_t2_b0_n481 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n472 chk_klMinTree880_t2_b0_n476 chk_klMinTree880_t2_b0_n480

private theorem chk_klMinTree880_t2_b0_n482 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 57 klMinTree880_t2_b0_n482 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n455 chk_klMinTree880_t2_b0_n468 chk_klMinTree880_t2_b0_n481

private theorem chk_klMinTree880_t2_p010 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 3 klMinTree880_t2_p010 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n402 chk_klMinTree880_t2_b0_n442 chk_klMinTree880_t2_b0_n482

private theorem chk_klMinTree880_t2_b0_c483 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 12 klMinTree880_t2_b0_c483 = true := rfl

private theorem chk_klMinTree880_t2_b0_c484 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 741 klMinTree880_t2_b0_c484 = true := rfl

private theorem chk_klMinTree880_t2_b0_c485 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1470 klMinTree880_t2_b0_c485 = true := rfl

private theorem chk_klMinTree880_t2_b0_n486 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 12 klMinTree880_t2_b0_n486 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c483 chk_klMinTree880_t2_b0_c484 chk_klMinTree880_t2_b0_c485

private theorem chk_klMinTree880_t2_b0_c487 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 255 klMinTree880_t2_b0_c487 = true := rfl

private theorem chk_klMinTree880_t2_b0_c488 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 984 klMinTree880_t2_b0_c488 = true := rfl

private theorem chk_klMinTree880_t2_b0_c489 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1713 klMinTree880_t2_b0_c489 = true := rfl

private theorem chk_klMinTree880_t2_b0_n490 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 255 klMinTree880_t2_b0_n490 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c487 chk_klMinTree880_t2_b0_c488 chk_klMinTree880_t2_b0_c489

private theorem chk_klMinTree880_t2_b0_c491 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 498 klMinTree880_t2_b0_c491 = true := rfl

private theorem chk_klMinTree880_t2_b0_c492 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1227 klMinTree880_t2_b0_c492 = true := rfl

private theorem chk_klMinTree880_t2_b0_c493 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1956 klMinTree880_t2_b0_c493 = true := rfl

private theorem chk_klMinTree880_t2_b0_n494 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 498 klMinTree880_t2_b0_n494 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c491 chk_klMinTree880_t2_b0_c492 chk_klMinTree880_t2_b0_c493

private theorem chk_klMinTree880_t2_b0_n495 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 12 klMinTree880_t2_b0_n495 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n486 chk_klMinTree880_t2_b0_n490 chk_klMinTree880_t2_b0_n494

private theorem chk_klMinTree880_t2_b0_c496 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 93 klMinTree880_t2_b0_c496 = true := rfl

private theorem chk_klMinTree880_t2_b0_c497 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 822 klMinTree880_t2_b0_c497 = true := rfl

private theorem chk_klMinTree880_t2_b0_c498 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1551 klMinTree880_t2_b0_c498 = true := rfl

private theorem chk_klMinTree880_t2_b0_n499 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 93 klMinTree880_t2_b0_n499 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c496 chk_klMinTree880_t2_b0_c497 chk_klMinTree880_t2_b0_c498

private theorem chk_klMinTree880_t2_b0_c500 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 336 klMinTree880_t2_b0_c500 = true := rfl

private theorem chk_klMinTree880_t2_b0_c501 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1065 klMinTree880_t2_b0_c501 = true := rfl

private theorem chk_klMinTree880_t2_b0_c502 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1794 klMinTree880_t2_b0_c502 = true := rfl

private theorem chk_klMinTree880_t2_b0_n503 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 336 klMinTree880_t2_b0_n503 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c500 chk_klMinTree880_t2_b0_c501 chk_klMinTree880_t2_b0_c502

private theorem chk_klMinTree880_t2_b0_c504 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 579 klMinTree880_t2_b0_c504 = true := rfl

private theorem chk_klMinTree880_t2_b0_c505 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1308 klMinTree880_t2_b0_c505 = true := rfl

private theorem chk_klMinTree880_t2_b0_c506 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2037 klMinTree880_t2_b0_c506 = true := rfl

private theorem chk_klMinTree880_t2_b0_n507 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 579 klMinTree880_t2_b0_n507 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c504 chk_klMinTree880_t2_b0_c505 chk_klMinTree880_t2_b0_c506

private theorem chk_klMinTree880_t2_b0_n508 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 93 klMinTree880_t2_b0_n508 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n499 chk_klMinTree880_t2_b0_n503 chk_klMinTree880_t2_b0_n507

private theorem chk_klMinTree880_t2_b0_c509 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 174 klMinTree880_t2_b0_c509 = true := rfl

private theorem chk_klMinTree880_t2_b0_c510 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 903 klMinTree880_t2_b0_c510 = true := rfl

private theorem chk_klMinTree880_t2_b0_c511 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1632 klMinTree880_t2_b0_c511 = true := rfl

private theorem chk_klMinTree880_t2_b0_n512 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 174 klMinTree880_t2_b0_n512 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c509 chk_klMinTree880_t2_b0_c510 chk_klMinTree880_t2_b0_c511

private theorem chk_klMinTree880_t2_b0_c513 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 417 klMinTree880_t2_b0_c513 = true := rfl

private theorem chk_klMinTree880_t2_b0_c514 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1146 klMinTree880_t2_b0_c514 = true := rfl

private theorem chk_klMinTree880_t2_b0_c515 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1875 klMinTree880_t2_b0_c515 = true := rfl

private theorem chk_klMinTree880_t2_b0_n516 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 417 klMinTree880_t2_b0_n516 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c513 chk_klMinTree880_t2_b0_c514 chk_klMinTree880_t2_b0_c515

private theorem chk_klMinTree880_t2_b0_c517 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 660 klMinTree880_t2_b0_c517 = true := rfl

private theorem chk_klMinTree880_t2_b0_c518 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1389 klMinTree880_t2_b0_c518 = true := rfl

private theorem chk_klMinTree880_t2_b0_c519 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2118 klMinTree880_t2_b0_c519 = true := rfl

private theorem chk_klMinTree880_t2_b0_n520 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 660 klMinTree880_t2_b0_n520 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c517 chk_klMinTree880_t2_b0_c518 chk_klMinTree880_t2_b0_c519

private theorem chk_klMinTree880_t2_b0_n521 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 174 klMinTree880_t2_b0_n521 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n512 chk_klMinTree880_t2_b0_n516 chk_klMinTree880_t2_b0_n520

private theorem chk_klMinTree880_t2_b0_n522 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 12 klMinTree880_t2_b0_n522 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n495 chk_klMinTree880_t2_b0_n508 chk_klMinTree880_t2_b0_n521

private theorem chk_klMinTree880_t2_b0_c523 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 39 klMinTree880_t2_b0_c523 = true := rfl

private theorem chk_klMinTree880_t2_b0_c524 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 768 klMinTree880_t2_b0_c524 = true := rfl

private theorem chk_klMinTree880_t2_b0_c525 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1497 klMinTree880_t2_b0_c525 = true := rfl

private theorem chk_klMinTree880_t2_b0_n526 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 39 klMinTree880_t2_b0_n526 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c523 chk_klMinTree880_t2_b0_c524 chk_klMinTree880_t2_b0_c525

private theorem chk_klMinTree880_t2_b0_c527 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 282 klMinTree880_t2_b0_c527 = true := rfl

private theorem chk_klMinTree880_t2_b0_c528 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1011 klMinTree880_t2_b0_c528 = true := rfl

private theorem chk_klMinTree880_t2_b0_c529 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1740 klMinTree880_t2_b0_c529 = true := rfl

private theorem chk_klMinTree880_t2_b0_n530 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 282 klMinTree880_t2_b0_n530 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c527 chk_klMinTree880_t2_b0_c528 chk_klMinTree880_t2_b0_c529

private theorem chk_klMinTree880_t2_b0_c531 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 525 klMinTree880_t2_b0_c531 = true := rfl

private theorem chk_klMinTree880_t2_b0_c532 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1254 klMinTree880_t2_b0_c532 = true := rfl

private theorem chk_klMinTree880_t2_b0_c533 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1983 klMinTree880_t2_b0_c533 = true := rfl

private theorem chk_klMinTree880_t2_b0_n534 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 525 klMinTree880_t2_b0_n534 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c531 chk_klMinTree880_t2_b0_c532 chk_klMinTree880_t2_b0_c533

private theorem chk_klMinTree880_t2_b0_n535 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 39 klMinTree880_t2_b0_n535 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n526 chk_klMinTree880_t2_b0_n530 chk_klMinTree880_t2_b0_n534

private theorem chk_klMinTree880_t2_b0_c536 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 120 klMinTree880_t2_b0_c536 = true := rfl

private theorem chk_klMinTree880_t2_b0_c537 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 849 klMinTree880_t2_b0_c537 = true := rfl

private theorem chk_klMinTree880_t2_b0_c538 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1578 klMinTree880_t2_b0_c538 = true := rfl

private theorem chk_klMinTree880_t2_b0_n539 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 120 klMinTree880_t2_b0_n539 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c536 chk_klMinTree880_t2_b0_c537 chk_klMinTree880_t2_b0_c538

private theorem chk_klMinTree880_t2_b0_c540 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 363 klMinTree880_t2_b0_c540 = true := rfl

private theorem chk_klMinTree880_t2_b0_c541 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1092 klMinTree880_t2_b0_c541 = true := rfl

private theorem chk_klMinTree880_t2_b0_c542 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1821 klMinTree880_t2_b0_c542 = true := rfl

private theorem chk_klMinTree880_t2_b0_n543 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 363 klMinTree880_t2_b0_n543 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c540 chk_klMinTree880_t2_b0_c541 chk_klMinTree880_t2_b0_c542

private theorem chk_klMinTree880_t2_b0_c544 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 606 klMinTree880_t2_b0_c544 = true := rfl

private theorem chk_klMinTree880_t2_b0_c545 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1335 klMinTree880_t2_b0_c545 = true := rfl

private theorem chk_klMinTree880_t2_b0_c546 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2064 klMinTree880_t2_b0_c546 = true := rfl

private theorem chk_klMinTree880_t2_b0_n547 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 606 klMinTree880_t2_b0_n547 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c544 chk_klMinTree880_t2_b0_c545 chk_klMinTree880_t2_b0_c546

private theorem chk_klMinTree880_t2_b0_n548 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 120 klMinTree880_t2_b0_n548 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n539 chk_klMinTree880_t2_b0_n543 chk_klMinTree880_t2_b0_n547

private theorem chk_klMinTree880_t2_b0_c549 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 201 klMinTree880_t2_b0_c549 = true := rfl

private theorem chk_klMinTree880_t2_b0_c550 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 930 klMinTree880_t2_b0_c550 = true := rfl

private theorem chk_klMinTree880_t2_b0_c551 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1659 klMinTree880_t2_b0_c551 = true := rfl

private theorem chk_klMinTree880_t2_b0_n552 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 201 klMinTree880_t2_b0_n552 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c549 chk_klMinTree880_t2_b0_c550 chk_klMinTree880_t2_b0_c551

private theorem chk_klMinTree880_t2_b0_c553 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 444 klMinTree880_t2_b0_c553 = true := rfl

private theorem chk_klMinTree880_t2_b0_c554 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1173 klMinTree880_t2_b0_c554 = true := rfl

private theorem chk_klMinTree880_t2_b0_c555 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1902 klMinTree880_t2_b0_c555 = true := rfl

private theorem chk_klMinTree880_t2_b0_n556 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 444 klMinTree880_t2_b0_n556 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c553 chk_klMinTree880_t2_b0_c554 chk_klMinTree880_t2_b0_c555

private theorem chk_klMinTree880_t2_b0_c557 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 687 klMinTree880_t2_b0_c557 = true := rfl

private theorem chk_klMinTree880_t2_b0_c558 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1416 klMinTree880_t2_b0_c558 = true := rfl

private theorem chk_klMinTree880_t2_b0_c559 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2145 klMinTree880_t2_b0_c559 = true := rfl

private theorem chk_klMinTree880_t2_b0_n560 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 687 klMinTree880_t2_b0_n560 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c557 chk_klMinTree880_t2_b0_c558 chk_klMinTree880_t2_b0_c559

private theorem chk_klMinTree880_t2_b0_n561 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 201 klMinTree880_t2_b0_n561 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n552 chk_klMinTree880_t2_b0_n556 chk_klMinTree880_t2_b0_n560

private theorem chk_klMinTree880_t2_b0_n562 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 39 klMinTree880_t2_b0_n562 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n535 chk_klMinTree880_t2_b0_n548 chk_klMinTree880_t2_b0_n561

private theorem chk_klMinTree880_t2_b0_c563 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 66 klMinTree880_t2_b0_c563 = true := rfl

private theorem chk_klMinTree880_t2_b0_c564 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 795 klMinTree880_t2_b0_c564 = true := rfl

private theorem chk_klMinTree880_t2_b0_c565 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1524 klMinTree880_t2_b0_c565 = true := rfl

private theorem chk_klMinTree880_t2_b0_n566 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 66 klMinTree880_t2_b0_n566 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c563 chk_klMinTree880_t2_b0_c564 chk_klMinTree880_t2_b0_c565

private theorem chk_klMinTree880_t2_b0_c567 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 309 klMinTree880_t2_b0_c567 = true := rfl

private theorem chk_klMinTree880_t2_b0_c568 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1038 klMinTree880_t2_b0_c568 = true := rfl

private theorem chk_klMinTree880_t2_b0_c569 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1767 klMinTree880_t2_b0_c569 = true := rfl

private theorem chk_klMinTree880_t2_b0_n570 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 309 klMinTree880_t2_b0_n570 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c567 chk_klMinTree880_t2_b0_c568 chk_klMinTree880_t2_b0_c569

private theorem chk_klMinTree880_t2_b0_c571 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 552 klMinTree880_t2_b0_c571 = true := rfl

private theorem chk_klMinTree880_t2_b0_c572 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1281 klMinTree880_t2_b0_c572 = true := rfl

private theorem chk_klMinTree880_t2_b0_c573 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2010 klMinTree880_t2_b0_c573 = true := rfl

private theorem chk_klMinTree880_t2_b0_n574 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 552 klMinTree880_t2_b0_n574 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c571 chk_klMinTree880_t2_b0_c572 chk_klMinTree880_t2_b0_c573

private theorem chk_klMinTree880_t2_b0_n575 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 66 klMinTree880_t2_b0_n575 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n566 chk_klMinTree880_t2_b0_n570 chk_klMinTree880_t2_b0_n574

private theorem chk_klMinTree880_t2_b0_c576 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 147 klMinTree880_t2_b0_c576 = true := rfl

private theorem chk_klMinTree880_t2_b0_c577 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 876 klMinTree880_t2_b0_c577 = true := rfl

private theorem chk_klMinTree880_t2_b0_c578 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1605 klMinTree880_t2_b0_c578 = true := rfl

private theorem chk_klMinTree880_t2_b0_n579 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 147 klMinTree880_t2_b0_n579 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c576 chk_klMinTree880_t2_b0_c577 chk_klMinTree880_t2_b0_c578

private theorem chk_klMinTree880_t2_b0_c580 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 390 klMinTree880_t2_b0_c580 = true := rfl

private theorem chk_klMinTree880_t2_b0_c581 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1119 klMinTree880_t2_b0_c581 = true := rfl

private theorem chk_klMinTree880_t2_b0_c582 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1848 klMinTree880_t2_b0_c582 = true := rfl

private theorem chk_klMinTree880_t2_b0_n583 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 390 klMinTree880_t2_b0_n583 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c580 chk_klMinTree880_t2_b0_c581 chk_klMinTree880_t2_b0_c582

private theorem chk_klMinTree880_t2_b0_c584 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 633 klMinTree880_t2_b0_c584 = true := rfl

private theorem chk_klMinTree880_t2_b0_c585 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1362 klMinTree880_t2_b0_c585 = true := rfl

private theorem chk_klMinTree880_t2_b0_c586 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2091 klMinTree880_t2_b0_c586 = true := rfl

private theorem chk_klMinTree880_t2_b0_n587 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 633 klMinTree880_t2_b0_n587 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c584 chk_klMinTree880_t2_b0_c585 chk_klMinTree880_t2_b0_c586

private theorem chk_klMinTree880_t2_b0_n588 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 147 klMinTree880_t2_b0_n588 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n579 chk_klMinTree880_t2_b0_n583 chk_klMinTree880_t2_b0_n587

private theorem chk_klMinTree880_t2_b0_c589 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 228 klMinTree880_t2_b0_c589 = true := rfl

private theorem chk_klMinTree880_t2_b0_c590 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 957 klMinTree880_t2_b0_c590 = true := rfl

private theorem chk_klMinTree880_t2_b0_c591 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1686 klMinTree880_t2_b0_c591 = true := rfl

private theorem chk_klMinTree880_t2_b0_c592 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3873 klMinTree880_t2_b0_c592 = true := rfl

private theorem chk_klMinTree880_t2_b0_c593 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 6060 klMinTree880_t2_b0_c593 = true := rfl

private theorem chk_klMinTree880_t2_b0_n594 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1686 klMinTree880_t2_b0_n594 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c591 chk_klMinTree880_t2_b0_c592 chk_klMinTree880_t2_b0_c593

private theorem chk_klMinTree880_t2_b0_n595 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 228 klMinTree880_t2_b0_n595 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c589 chk_klMinTree880_t2_b0_c590 chk_klMinTree880_t2_b0_n594

private theorem chk_klMinTree880_t2_b0_c596 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 471 klMinTree880_t2_b0_c596 = true := rfl

private theorem chk_klMinTree880_t2_b0_c597 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1200 klMinTree880_t2_b0_c597 = true := rfl

private theorem chk_klMinTree880_t2_b0_c598 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1929 klMinTree880_t2_b0_c598 = true := rfl

private theorem chk_klMinTree880_t2_b0_n599 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 471 klMinTree880_t2_b0_n599 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c596 chk_klMinTree880_t2_b0_c597 chk_klMinTree880_t2_b0_c598

private theorem chk_klMinTree880_t2_b0_c600 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 714 klMinTree880_t2_b0_c600 = true := rfl

private theorem chk_klMinTree880_t2_b0_c601 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1443 klMinTree880_t2_b0_c601 = true := rfl

private theorem chk_klMinTree880_t2_b0_c602 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2172 klMinTree880_t2_b0_c602 = true := rfl

private theorem chk_klMinTree880_t2_b0_n603 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 714 klMinTree880_t2_b0_n603 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_c600 chk_klMinTree880_t2_b0_c601 chk_klMinTree880_t2_b0_c602

private theorem chk_klMinTree880_t2_b0_n604 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 228 klMinTree880_t2_b0_n604 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n595 chk_klMinTree880_t2_b0_n599 chk_klMinTree880_t2_b0_n603

private theorem chk_klMinTree880_t2_b0_n605 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 66 klMinTree880_t2_b0_n605 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n575 chk_klMinTree880_t2_b0_n588 chk_klMinTree880_t2_b0_n604

private theorem chk_klMinTree880_t2_p011 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 12 klMinTree880_t2_p011 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b0_n522 chk_klMinTree880_t2_b0_n562 chk_klMinTree880_t2_b0_n605

/-- Verified `klMinCheckSub2` certificate shard `TwoB` (`79,025` leaves). -/
theorem klMinTree880_checkTwoB :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 18 klMinTree880_t2_p002 = true ∧
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 3 klMinTree880_t2_p010 = true ∧
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 12 klMinTree880_t2_p011 = true :=
  ⟨chk_klMinTree880_t2_p002, chk_klMinTree880_t2_p010, chk_klMinTree880_t2_p011⟩

end
