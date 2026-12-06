module

public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightySevenFiveTreeZero
public import Collatz.KrasikovLagariasEightySevenFiveTreeTwo

/-!
# Krasikov–Lagarias `γ = 7/8` (`0.875`) Check Shard `ZeroB`

Kernel-verified `klMinCheckSub0` leaf-inequality shard covering `4` depth-3 subtrees
(`p011`, `p012`, `p020`, `p021`; `72,732` leaves) of `klMinTree875_t0`.
-/

@[expose] public section

private theorem chk_klMinTree875_t0_c210 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 12 klMinTree875_t0_c210 = true := rfl

private theorem chk_klMinTree875_t0_c211 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 741 klMinTree875_t0_c211 = true := rfl

private theorem chk_klMinTree875_t0_c212 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1470 klMinTree875_t0_c212 = true := rfl

private theorem chk_klMinTree875_t0_n213 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 12 klMinTree875_t0_n213 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c210 chk_klMinTree875_t0_c211 chk_klMinTree875_t0_c212

private theorem chk_klMinTree875_t0_c214 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 255 klMinTree875_t0_c214 = true := rfl

private theorem chk_klMinTree875_t0_c215 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 498 klMinTree875_t0_c215 = true := rfl

private theorem chk_klMinTree875_t0_n216 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 12 klMinTree875_t0_n216 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n213 chk_klMinTree875_t0_c214 chk_klMinTree875_t0_c215

private theorem chk_klMinTree875_t0_c217 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 93 klMinTree875_t0_c217 = true := rfl

private theorem chk_klMinTree875_t0_c218 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 336 klMinTree875_t0_c218 = true := rfl

private theorem chk_klMinTree875_t0_c219 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 579 klMinTree875_t0_c219 = true := rfl

private theorem chk_klMinTree875_t0_n220 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 93 klMinTree875_t0_n220 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c217 chk_klMinTree875_t0_c218 chk_klMinTree875_t0_c219

private theorem chk_klMinTree875_t0_c221 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 174 klMinTree875_t0_c221 = true := rfl

private theorem chk_klMinTree875_t0_c222 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 417 klMinTree875_t0_c222 = true := rfl

private theorem chk_klMinTree875_t0_c223 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 660 klMinTree875_t0_c223 = true := rfl

private theorem chk_klMinTree875_t0_n224 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 174 klMinTree875_t0_n224 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c221 chk_klMinTree875_t0_c222 chk_klMinTree875_t0_c223

private theorem chk_klMinTree875_t0_n225 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 12 klMinTree875_t0_n225 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n216 chk_klMinTree875_t0_n220 chk_klMinTree875_t0_n224

private theorem chk_klMinTree875_t0_c226 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 39 klMinTree875_t0_c226 = true := rfl

private theorem chk_klMinTree875_t0_c227 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 282 klMinTree875_t0_c227 = true := rfl

private theorem chk_klMinTree875_t0_c228 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1011 klMinTree875_t0_c228 = true := rfl

private theorem chk_klMinTree875_t0_c229 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1740 klMinTree875_t0_c229 = true := rfl

private theorem chk_klMinTree875_t0_n230 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 282 klMinTree875_t0_n230 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c227 chk_klMinTree875_t0_c228 chk_klMinTree875_t0_c229

private theorem chk_klMinTree875_t0_c231 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 525 klMinTree875_t0_c231 = true := rfl

private theorem chk_klMinTree875_t0_n232 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 39 klMinTree875_t0_n232 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c226 chk_klMinTree875_t0_n230 chk_klMinTree875_t0_c231

private theorem chk_klMinTree875_t0_c233 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 120 klMinTree875_t0_c233 = true := rfl

private theorem chk_klMinTree875_t0_c234 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 849 klMinTree875_t0_c234 = true := rfl

private theorem chk_klMinTree875_t0_c235 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1578 klMinTree875_t0_c235 = true := rfl

private theorem chk_klMinTree875_t0_n236 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 120 klMinTree875_t0_n236 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c233 chk_klMinTree875_t0_c234 chk_klMinTree875_t0_c235

private theorem chk_klMinTree875_t0_c237 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 363 klMinTree875_t0_c237 = true := rfl

private theorem chk_klMinTree875_t0_c238 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 606 klMinTree875_t0_c238 = true := rfl

private theorem chk_klMinTree875_t0_n239 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 120 klMinTree875_t0_n239 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n236 chk_klMinTree875_t0_c237 chk_klMinTree875_t0_c238

private theorem chk_klMinTree875_t0_c240 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 201 klMinTree875_t0_c240 = true := rfl

private theorem chk_klMinTree875_t0_c241 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 444 klMinTree875_t0_c241 = true := rfl

private theorem chk_klMinTree875_t0_c242 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 687 klMinTree875_t0_c242 = true := rfl

private theorem chk_klMinTree875_t0_n243 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 201 klMinTree875_t0_n243 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c240 chk_klMinTree875_t0_c241 chk_klMinTree875_t0_c242

private theorem chk_klMinTree875_t0_n244 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 39 klMinTree875_t0_n244 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n232 chk_klMinTree875_t0_n239 chk_klMinTree875_t0_n243

private theorem chk_klMinTree875_t0_c245 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 66 klMinTree875_t0_c245 = true := rfl

private theorem chk_klMinTree875_t0_c246 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 795 klMinTree875_t0_c246 = true := rfl

private theorem chk_klMinTree875_t0_c247 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1524 klMinTree875_t0_c247 = true := rfl

private theorem chk_klMinTree875_t0_n248 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 66 klMinTree875_t0_n248 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c245 chk_klMinTree875_t0_c246 chk_klMinTree875_t0_c247

private theorem chk_klMinTree875_t0_c249 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 309 klMinTree875_t0_c249 = true := rfl

private theorem chk_klMinTree875_t0_c250 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1038 klMinTree875_t0_c250 = true := rfl

private theorem chk_klMinTree875_t0_c251 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1767 klMinTree875_t0_c251 = true := rfl

private theorem chk_klMinTree875_t0_n252 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 309 klMinTree875_t0_n252 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c249 chk_klMinTree875_t0_c250 chk_klMinTree875_t0_c251

private theorem chk_klMinTree875_t0_c253 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 552 klMinTree875_t0_c253 = true := rfl

private theorem chk_klMinTree875_t0_n254 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 66 klMinTree875_t0_n254 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n248 chk_klMinTree875_t0_n252 chk_klMinTree875_t0_c253

private theorem chk_klMinTree875_t0_c255 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 147 klMinTree875_t0_c255 = true := rfl

private theorem chk_klMinTree875_t0_c256 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 876 klMinTree875_t0_c256 = true := rfl

private theorem chk_klMinTree875_t0_c257 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1605 klMinTree875_t0_c257 = true := rfl

private theorem chk_klMinTree875_t0_n258 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 147 klMinTree875_t0_n258 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c255 chk_klMinTree875_t0_c256 chk_klMinTree875_t0_c257

private theorem chk_klMinTree875_t0_c259 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 390 klMinTree875_t0_c259 = true := rfl

private theorem chk_klMinTree875_t0_c260 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 633 klMinTree875_t0_c260 = true := rfl

private theorem chk_klMinTree875_t0_n261 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 147 klMinTree875_t0_n261 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n258 chk_klMinTree875_t0_c259 chk_klMinTree875_t0_c260

private theorem chk_klMinTree875_t0_c262 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 228 klMinTree875_t0_c262 = true := rfl

private theorem chk_klMinTree875_t0_c263 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 471 klMinTree875_t0_c263 = true := rfl

private theorem chk_klMinTree875_t0_c264 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 714 klMinTree875_t0_c264 = true := rfl

private theorem chk_klMinTree875_t0_n265 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 228 klMinTree875_t0_n265 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c262 chk_klMinTree875_t0_c263 chk_klMinTree875_t0_c264

private theorem chk_klMinTree875_t0_n266 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 66 klMinTree875_t0_n266 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n254 chk_klMinTree875_t0_n261 chk_klMinTree875_t0_n265

private theorem chk_klMinTree875_t0_p011 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 12 klMinTree875_t0_p011 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n225 chk_klMinTree875_t0_n244 chk_klMinTree875_t0_n266

private theorem chk_klMinTree875_t0_c267 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 21 klMinTree875_t0_c267 = true := rfl

private theorem chk_klMinTree875_t0_c268 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 264 klMinTree875_t0_c268 = true := rfl

private theorem chk_klMinTree875_t0_c269 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 507 klMinTree875_t0_c269 = true := rfl

private theorem chk_klMinTree875_t0_n270 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 21 klMinTree875_t0_n270 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c267 chk_klMinTree875_t0_c268 chk_klMinTree875_t0_c269

private theorem chk_klMinTree875_t0_c271 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 102 klMinTree875_t0_c271 = true := rfl

private theorem chk_klMinTree875_t0_c272 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 345 klMinTree875_t0_c272 = true := rfl

private theorem chk_klMinTree875_t0_c273 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 588 klMinTree875_t0_c273 = true := rfl

private theorem chk_klMinTree875_t0_n274 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 102 klMinTree875_t0_n274 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c271 chk_klMinTree875_t0_c272 chk_klMinTree875_t0_c273

private theorem chk_klMinTree875_t0_c275 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 183 klMinTree875_t0_c275 = true := rfl

private theorem chk_klMinTree875_t0_c276 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 426 klMinTree875_t0_c276 = true := rfl

private theorem chk_klMinTree875_t0_c277 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 669 klMinTree875_t0_c277 = true := rfl

private theorem chk_klMinTree875_t0_n278 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 183 klMinTree875_t0_n278 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c275 chk_klMinTree875_t0_c276 chk_klMinTree875_t0_c277

private theorem chk_klMinTree875_t0_n279 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 21 klMinTree875_t0_n279 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n270 chk_klMinTree875_t0_n274 chk_klMinTree875_t0_n278

private theorem chk_klMinTree875_t0_c280 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 48 klMinTree875_t0_c280 = true := rfl

private theorem chk_klMinTree875_t0_c281 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 291 klMinTree875_t0_c281 = true := rfl

private theorem chk_klMinTree875_t0_c282 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1020 klMinTree875_t0_c282 = true := rfl

private theorem chk_klMinTree875_t0_c283 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1749 klMinTree875_t0_c283 = true := rfl

private theorem chk_klMinTree875_t0_n284 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 291 klMinTree875_t0_n284 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c281 chk_klMinTree875_t0_c282 chk_klMinTree875_t0_c283

private theorem chk_klMinTree875_t0_c285 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 534 klMinTree875_t0_c285 = true := rfl

private theorem chk_klMinTree875_t0_n286 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 48 klMinTree875_t0_n286 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c280 chk_klMinTree875_t0_n284 chk_klMinTree875_t0_c285

private theorem chk_klMinTree875_t0_c287 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 129 klMinTree875_t0_c287 = true := rfl

private theorem chk_klMinTree875_t0_c288 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 372 klMinTree875_t0_c288 = true := rfl

private theorem chk_klMinTree875_t0_c289 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 615 klMinTree875_t0_c289 = true := rfl

private theorem chk_klMinTree875_t0_n290 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 129 klMinTree875_t0_n290 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c287 chk_klMinTree875_t0_c288 chk_klMinTree875_t0_c289

private theorem chk_klMinTree875_t0_c291 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 210 klMinTree875_t0_c291 = true := rfl

private theorem chk_klMinTree875_t0_c292 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 453 klMinTree875_t0_c292 = true := rfl

private theorem chk_klMinTree875_t0_c293 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 696 klMinTree875_t0_c293 = true := rfl

private theorem chk_klMinTree875_t0_n294 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 210 klMinTree875_t0_n294 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c291 chk_klMinTree875_t0_c292 chk_klMinTree875_t0_c293

private theorem chk_klMinTree875_t0_n295 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 48 klMinTree875_t0_n295 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n286 chk_klMinTree875_t0_n290 chk_klMinTree875_t0_n294

private theorem chk_klMinTree875_t0_c296 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 75 klMinTree875_t0_c296 = true := rfl

private theorem chk_klMinTree875_t0_c297 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 318 klMinTree875_t0_c297 = true := rfl

private theorem chk_klMinTree875_t0_c298 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 561 klMinTree875_t0_c298 = true := rfl

private theorem chk_klMinTree875_t0_c299 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1290 klMinTree875_t0_c299 = true := rfl

private theorem chk_klMinTree875_t0_c300 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 2019 klMinTree875_t0_c300 = true := rfl

private theorem chk_klMinTree875_t0_n301 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 561 klMinTree875_t0_n301 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c298 chk_klMinTree875_t0_c299 chk_klMinTree875_t0_c300

private theorem chk_klMinTree875_t0_n302 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 75 klMinTree875_t0_n302 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c296 chk_klMinTree875_t0_c297 chk_klMinTree875_t0_n301

private theorem chk_klMinTree875_t0_c303 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 156 klMinTree875_t0_c303 = true := rfl

private theorem chk_klMinTree875_t0_c304 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 399 klMinTree875_t0_c304 = true := rfl

private theorem chk_klMinTree875_t0_c305 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 642 klMinTree875_t0_c305 = true := rfl

private theorem chk_klMinTree875_t0_n306 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 156 klMinTree875_t0_n306 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c303 chk_klMinTree875_t0_c304 chk_klMinTree875_t0_c305

private theorem chk_klMinTree875_t0_c307 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 237 klMinTree875_t0_c307 = true := rfl

private theorem chk_klMinTree875_t0_c308 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 480 klMinTree875_t0_c308 = true := rfl

private theorem chk_klMinTree875_t0_c309 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 723 klMinTree875_t0_c309 = true := rfl

private theorem chk_klMinTree875_t0_n310 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 237 klMinTree875_t0_n310 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c307 chk_klMinTree875_t0_c308 chk_klMinTree875_t0_c309

private theorem chk_klMinTree875_t0_n311 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 75 klMinTree875_t0_n311 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n302 chk_klMinTree875_t0_n306 chk_klMinTree875_t0_n310

private theorem chk_klMinTree875_t0_p012 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 21 klMinTree875_t0_p012 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n279 chk_klMinTree875_t0_n295 chk_klMinTree875_t0_n311

private theorem chk_klMinTree875_t0_c312 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 6 klMinTree875_t0_c312 = true := rfl

private theorem chk_klMinTree875_t0_c313 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 735 klMinTree875_t0_c313 = true := rfl

private theorem chk_klMinTree875_t0_c314 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1464 klMinTree875_t0_c314 = true := rfl

private theorem chk_klMinTree875_t0_n315 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 6 klMinTree875_t0_n315 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c312 chk_klMinTree875_t0_c313 chk_klMinTree875_t0_c314

private theorem chk_klMinTree875_t0_c316 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 249 klMinTree875_t0_c316 = true := rfl

private theorem chk_klMinTree875_t0_c317 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 492 klMinTree875_t0_c317 = true := rfl

private theorem chk_klMinTree875_t0_n318 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 6 klMinTree875_t0_n318 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n315 chk_klMinTree875_t0_c316 chk_klMinTree875_t0_c317

private theorem chk_klMinTree875_t0_c319 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 87 klMinTree875_t0_c319 = true := rfl

private theorem chk_klMinTree875_t0_c320 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 816 klMinTree875_t0_c320 = true := rfl

private theorem chk_klMinTree875_t0_c321 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1545 klMinTree875_t0_c321 = true := rfl

private theorem chk_klMinTree875_t0_n322 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 87 klMinTree875_t0_n322 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c319 chk_klMinTree875_t0_c320 chk_klMinTree875_t0_c321

private theorem chk_klMinTree875_t0_c323 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 330 klMinTree875_t0_c323 = true := rfl

private theorem chk_klMinTree875_t0_c324 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 573 klMinTree875_t0_c324 = true := rfl

private theorem chk_klMinTree875_t0_n325 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 87 klMinTree875_t0_n325 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n322 chk_klMinTree875_t0_c323 chk_klMinTree875_t0_c324

private theorem chk_klMinTree875_t0_c326 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 168 klMinTree875_t0_c326 = true := rfl

private theorem chk_klMinTree875_t0_c327 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 897 klMinTree875_t0_c327 = true := rfl

private theorem chk_klMinTree875_t0_c328 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1626 klMinTree875_t0_c328 = true := rfl

private theorem chk_klMinTree875_t0_n329 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 168 klMinTree875_t0_n329 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c326 chk_klMinTree875_t0_c327 chk_klMinTree875_t0_c328

private theorem chk_klMinTree875_t0_c330 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 411 klMinTree875_t0_c330 = true := rfl

private theorem chk_klMinTree875_t0_c331 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 654 klMinTree875_t0_c331 = true := rfl

private theorem chk_klMinTree875_t0_n332 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 168 klMinTree875_t0_n332 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n329 chk_klMinTree875_t0_c330 chk_klMinTree875_t0_c331

private theorem chk_klMinTree875_t0_n333 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 6 klMinTree875_t0_n333 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n318 chk_klMinTree875_t0_n325 chk_klMinTree875_t0_n332

private theorem chk_klMinTree875_t0_c334 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 33 klMinTree875_t0_c334 = true := rfl

private theorem chk_klMinTree875_t0_c335 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 276 klMinTree875_t0_c335 = true := rfl

private theorem chk_klMinTree875_t0_c336 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 519 klMinTree875_t0_c336 = true := rfl

private theorem chk_klMinTree875_t0_c337 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1248 klMinTree875_t0_c337 = true := rfl

private theorem chk_klMinTree875_t0_c338 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1977 klMinTree875_t0_c338 = true := rfl

private theorem chk_klMinTree875_t0_n339 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 519 klMinTree875_t0_n339 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c336 chk_klMinTree875_t0_c337 chk_klMinTree875_t0_c338

private theorem chk_klMinTree875_t0_n340 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 33 klMinTree875_t0_n340 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c334 chk_klMinTree875_t0_c335 chk_klMinTree875_t0_n339

private theorem chk_klMinTree875_t0_c341 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 114 klMinTree875_t0_c341 = true := rfl

private theorem chk_klMinTree875_t0_c342 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 843 klMinTree875_t0_c342 = true := rfl

private theorem chk_klMinTree875_t0_c343 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1572 klMinTree875_t0_c343 = true := rfl

private theorem chk_klMinTree875_t0_n344 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 114 klMinTree875_t0_n344 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c341 chk_klMinTree875_t0_c342 chk_klMinTree875_t0_c343

private theorem chk_klMinTree875_t0_c345 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 357 klMinTree875_t0_c345 = true := rfl

private theorem chk_klMinTree875_t0_c346 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 600 klMinTree875_t0_c346 = true := rfl

private theorem chk_klMinTree875_t0_c347 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1329 klMinTree875_t0_c347 = true := rfl

private theorem chk_klMinTree875_t0_c348 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 2058 klMinTree875_t0_c348 = true := rfl

private theorem chk_klMinTree875_t0_n349 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 600 klMinTree875_t0_n349 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c346 chk_klMinTree875_t0_c347 chk_klMinTree875_t0_c348

private theorem chk_klMinTree875_t0_n350 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 114 klMinTree875_t0_n350 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n344 chk_klMinTree875_t0_c345 chk_klMinTree875_t0_n349

private theorem chk_klMinTree875_t0_c351 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 195 klMinTree875_t0_c351 = true := rfl

private theorem chk_klMinTree875_t0_c352 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 924 klMinTree875_t0_c352 = true := rfl

private theorem chk_klMinTree875_t0_c353 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1653 klMinTree875_t0_c353 = true := rfl

private theorem chk_klMinTree875_t0_n354 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 195 klMinTree875_t0_n354 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c351 chk_klMinTree875_t0_c352 chk_klMinTree875_t0_c353

private theorem chk_klMinTree875_t0_c355 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 438 klMinTree875_t0_c355 = true := rfl

private theorem chk_klMinTree875_t0_c356 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1167 klMinTree875_t0_c356 = true := rfl

private theorem chk_klMinTree875_t0_c357 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1896 klMinTree875_t0_c357 = true := rfl

private theorem chk_klMinTree875_t0_n358 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 438 klMinTree875_t0_n358 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c355 chk_klMinTree875_t0_c356 chk_klMinTree875_t0_c357

private theorem chk_klMinTree875_t0_c359 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 681 klMinTree875_t0_c359 = true := rfl

private theorem chk_klMinTree875_t0_n360 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 195 klMinTree875_t0_n360 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n354 chk_klMinTree875_t0_n358 chk_klMinTree875_t0_c359

private theorem chk_klMinTree875_t0_n361 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 33 klMinTree875_t0_n361 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n340 chk_klMinTree875_t0_n350 chk_klMinTree875_t0_n360

private theorem chk_klMinTree875_t0_c362 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 60 klMinTree875_t0_c362 = true := rfl

private theorem chk_klMinTree875_t0_c363 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 789 klMinTree875_t0_c363 = true := rfl

private theorem chk_klMinTree875_t0_c364 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1518 klMinTree875_t0_c364 = true := rfl

private theorem chk_klMinTree875_t0_n365 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 60 klMinTree875_t0_n365 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c362 chk_klMinTree875_t0_c363 chk_klMinTree875_t0_c364

private theorem chk_klMinTree875_t0_c366 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 303 klMinTree875_t0_c366 = true := rfl

private theorem chk_klMinTree875_t0_c367 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1032 klMinTree875_t0_c367 = true := rfl

private theorem chk_klMinTree875_t0_c368 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1761 klMinTree875_t0_c368 = true := rfl

private theorem chk_klMinTree875_t0_n369 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 303 klMinTree875_t0_n369 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c366 chk_klMinTree875_t0_c367 chk_klMinTree875_t0_c368

private theorem chk_klMinTree875_t0_c370 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 546 klMinTree875_t0_c370 = true := rfl

private theorem chk_klMinTree875_t0_n371 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 60 klMinTree875_t0_n371 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n365 chk_klMinTree875_t0_n369 chk_klMinTree875_t0_c370

private theorem chk_klMinTree875_t0_c372 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 141 klMinTree875_t0_c372 = true := rfl

private theorem chk_klMinTree875_t0_c373 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 870 klMinTree875_t0_c373 = true := rfl

private theorem chk_klMinTree875_t0_c374 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1599 klMinTree875_t0_c374 = true := rfl

private theorem chk_klMinTree875_t0_n375 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 141 klMinTree875_t0_n375 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c372 chk_klMinTree875_t0_c373 chk_klMinTree875_t0_c374

private theorem chk_klMinTree875_t0_c376 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 384 klMinTree875_t0_c376 = true := rfl

private theorem chk_klMinTree875_t0_c377 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 627 klMinTree875_t0_c377 = true := rfl

private theorem chk_klMinTree875_t0_n378 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 141 klMinTree875_t0_n378 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n375 chk_klMinTree875_t0_c376 chk_klMinTree875_t0_c377

private theorem chk_klMinTree875_t0_c379 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 222 klMinTree875_t0_c379 = true := rfl

private theorem chk_klMinTree875_t0_c380 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 951 klMinTree875_t0_c380 = true := rfl

private theorem chk_klMinTree875_t0_c381 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1680 klMinTree875_t0_c381 = true := rfl

private theorem chk_klMinTree875_t0_n382 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 222 klMinTree875_t0_n382 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c379 chk_klMinTree875_t0_c380 chk_klMinTree875_t0_c381

private theorem chk_klMinTree875_t0_c383 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 465 klMinTree875_t0_c383 = true := rfl

private theorem chk_klMinTree875_t0_c384 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1194 klMinTree875_t0_c384 = true := rfl

private theorem chk_klMinTree875_t0_c385 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1923 klMinTree875_t0_c385 = true := rfl

private theorem chk_klMinTree875_t0_n386 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 465 klMinTree875_t0_n386 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c383 chk_klMinTree875_t0_c384 chk_klMinTree875_t0_c385

private theorem chk_klMinTree875_t0_c387 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 708 klMinTree875_t0_c387 = true := rfl

private theorem chk_klMinTree875_t0_n388 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 222 klMinTree875_t0_n388 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n382 chk_klMinTree875_t0_n386 chk_klMinTree875_t0_c387

private theorem chk_klMinTree875_t0_n389 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 60 klMinTree875_t0_n389 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n371 chk_klMinTree875_t0_n378 chk_klMinTree875_t0_n388

private theorem chk_klMinTree875_t0_p020 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 6 klMinTree875_t0_p020 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n333 chk_klMinTree875_t0_n361 chk_klMinTree875_t0_n389

private theorem chk_klMinTree875_t0_c390 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 15 klMinTree875_t0_c390 = true := rfl

private theorem chk_klMinTree875_t0_c391 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 744 klMinTree875_t0_c391 = true := rfl

private theorem chk_klMinTree875_t0_c392 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1473 klMinTree875_t0_c392 = true := rfl

private theorem chk_klMinTree875_t0_n393 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 15 klMinTree875_t0_n393 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c390 chk_klMinTree875_t0_c391 chk_klMinTree875_t0_c392

private theorem chk_klMinTree875_t0_c394 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 258 klMinTree875_t0_c394 = true := rfl

private theorem chk_klMinTree875_t0_c395 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 987 klMinTree875_t0_c395 = true := rfl

private theorem chk_klMinTree875_t0_c396 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1716 klMinTree875_t0_c396 = true := rfl

private theorem chk_klMinTree875_t0_n397 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 258 klMinTree875_t0_n397 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c394 chk_klMinTree875_t0_c395 chk_klMinTree875_t0_c396

private theorem chk_klMinTree875_t0_c398 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 501 klMinTree875_t0_c398 = true := rfl

private theorem chk_klMinTree875_t0_c399 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1230 klMinTree875_t0_c399 = true := rfl

private theorem chk_klMinTree875_t0_c400 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1959 klMinTree875_t0_c400 = true := rfl

private theorem chk_klMinTree875_t0_n401 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 501 klMinTree875_t0_n401 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c398 chk_klMinTree875_t0_c399 chk_klMinTree875_t0_c400

private theorem chk_klMinTree875_t0_n402 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 15 klMinTree875_t0_n402 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n393 chk_klMinTree875_t0_n397 chk_klMinTree875_t0_n401

private theorem chk_klMinTree875_t0_c403 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 96 klMinTree875_t0_c403 = true := rfl

private theorem chk_klMinTree875_t0_c404 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 825 klMinTree875_t0_c404 = true := rfl

private theorem chk_klMinTree875_t0_c405 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1554 klMinTree875_t0_c405 = true := rfl

private theorem chk_klMinTree875_t0_n406 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 96 klMinTree875_t0_n406 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c403 chk_klMinTree875_t0_c404 chk_klMinTree875_t0_c405

private theorem chk_klMinTree875_t0_c407 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 339 klMinTree875_t0_c407 = true := rfl

private theorem chk_klMinTree875_t0_c408 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1068 klMinTree875_t0_c408 = true := rfl

private theorem chk_klMinTree875_t0_c409 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1797 klMinTree875_t0_c409 = true := rfl

private theorem chk_klMinTree875_t0_n410 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 339 klMinTree875_t0_n410 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c407 chk_klMinTree875_t0_c408 chk_klMinTree875_t0_c409

private theorem chk_klMinTree875_t0_c411 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 582 klMinTree875_t0_c411 = true := rfl

private theorem chk_klMinTree875_t0_c412 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1311 klMinTree875_t0_c412 = true := rfl

private theorem chk_klMinTree875_t0_c413 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 2040 klMinTree875_t0_c413 = true := rfl

private theorem chk_klMinTree875_t0_n414 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 582 klMinTree875_t0_n414 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c411 chk_klMinTree875_t0_c412 chk_klMinTree875_t0_c413

private theorem chk_klMinTree875_t0_n415 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 96 klMinTree875_t0_n415 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n406 chk_klMinTree875_t0_n410 chk_klMinTree875_t0_n414

private theorem chk_klMinTree875_t0_c416 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 177 klMinTree875_t0_c416 = true := rfl

private theorem chk_klMinTree875_t0_c417 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 906 klMinTree875_t0_c417 = true := rfl

private theorem chk_klMinTree875_t0_c418 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1635 klMinTree875_t0_c418 = true := rfl

private theorem chk_klMinTree875_t0_n419 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 177 klMinTree875_t0_n419 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c416 chk_klMinTree875_t0_c417 chk_klMinTree875_t0_c418

private theorem chk_klMinTree875_t0_c420 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 420 klMinTree875_t0_c420 = true := rfl

private theorem chk_klMinTree875_t0_c421 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 663 klMinTree875_t0_c421 = true := rfl

private theorem chk_klMinTree875_t0_n422 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 177 klMinTree875_t0_n422 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n419 chk_klMinTree875_t0_c420 chk_klMinTree875_t0_c421

private theorem chk_klMinTree875_t0_n423 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 15 klMinTree875_t0_n423 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n402 chk_klMinTree875_t0_n415 chk_klMinTree875_t0_n422

private theorem chk_klMinTree875_t0_c424 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 42 klMinTree875_t0_c424 = true := rfl

private theorem chk_klMinTree875_t0_c425 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 771 klMinTree875_t0_c425 = true := rfl

private theorem chk_klMinTree875_t0_c426 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1500 klMinTree875_t0_c426 = true := rfl

private theorem chk_klMinTree875_t0_n427 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 42 klMinTree875_t0_n427 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c424 chk_klMinTree875_t0_c425 chk_klMinTree875_t0_c426

private theorem chk_klMinTree875_t0_c428 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 285 klMinTree875_t0_c428 = true := rfl

private theorem chk_klMinTree875_t0_c429 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 528 klMinTree875_t0_c429 = true := rfl

private theorem chk_klMinTree875_t0_n430 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 42 klMinTree875_t0_n430 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n427 chk_klMinTree875_t0_c428 chk_klMinTree875_t0_c429

private theorem chk_klMinTree875_t0_c431 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 123 klMinTree875_t0_c431 = true := rfl

private theorem chk_klMinTree875_t0_c432 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 852 klMinTree875_t0_c432 = true := rfl

private theorem chk_klMinTree875_t0_c433 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1581 klMinTree875_t0_c433 = true := rfl

private theorem chk_klMinTree875_t0_n434 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 123 klMinTree875_t0_n434 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c431 chk_klMinTree875_t0_c432 chk_klMinTree875_t0_c433

private theorem chk_klMinTree875_t0_c435 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 366 klMinTree875_t0_c435 = true := rfl

private theorem chk_klMinTree875_t0_c436 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 609 klMinTree875_t0_c436 = true := rfl

private theorem chk_klMinTree875_t0_n437 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 123 klMinTree875_t0_n437 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n434 chk_klMinTree875_t0_c435 chk_klMinTree875_t0_c436

private theorem chk_klMinTree875_t0_c438 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 204 klMinTree875_t0_c438 = true := rfl

private theorem chk_klMinTree875_t0_c439 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 933 klMinTree875_t0_c439 = true := rfl

private theorem chk_klMinTree875_t0_c440 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1662 klMinTree875_t0_c440 = true := rfl

private theorem chk_klMinTree875_t0_n441 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 204 klMinTree875_t0_n441 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c438 chk_klMinTree875_t0_c439 chk_klMinTree875_t0_c440

private theorem chk_klMinTree875_t0_c442 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 447 klMinTree875_t0_c442 = true := rfl

private theorem chk_klMinTree875_t0_c443 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 690 klMinTree875_t0_c443 = true := rfl

private theorem chk_klMinTree875_t0_n444 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 204 klMinTree875_t0_n444 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n441 chk_klMinTree875_t0_c442 chk_klMinTree875_t0_c443

private theorem chk_klMinTree875_t0_n445 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 42 klMinTree875_t0_n445 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n430 chk_klMinTree875_t0_n437 chk_klMinTree875_t0_n444

private theorem chk_klMinTree875_t0_c446 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 69 klMinTree875_t0_c446 = true := rfl

private theorem chk_klMinTree875_t0_c447 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 798 klMinTree875_t0_c447 = true := rfl

private theorem chk_klMinTree875_t0_c448 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1527 klMinTree875_t0_c448 = true := rfl

private theorem chk_klMinTree875_t0_n449 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 69 klMinTree875_t0_n449 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c446 chk_klMinTree875_t0_c447 chk_klMinTree875_t0_c448

private theorem chk_klMinTree875_t0_c450 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 312 klMinTree875_t0_c450 = true := rfl

private theorem chk_klMinTree875_t0_c451 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1041 klMinTree875_t0_c451 = true := rfl

private theorem chk_klMinTree875_t0_c452 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1770 klMinTree875_t0_c452 = true := rfl

private theorem chk_klMinTree875_t0_n453 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 312 klMinTree875_t0_n453 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c450 chk_klMinTree875_t0_c451 chk_klMinTree875_t0_c452

private theorem chk_klMinTree875_t0_c454 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 555 klMinTree875_t0_c454 = true := rfl

private theorem chk_klMinTree875_t0_n455 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 69 klMinTree875_t0_n455 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n449 chk_klMinTree875_t0_n453 chk_klMinTree875_t0_c454

private theorem chk_klMinTree875_t0_c456 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 150 klMinTree875_t0_c456 = true := rfl

private theorem chk_klMinTree875_t0_c457 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 879 klMinTree875_t0_c457 = true := rfl

private theorem chk_klMinTree875_t0_c458 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1608 klMinTree875_t0_c458 = true := rfl

private theorem chk_klMinTree875_t0_n459 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 150 klMinTree875_t0_n459 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c456 chk_klMinTree875_t0_c457 chk_klMinTree875_t0_c458

private theorem chk_klMinTree875_t0_c460 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 393 klMinTree875_t0_c460 = true := rfl

private theorem chk_klMinTree875_t0_c461 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1122 klMinTree875_t0_c461 = true := rfl

private theorem chk_klMinTree875_t0_c462 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1851 klMinTree875_t0_c462 = true := rfl

private theorem chk_klMinTree875_t0_n463 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 393 klMinTree875_t0_n463 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c460 chk_klMinTree875_t0_c461 chk_klMinTree875_t0_c462

private theorem chk_klMinTree875_t0_c464 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 636 klMinTree875_t0_c464 = true := rfl

private theorem chk_klMinTree875_t0_n465 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 150 klMinTree875_t0_n465 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n459 chk_klMinTree875_t0_n463 chk_klMinTree875_t0_c464

private theorem chk_klMinTree875_t0_c466 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 231 klMinTree875_t0_c466 = true := rfl

private theorem chk_klMinTree875_t0_c467 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 960 klMinTree875_t0_c467 = true := rfl

private theorem chk_klMinTree875_t0_c468 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1689 klMinTree875_t0_c468 = true := rfl

private theorem chk_klMinTree875_t0_n469 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 231 klMinTree875_t0_n469 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c466 chk_klMinTree875_t0_c467 chk_klMinTree875_t0_c468

private theorem chk_klMinTree875_t0_c470 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 474 klMinTree875_t0_c470 = true := rfl

private theorem chk_klMinTree875_t0_c471 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 717 klMinTree875_t0_c471 = true := rfl

private theorem chk_klMinTree875_t0_n472 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 231 klMinTree875_t0_n472 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n469 chk_klMinTree875_t0_c470 chk_klMinTree875_t0_c471

private theorem chk_klMinTree875_t0_n473 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 69 klMinTree875_t0_n473 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n455 chk_klMinTree875_t0_n465 chk_klMinTree875_t0_n472

private theorem chk_klMinTree875_t0_p021 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 15 klMinTree875_t0_p021 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n423 chk_klMinTree875_t0_n445 chk_klMinTree875_t0_n473

/-- Verified `klMinCheckSub0` certificate shard `ZeroB` (`72,732` leaves). -/
theorem klMinTree875_checkZeroB :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 12 klMinTree875_t0_p011 = true ∧
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 21 klMinTree875_t0_p012 = true ∧
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 6 klMinTree875_t0_p020 = true ∧
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 15 klMinTree875_t0_p021 = true :=
  ⟨chk_klMinTree875_t0_p011, chk_klMinTree875_t0_p012, chk_klMinTree875_t0_p020, chk_klMinTree875_t0_p021⟩

end
