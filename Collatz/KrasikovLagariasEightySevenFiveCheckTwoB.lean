module

public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightySevenFiveTreeZero
public import Collatz.KrasikovLagariasEightySevenFiveTreeTwo

/-!
# Krasikov–Lagarias `γ = 7/8` (`0.875`) Check Shard `TwoB`

Kernel-verified `klMinCheckSub2` leaf-inequality shard covering `4` depth-3 subtrees
(`p011`, `p012`, `p020`, `p021`; `60,470` leaves) of `klMinTree875_t2`.
-/

@[expose] public section

private theorem chk_klMinTree875_t2_c177 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 12 klMinTree875_t2_c177 = true := rfl

private theorem chk_klMinTree875_t2_c178 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 255 klMinTree875_t2_c178 = true := rfl

private theorem chk_klMinTree875_t2_c179 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 498 klMinTree875_t2_c179 = true := rfl

private theorem chk_klMinTree875_t2_n180 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 12 klMinTree875_t2_n180 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c177 chk_klMinTree875_t2_c178 chk_klMinTree875_t2_c179

private theorem chk_klMinTree875_t2_c181 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 93 klMinTree875_t2_c181 = true := rfl

private theorem chk_klMinTree875_t2_c182 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 336 klMinTree875_t2_c182 = true := rfl

private theorem chk_klMinTree875_t2_c183 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 579 klMinTree875_t2_c183 = true := rfl

private theorem chk_klMinTree875_t2_n184 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 93 klMinTree875_t2_n184 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c181 chk_klMinTree875_t2_c182 chk_klMinTree875_t2_c183

private theorem chk_klMinTree875_t2_c185 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 174 klMinTree875_t2_c185 = true := rfl

private theorem chk_klMinTree875_t2_c186 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 417 klMinTree875_t2_c186 = true := rfl

private theorem chk_klMinTree875_t2_c187 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 660 klMinTree875_t2_c187 = true := rfl

private theorem chk_klMinTree875_t2_n188 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 174 klMinTree875_t2_n188 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c185 chk_klMinTree875_t2_c186 chk_klMinTree875_t2_c187

private theorem chk_klMinTree875_t2_n189 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 12 klMinTree875_t2_n189 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n180 chk_klMinTree875_t2_n184 chk_klMinTree875_t2_n188

private theorem chk_klMinTree875_t2_c190 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 39 klMinTree875_t2_c190 = true := rfl

private theorem chk_klMinTree875_t2_c191 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 282 klMinTree875_t2_c191 = true := rfl

private theorem chk_klMinTree875_t2_c192 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 525 klMinTree875_t2_c192 = true := rfl

private theorem chk_klMinTree875_t2_n193 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 39 klMinTree875_t2_n193 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c190 chk_klMinTree875_t2_c191 chk_klMinTree875_t2_c192

private theorem chk_klMinTree875_t2_c194 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 120 klMinTree875_t2_c194 = true := rfl

private theorem chk_klMinTree875_t2_c195 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 363 klMinTree875_t2_c195 = true := rfl

private theorem chk_klMinTree875_t2_c196 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 606 klMinTree875_t2_c196 = true := rfl

private theorem chk_klMinTree875_t2_n197 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 120 klMinTree875_t2_n197 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c194 chk_klMinTree875_t2_c195 chk_klMinTree875_t2_c196

private theorem chk_klMinTree875_t2_c198 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 201 klMinTree875_t2_c198 = true := rfl

private theorem chk_klMinTree875_t2_c199 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 444 klMinTree875_t2_c199 = true := rfl

private theorem chk_klMinTree875_t2_c200 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 687 klMinTree875_t2_c200 = true := rfl

private theorem chk_klMinTree875_t2_n201 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 201 klMinTree875_t2_n201 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c198 chk_klMinTree875_t2_c199 chk_klMinTree875_t2_c200

private theorem chk_klMinTree875_t2_n202 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 39 klMinTree875_t2_n202 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n193 chk_klMinTree875_t2_n197 chk_klMinTree875_t2_n201

private theorem chk_klMinTree875_t2_c203 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 66 klMinTree875_t2_c203 = true := rfl

private theorem chk_klMinTree875_t2_c204 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 309 klMinTree875_t2_c204 = true := rfl

private theorem chk_klMinTree875_t2_c205 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1038 klMinTree875_t2_c205 = true := rfl

private theorem chk_klMinTree875_t2_c206 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1767 klMinTree875_t2_c206 = true := rfl

private theorem chk_klMinTree875_t2_n207 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 309 klMinTree875_t2_n207 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c204 chk_klMinTree875_t2_c205 chk_klMinTree875_t2_c206

private theorem chk_klMinTree875_t2_c208 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 552 klMinTree875_t2_c208 = true := rfl

private theorem chk_klMinTree875_t2_n209 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 66 klMinTree875_t2_n209 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c203 chk_klMinTree875_t2_n207 chk_klMinTree875_t2_c208

private theorem chk_klMinTree875_t2_c210 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 147 klMinTree875_t2_c210 = true := rfl

private theorem chk_klMinTree875_t2_c211 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 390 klMinTree875_t2_c211 = true := rfl

private theorem chk_klMinTree875_t2_c212 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 633 klMinTree875_t2_c212 = true := rfl

private theorem chk_klMinTree875_t2_n213 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 147 klMinTree875_t2_n213 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c210 chk_klMinTree875_t2_c211 chk_klMinTree875_t2_c212

private theorem chk_klMinTree875_t2_c214 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 228 klMinTree875_t2_c214 = true := rfl

private theorem chk_klMinTree875_t2_c215 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 471 klMinTree875_t2_c215 = true := rfl

private theorem chk_klMinTree875_t2_c216 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 714 klMinTree875_t2_c216 = true := rfl

private theorem chk_klMinTree875_t2_n217 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 228 klMinTree875_t2_n217 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c214 chk_klMinTree875_t2_c215 chk_klMinTree875_t2_c216

private theorem chk_klMinTree875_t2_n218 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 66 klMinTree875_t2_n218 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n209 chk_klMinTree875_t2_n213 chk_klMinTree875_t2_n217

private theorem chk_klMinTree875_t2_p011 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 12 klMinTree875_t2_p011 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n189 chk_klMinTree875_t2_n202 chk_klMinTree875_t2_n218

private theorem chk_klMinTree875_t2_c219 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 21 klMinTree875_t2_c219 = true := rfl

private theorem chk_klMinTree875_t2_c220 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 264 klMinTree875_t2_c220 = true := rfl

private theorem chk_klMinTree875_t2_c221 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 507 klMinTree875_t2_c221 = true := rfl

private theorem chk_klMinTree875_t2_n222 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 21 klMinTree875_t2_n222 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c219 chk_klMinTree875_t2_c220 chk_klMinTree875_t2_c221

private theorem chk_klMinTree875_t2_c223 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 102 klMinTree875_t2_c223 = true := rfl

private theorem chk_klMinTree875_t2_c224 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 345 klMinTree875_t2_c224 = true := rfl

private theorem chk_klMinTree875_t2_c225 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 588 klMinTree875_t2_c225 = true := rfl

private theorem chk_klMinTree875_t2_n226 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 102 klMinTree875_t2_n226 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c223 chk_klMinTree875_t2_c224 chk_klMinTree875_t2_c225

private theorem chk_klMinTree875_t2_c227 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 183 klMinTree875_t2_c227 = true := rfl

private theorem chk_klMinTree875_t2_c228 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 426 klMinTree875_t2_c228 = true := rfl

private theorem chk_klMinTree875_t2_c229 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 669 klMinTree875_t2_c229 = true := rfl

private theorem chk_klMinTree875_t2_n230 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 183 klMinTree875_t2_n230 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c227 chk_klMinTree875_t2_c228 chk_klMinTree875_t2_c229

private theorem chk_klMinTree875_t2_n231 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 21 klMinTree875_t2_n231 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n222 chk_klMinTree875_t2_n226 chk_klMinTree875_t2_n230

private theorem chk_klMinTree875_t2_c232 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 48 klMinTree875_t2_c232 = true := rfl

private theorem chk_klMinTree875_t2_c233 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 777 klMinTree875_t2_c233 = true := rfl

private theorem chk_klMinTree875_t2_c234 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1506 klMinTree875_t2_c234 = true := rfl

private theorem chk_klMinTree875_t2_n235 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 48 klMinTree875_t2_n235 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c232 chk_klMinTree875_t2_c233 chk_klMinTree875_t2_c234

private theorem chk_klMinTree875_t2_c236 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 291 klMinTree875_t2_c236 = true := rfl

private theorem chk_klMinTree875_t2_c237 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 534 klMinTree875_t2_c237 = true := rfl

private theorem chk_klMinTree875_t2_n238 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 48 klMinTree875_t2_n238 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n235 chk_klMinTree875_t2_c236 chk_klMinTree875_t2_c237

private theorem chk_klMinTree875_t2_c239 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 129 klMinTree875_t2_c239 = true := rfl

private theorem chk_klMinTree875_t2_c240 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 372 klMinTree875_t2_c240 = true := rfl

private theorem chk_klMinTree875_t2_c241 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 615 klMinTree875_t2_c241 = true := rfl

private theorem chk_klMinTree875_t2_n242 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 129 klMinTree875_t2_n242 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c239 chk_klMinTree875_t2_c240 chk_klMinTree875_t2_c241

private theorem chk_klMinTree875_t2_c243 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 210 klMinTree875_t2_c243 = true := rfl

private theorem chk_klMinTree875_t2_c244 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 453 klMinTree875_t2_c244 = true := rfl

private theorem chk_klMinTree875_t2_c245 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 696 klMinTree875_t2_c245 = true := rfl

private theorem chk_klMinTree875_t2_n246 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 210 klMinTree875_t2_n246 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c243 chk_klMinTree875_t2_c244 chk_klMinTree875_t2_c245

private theorem chk_klMinTree875_t2_n247 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 48 klMinTree875_t2_n247 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n238 chk_klMinTree875_t2_n242 chk_klMinTree875_t2_n246

private theorem chk_klMinTree875_t2_c248 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 75 klMinTree875_t2_c248 = true := rfl

private theorem chk_klMinTree875_t2_c249 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 318 klMinTree875_t2_c249 = true := rfl

private theorem chk_klMinTree875_t2_c250 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 561 klMinTree875_t2_c250 = true := rfl

private theorem chk_klMinTree875_t2_n251 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 75 klMinTree875_t2_n251 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c248 chk_klMinTree875_t2_c249 chk_klMinTree875_t2_c250

private theorem chk_klMinTree875_t2_c252 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 156 klMinTree875_t2_c252 = true := rfl

private theorem chk_klMinTree875_t2_c253 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 399 klMinTree875_t2_c253 = true := rfl

private theorem chk_klMinTree875_t2_c254 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 642 klMinTree875_t2_c254 = true := rfl

private theorem chk_klMinTree875_t2_n255 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 156 klMinTree875_t2_n255 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c252 chk_klMinTree875_t2_c253 chk_klMinTree875_t2_c254

private theorem chk_klMinTree875_t2_c256 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 237 klMinTree875_t2_c256 = true := rfl

private theorem chk_klMinTree875_t2_c257 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 480 klMinTree875_t2_c257 = true := rfl

private theorem chk_klMinTree875_t2_c258 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 723 klMinTree875_t2_c258 = true := rfl

private theorem chk_klMinTree875_t2_n259 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 237 klMinTree875_t2_n259 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c256 chk_klMinTree875_t2_c257 chk_klMinTree875_t2_c258

private theorem chk_klMinTree875_t2_n260 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 75 klMinTree875_t2_n260 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n251 chk_klMinTree875_t2_n255 chk_klMinTree875_t2_n259

private theorem chk_klMinTree875_t2_p012 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 21 klMinTree875_t2_p012 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n231 chk_klMinTree875_t2_n247 chk_klMinTree875_t2_n260

private theorem chk_klMinTree875_t2_c261 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 6 klMinTree875_t2_c261 = true := rfl

private theorem chk_klMinTree875_t2_c262 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 735 klMinTree875_t2_c262 = true := rfl

private theorem chk_klMinTree875_t2_c263 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1464 klMinTree875_t2_c263 = true := rfl

private theorem chk_klMinTree875_t2_n264 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 6 klMinTree875_t2_n264 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c261 chk_klMinTree875_t2_c262 chk_klMinTree875_t2_c263

private theorem chk_klMinTree875_t2_c265 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 249 klMinTree875_t2_c265 = true := rfl

private theorem chk_klMinTree875_t2_c266 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 492 klMinTree875_t2_c266 = true := rfl

private theorem chk_klMinTree875_t2_n267 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 6 klMinTree875_t2_n267 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n264 chk_klMinTree875_t2_c265 chk_klMinTree875_t2_c266

private theorem chk_klMinTree875_t2_c268 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 87 klMinTree875_t2_c268 = true := rfl

private theorem chk_klMinTree875_t2_c269 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 330 klMinTree875_t2_c269 = true := rfl

private theorem chk_klMinTree875_t2_c270 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 573 klMinTree875_t2_c270 = true := rfl

private theorem chk_klMinTree875_t2_n271 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 87 klMinTree875_t2_n271 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c268 chk_klMinTree875_t2_c269 chk_klMinTree875_t2_c270

private theorem chk_klMinTree875_t2_c272 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 168 klMinTree875_t2_c272 = true := rfl

private theorem chk_klMinTree875_t2_c273 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 411 klMinTree875_t2_c273 = true := rfl

private theorem chk_klMinTree875_t2_c274 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 654 klMinTree875_t2_c274 = true := rfl

private theorem chk_klMinTree875_t2_n275 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 168 klMinTree875_t2_n275 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c272 chk_klMinTree875_t2_c273 chk_klMinTree875_t2_c274

private theorem chk_klMinTree875_t2_n276 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 6 klMinTree875_t2_n276 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n267 chk_klMinTree875_t2_n271 chk_klMinTree875_t2_n275

private theorem chk_klMinTree875_t2_c277 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 33 klMinTree875_t2_c277 = true := rfl

private theorem chk_klMinTree875_t2_c278 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 276 klMinTree875_t2_c278 = true := rfl

private theorem chk_klMinTree875_t2_c279 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 519 klMinTree875_t2_c279 = true := rfl

private theorem chk_klMinTree875_t2_n280 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 33 klMinTree875_t2_n280 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c277 chk_klMinTree875_t2_c278 chk_klMinTree875_t2_c279

private theorem chk_klMinTree875_t2_c281 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 114 klMinTree875_t2_c281 = true := rfl

private theorem chk_klMinTree875_t2_c282 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 357 klMinTree875_t2_c282 = true := rfl

private theorem chk_klMinTree875_t2_c283 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 600 klMinTree875_t2_c283 = true := rfl

private theorem chk_klMinTree875_t2_n284 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 114 klMinTree875_t2_n284 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c281 chk_klMinTree875_t2_c282 chk_klMinTree875_t2_c283

private theorem chk_klMinTree875_t2_c285 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 195 klMinTree875_t2_c285 = true := rfl

private theorem chk_klMinTree875_t2_c286 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 438 klMinTree875_t2_c286 = true := rfl

private theorem chk_klMinTree875_t2_c287 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 681 klMinTree875_t2_c287 = true := rfl

private theorem chk_klMinTree875_t2_n288 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 195 klMinTree875_t2_n288 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c285 chk_klMinTree875_t2_c286 chk_klMinTree875_t2_c287

private theorem chk_klMinTree875_t2_n289 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 33 klMinTree875_t2_n289 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n280 chk_klMinTree875_t2_n284 chk_klMinTree875_t2_n288

private theorem chk_klMinTree875_t2_c290 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 60 klMinTree875_t2_c290 = true := rfl

private theorem chk_klMinTree875_t2_c291 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 303 klMinTree875_t2_c291 = true := rfl

private theorem chk_klMinTree875_t2_c292 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 546 klMinTree875_t2_c292 = true := rfl

private theorem chk_klMinTree875_t2_n293 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 60 klMinTree875_t2_n293 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c290 chk_klMinTree875_t2_c291 chk_klMinTree875_t2_c292

private theorem chk_klMinTree875_t2_c294 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 141 klMinTree875_t2_c294 = true := rfl

private theorem chk_klMinTree875_t2_c295 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 384 klMinTree875_t2_c295 = true := rfl

private theorem chk_klMinTree875_t2_c296 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 627 klMinTree875_t2_c296 = true := rfl

private theorem chk_klMinTree875_t2_n297 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 141 klMinTree875_t2_n297 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c294 chk_klMinTree875_t2_c295 chk_klMinTree875_t2_c296

private theorem chk_klMinTree875_t2_c298 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 222 klMinTree875_t2_c298 = true := rfl

private theorem chk_klMinTree875_t2_c299 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 465 klMinTree875_t2_c299 = true := rfl

private theorem chk_klMinTree875_t2_c300 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 708 klMinTree875_t2_c300 = true := rfl

private theorem chk_klMinTree875_t2_n301 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 222 klMinTree875_t2_n301 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c298 chk_klMinTree875_t2_c299 chk_klMinTree875_t2_c300

private theorem chk_klMinTree875_t2_n302 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 60 klMinTree875_t2_n302 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n293 chk_klMinTree875_t2_n297 chk_klMinTree875_t2_n301

private theorem chk_klMinTree875_t2_p020 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 6 klMinTree875_t2_p020 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n276 chk_klMinTree875_t2_n289 chk_klMinTree875_t2_n302

private theorem chk_klMinTree875_t2_c303 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 15 klMinTree875_t2_c303 = true := rfl

private theorem chk_klMinTree875_t2_c304 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 258 klMinTree875_t2_c304 = true := rfl

private theorem chk_klMinTree875_t2_c305 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 501 klMinTree875_t2_c305 = true := rfl

private theorem chk_klMinTree875_t2_c306 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1230 klMinTree875_t2_c306 = true := rfl

private theorem chk_klMinTree875_t2_c307 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1959 klMinTree875_t2_c307 = true := rfl

private theorem chk_klMinTree875_t2_n308 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 501 klMinTree875_t2_n308 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c305 chk_klMinTree875_t2_c306 chk_klMinTree875_t2_c307

private theorem chk_klMinTree875_t2_n309 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 15 klMinTree875_t2_n309 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c303 chk_klMinTree875_t2_c304 chk_klMinTree875_t2_n308

private theorem chk_klMinTree875_t2_c310 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 96 klMinTree875_t2_c310 = true := rfl

private theorem chk_klMinTree875_t2_c311 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 825 klMinTree875_t2_c311 = true := rfl

private theorem chk_klMinTree875_t2_c312 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1554 klMinTree875_t2_c312 = true := rfl

private theorem chk_klMinTree875_t2_n313 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 96 klMinTree875_t2_n313 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c310 chk_klMinTree875_t2_c311 chk_klMinTree875_t2_c312

private theorem chk_klMinTree875_t2_c314 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 339 klMinTree875_t2_c314 = true := rfl

private theorem chk_klMinTree875_t2_c315 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1068 klMinTree875_t2_c315 = true := rfl

private theorem chk_klMinTree875_t2_c316 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1797 klMinTree875_t2_c316 = true := rfl

private theorem chk_klMinTree875_t2_n317 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 339 klMinTree875_t2_n317 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c314 chk_klMinTree875_t2_c315 chk_klMinTree875_t2_c316

private theorem chk_klMinTree875_t2_c318 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 582 klMinTree875_t2_c318 = true := rfl

private theorem chk_klMinTree875_t2_c319 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1311 klMinTree875_t2_c319 = true := rfl

private theorem chk_klMinTree875_t2_c320 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2040 klMinTree875_t2_c320 = true := rfl

private theorem chk_klMinTree875_t2_n321 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 582 klMinTree875_t2_n321 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c318 chk_klMinTree875_t2_c319 chk_klMinTree875_t2_c320

private theorem chk_klMinTree875_t2_n322 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 96 klMinTree875_t2_n322 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n313 chk_klMinTree875_t2_n317 chk_klMinTree875_t2_n321

private theorem chk_klMinTree875_t2_c323 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 177 klMinTree875_t2_c323 = true := rfl

private theorem chk_klMinTree875_t2_c324 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 420 klMinTree875_t2_c324 = true := rfl

private theorem chk_klMinTree875_t2_c325 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 663 klMinTree875_t2_c325 = true := rfl

private theorem chk_klMinTree875_t2_n326 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 177 klMinTree875_t2_n326 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c323 chk_klMinTree875_t2_c324 chk_klMinTree875_t2_c325

private theorem chk_klMinTree875_t2_n327 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 15 klMinTree875_t2_n327 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n309 chk_klMinTree875_t2_n322 chk_klMinTree875_t2_n326

private theorem chk_klMinTree875_t2_c328 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 42 klMinTree875_t2_c328 = true := rfl

private theorem chk_klMinTree875_t2_c329 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 771 klMinTree875_t2_c329 = true := rfl

private theorem chk_klMinTree875_t2_c330 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1500 klMinTree875_t2_c330 = true := rfl

private theorem chk_klMinTree875_t2_n331 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 42 klMinTree875_t2_n331 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c328 chk_klMinTree875_t2_c329 chk_klMinTree875_t2_c330

private theorem chk_klMinTree875_t2_c332 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 285 klMinTree875_t2_c332 = true := rfl

private theorem chk_klMinTree875_t2_c333 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1014 klMinTree875_t2_c333 = true := rfl

private theorem chk_klMinTree875_t2_c334 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1743 klMinTree875_t2_c334 = true := rfl

private theorem chk_klMinTree875_t2_n335 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 285 klMinTree875_t2_n335 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c332 chk_klMinTree875_t2_c333 chk_klMinTree875_t2_c334

private theorem chk_klMinTree875_t2_c336 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 528 klMinTree875_t2_c336 = true := rfl

private theorem chk_klMinTree875_t2_c337 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1257 klMinTree875_t2_c337 = true := rfl

private theorem chk_klMinTree875_t2_c338 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1986 klMinTree875_t2_c338 = true := rfl

private theorem chk_klMinTree875_t2_n339 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 528 klMinTree875_t2_n339 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c336 chk_klMinTree875_t2_c337 chk_klMinTree875_t2_c338

private theorem chk_klMinTree875_t2_n340 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 42 klMinTree875_t2_n340 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n331 chk_klMinTree875_t2_n335 chk_klMinTree875_t2_n339

private theorem chk_klMinTree875_t2_c341 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 123 klMinTree875_t2_c341 = true := rfl

private theorem chk_klMinTree875_t2_c342 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 366 klMinTree875_t2_c342 = true := rfl

private theorem chk_klMinTree875_t2_c343 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 609 klMinTree875_t2_c343 = true := rfl

private theorem chk_klMinTree875_t2_n344 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 123 klMinTree875_t2_n344 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c341 chk_klMinTree875_t2_c342 chk_klMinTree875_t2_c343

private theorem chk_klMinTree875_t2_c345 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 204 klMinTree875_t2_c345 = true := rfl

private theorem chk_klMinTree875_t2_c346 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 447 klMinTree875_t2_c346 = true := rfl

private theorem chk_klMinTree875_t2_c347 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 690 klMinTree875_t2_c347 = true := rfl

private theorem chk_klMinTree875_t2_n348 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 204 klMinTree875_t2_n348 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c345 chk_klMinTree875_t2_c346 chk_klMinTree875_t2_c347

private theorem chk_klMinTree875_t2_n349 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 42 klMinTree875_t2_n349 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n340 chk_klMinTree875_t2_n344 chk_klMinTree875_t2_n348

private theorem chk_klMinTree875_t2_c350 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 69 klMinTree875_t2_c350 = true := rfl

private theorem chk_klMinTree875_t2_c351 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 798 klMinTree875_t2_c351 = true := rfl

private theorem chk_klMinTree875_t2_c352 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1527 klMinTree875_t2_c352 = true := rfl

private theorem chk_klMinTree875_t2_n353 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 69 klMinTree875_t2_n353 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c350 chk_klMinTree875_t2_c351 chk_klMinTree875_t2_c352

private theorem chk_klMinTree875_t2_c354 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 312 klMinTree875_t2_c354 = true := rfl

private theorem chk_klMinTree875_t2_c355 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 555 klMinTree875_t2_c355 = true := rfl

private theorem chk_klMinTree875_t2_n356 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 69 klMinTree875_t2_n356 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n353 chk_klMinTree875_t2_c354 chk_klMinTree875_t2_c355

private theorem chk_klMinTree875_t2_c357 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 150 klMinTree875_t2_c357 = true := rfl

private theorem chk_klMinTree875_t2_c358 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 393 klMinTree875_t2_c358 = true := rfl

private theorem chk_klMinTree875_t2_c359 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1122 klMinTree875_t2_c359 = true := rfl

private theorem chk_klMinTree875_t2_c360 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1851 klMinTree875_t2_c360 = true := rfl

private theorem chk_klMinTree875_t2_n361 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 393 klMinTree875_t2_n361 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c358 chk_klMinTree875_t2_c359 chk_klMinTree875_t2_c360

private theorem chk_klMinTree875_t2_c362 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 636 klMinTree875_t2_c362 = true := rfl

private theorem chk_klMinTree875_t2_n363 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 150 klMinTree875_t2_n363 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c357 chk_klMinTree875_t2_n361 chk_klMinTree875_t2_c362

private theorem chk_klMinTree875_t2_c364 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 231 klMinTree875_t2_c364 = true := rfl

private theorem chk_klMinTree875_t2_c365 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 474 klMinTree875_t2_c365 = true := rfl

private theorem chk_klMinTree875_t2_c366 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 717 klMinTree875_t2_c366 = true := rfl

private theorem chk_klMinTree875_t2_n367 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 231 klMinTree875_t2_n367 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c364 chk_klMinTree875_t2_c365 chk_klMinTree875_t2_c366

private theorem chk_klMinTree875_t2_n368 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 69 klMinTree875_t2_n368 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n356 chk_klMinTree875_t2_n363 chk_klMinTree875_t2_n367

private theorem chk_klMinTree875_t2_p021 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 15 klMinTree875_t2_p021 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n327 chk_klMinTree875_t2_n349 chk_klMinTree875_t2_n368

/-- Verified `klMinCheckSub2` certificate shard `TwoB` (`60,470` leaves). -/
theorem klMinTree875_checkTwoB :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 12 klMinTree875_t2_p011 = true ∧
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 21 klMinTree875_t2_p012 = true ∧
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 6 klMinTree875_t2_p020 = true ∧
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 15 klMinTree875_t2_p021 = true :=
  ⟨chk_klMinTree875_t2_p011, chk_klMinTree875_t2_p012, chk_klMinTree875_t2_p020, chk_klMinTree875_t2_p021⟩

end
