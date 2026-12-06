module

public import Collatz.KrasikovLagariasDifferenceInequalitiesAndPiOneLowerBound
public import Collatz.KrasikovLagariasEightyFiveHundredthsBeyondRecordPiOneBound
public import Collatz.KrasikovLagariasK13TreeAndFirstThirdCert

/-!
# Krasikov–Lagarias `K = 13` (`mod 3^13 = 1,594,323`, `531,441` States) Subtree `1` Certificate (`γ = 43/50 = 0.860`)

Phase 22 Wave 4B of the ternary `K = 13` verification split (pure `ℕ`/`ℚ` discrete-Mellin
verification reusing Wave 4A's exposed `klTree13`, `klWt13`, and `klTree13_sub1` together with
Wave 3's `klFastCheck` engine):

1. **§1 Subtree `1` Inequality Verification (`177,147` States, `i ∈ [177,147..354,293]`)**:
   - `klTree13_sub1_check` (`klFastCheck` across `klTree13_c6_243 .. klTree13_c6_485`), leaving only
     Subtree `2` + final theorem assembly (`piOne_lower_bound_eighty_six_hundredths_nat` / `_real`)
     for Wave 4C.
-/

@[expose] public section

/-!
## 1. Verified Inequality Check on Subtree `1` (`i ∈ [177,147..354,293]`, `177,147` States)
-/

section Subtree1Check

private theorem k13sub1_chk6_0 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 177147 klTree13_c6_243 = true := by rfl
private theorem k13sub1_chk6_1 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 177876 klTree13_c6_244 = true := by rfl
private theorem k13sub1_chk6_2 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 178605 klTree13_c6_245 = true := by rfl
private theorem k13sub1_chk6_3 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 179334 klTree13_c6_246 = true := by rfl
private theorem k13sub1_chk6_4 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 180063 klTree13_c6_247 = true := by rfl
private theorem k13sub1_chk6_5 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 180792 klTree13_c6_248 = true := by rfl
private theorem k13sub1_chk6_6 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 181521 klTree13_c6_249 = true := by rfl
private theorem k13sub1_chk6_7 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 182250 klTree13_c6_250 = true := by rfl
private theorem k13sub1_chk6_8 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 182979 klTree13_c6_251 = true := by rfl
private theorem k13sub1_chk6_9 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 183708 klTree13_c6_252 = true := by rfl
private theorem k13sub1_chk6_10 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 184437 klTree13_c6_253 = true := by rfl
private theorem k13sub1_chk6_11 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 185166 klTree13_c6_254 = true := by rfl
private theorem k13sub1_chk6_12 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 185895 klTree13_c6_255 = true := by rfl
private theorem k13sub1_chk6_13 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 186624 klTree13_c6_256 = true := by rfl
private theorem k13sub1_chk6_14 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 187353 klTree13_c6_257 = true := by rfl
private theorem k13sub1_chk6_15 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 188082 klTree13_c6_258 = true := by rfl
private theorem k13sub1_chk6_16 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 188811 klTree13_c6_259 = true := by rfl
private theorem k13sub1_chk6_17 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 189540 klTree13_c6_260 = true := by rfl
private theorem k13sub1_chk6_18 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 190269 klTree13_c6_261 = true := by rfl
private theorem k13sub1_chk6_19 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 190998 klTree13_c6_262 = true := by rfl
private theorem k13sub1_chk6_20 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 191727 klTree13_c6_263 = true := by rfl
private theorem k13sub1_chk6_21 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 192456 klTree13_c6_264 = true := by rfl
private theorem k13sub1_chk6_22 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 193185 klTree13_c6_265 = true := by rfl
private theorem k13sub1_chk6_23 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 193914 klTree13_c6_266 = true := by rfl
private theorem k13sub1_chk6_24 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 194643 klTree13_c6_267 = true := by rfl
private theorem k13sub1_chk6_25 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 195372 klTree13_c6_268 = true := by rfl
private theorem k13sub1_chk6_26 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 196101 klTree13_c6_269 = true := by rfl
private theorem k13sub1_chk6_27 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 196830 klTree13_c6_270 = true := by rfl
private theorem k13sub1_chk6_28 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 197559 klTree13_c6_271 = true := by rfl
private theorem k13sub1_chk6_29 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 198288 klTree13_c6_272 = true := by rfl
private theorem k13sub1_chk6_30 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 199017 klTree13_c6_273 = true := by rfl
private theorem k13sub1_chk6_31 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 199746 klTree13_c6_274 = true := by rfl
private theorem k13sub1_chk6_32 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 200475 klTree13_c6_275 = true := by rfl
private theorem k13sub1_chk6_33 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 201204 klTree13_c6_276 = true := by rfl
private theorem k13sub1_chk6_34 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 201933 klTree13_c6_277 = true := by rfl
private theorem k13sub1_chk6_35 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 202662 klTree13_c6_278 = true := by rfl
private theorem k13sub1_chk6_36 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 203391 klTree13_c6_279 = true := by rfl
private theorem k13sub1_chk6_37 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 204120 klTree13_c6_280 = true := by rfl
private theorem k13sub1_chk6_38 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 204849 klTree13_c6_281 = true := by rfl
private theorem k13sub1_chk6_39 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 205578 klTree13_c6_282 = true := by rfl
private theorem k13sub1_chk6_40 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 206307 klTree13_c6_283 = true := by rfl
private theorem k13sub1_chk6_41 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 207036 klTree13_c6_284 = true := by rfl
private theorem k13sub1_chk6_42 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 207765 klTree13_c6_285 = true := by rfl
private theorem k13sub1_chk6_43 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 208494 klTree13_c6_286 = true := by rfl
private theorem k13sub1_chk6_44 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 209223 klTree13_c6_287 = true := by rfl
private theorem k13sub1_chk6_45 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 209952 klTree13_c6_288 = true := by rfl
private theorem k13sub1_chk6_46 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 210681 klTree13_c6_289 = true := by rfl
private theorem k13sub1_chk6_47 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 211410 klTree13_c6_290 = true := by rfl
private theorem k13sub1_chk6_48 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 212139 klTree13_c6_291 = true := by rfl
private theorem k13sub1_chk6_49 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 212868 klTree13_c6_292 = true := by rfl
private theorem k13sub1_chk6_50 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 213597 klTree13_c6_293 = true := by rfl
private theorem k13sub1_chk6_51 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 214326 klTree13_c6_294 = true := by rfl
private theorem k13sub1_chk6_52 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 215055 klTree13_c6_295 = true := by rfl
private theorem k13sub1_chk6_53 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 215784 klTree13_c6_296 = true := by rfl
private theorem k13sub1_chk6_54 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 216513 klTree13_c6_297 = true := by rfl
private theorem k13sub1_chk6_55 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 217242 klTree13_c6_298 = true := by rfl
private theorem k13sub1_chk6_56 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 217971 klTree13_c6_299 = true := by rfl
private theorem k13sub1_chk6_57 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 218700 klTree13_c6_300 = true := by rfl
private theorem k13sub1_chk6_58 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 219429 klTree13_c6_301 = true := by rfl
private theorem k13sub1_chk6_59 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 220158 klTree13_c6_302 = true := by rfl
private theorem k13sub1_chk6_60 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 220887 klTree13_c6_303 = true := by rfl
private theorem k13sub1_chk6_61 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 221616 klTree13_c6_304 = true := by rfl
private theorem k13sub1_chk6_62 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 222345 klTree13_c6_305 = true := by rfl
private theorem k13sub1_chk6_63 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 223074 klTree13_c6_306 = true := by rfl
private theorem k13sub1_chk6_64 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 223803 klTree13_c6_307 = true := by rfl
private theorem k13sub1_chk6_65 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 224532 klTree13_c6_308 = true := by rfl
private theorem k13sub1_chk6_66 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 225261 klTree13_c6_309 = true := by rfl
private theorem k13sub1_chk6_67 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 225990 klTree13_c6_310 = true := by rfl
private theorem k13sub1_chk6_68 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 226719 klTree13_c6_311 = true := by rfl
private theorem k13sub1_chk6_69 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 227448 klTree13_c6_312 = true := by rfl
private theorem k13sub1_chk6_70 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 228177 klTree13_c6_313 = true := by rfl
private theorem k13sub1_chk6_71 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 228906 klTree13_c6_314 = true := by rfl
private theorem k13sub1_chk6_72 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 229635 klTree13_c6_315 = true := by rfl
private theorem k13sub1_chk6_73 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 230364 klTree13_c6_316 = true := by rfl
private theorem k13sub1_chk6_74 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 231093 klTree13_c6_317 = true := by rfl
private theorem k13sub1_chk6_75 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 231822 klTree13_c6_318 = true := by rfl
private theorem k13sub1_chk6_76 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 232551 klTree13_c6_319 = true := by rfl
private theorem k13sub1_chk6_77 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 233280 klTree13_c6_320 = true := by rfl
private theorem k13sub1_chk6_78 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 234009 klTree13_c6_321 = true := by rfl
private theorem k13sub1_chk6_79 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 234738 klTree13_c6_322 = true := by rfl
private theorem k13sub1_chk6_80 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 235467 klTree13_c6_323 = true := by rfl
private theorem k13sub1_chk6_81 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 236196 klTree13_c6_324 = true := by rfl
private theorem k13sub1_chk6_82 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 236925 klTree13_c6_325 = true := by rfl
private theorem k13sub1_chk6_83 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 237654 klTree13_c6_326 = true := by rfl
private theorem k13sub1_chk6_84 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 238383 klTree13_c6_327 = true := by rfl
private theorem k13sub1_chk6_85 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 239112 klTree13_c6_328 = true := by rfl
private theorem k13sub1_chk6_86 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 239841 klTree13_c6_329 = true := by rfl
private theorem k13sub1_chk6_87 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 240570 klTree13_c6_330 = true := by rfl
private theorem k13sub1_chk6_88 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 241299 klTree13_c6_331 = true := by rfl
private theorem k13sub1_chk6_89 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 242028 klTree13_c6_332 = true := by rfl
private theorem k13sub1_chk6_90 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 242757 klTree13_c6_333 = true := by rfl
private theorem k13sub1_chk6_91 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 243486 klTree13_c6_334 = true := by rfl
private theorem k13sub1_chk6_92 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 244215 klTree13_c6_335 = true := by rfl
private theorem k13sub1_chk6_93 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 244944 klTree13_c6_336 = true := by rfl
private theorem k13sub1_chk6_94 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 245673 klTree13_c6_337 = true := by rfl
private theorem k13sub1_chk6_95 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 246402 klTree13_c6_338 = true := by rfl
private theorem k13sub1_chk6_96 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 247131 klTree13_c6_339 = true := by rfl
private theorem k13sub1_chk6_97 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 247860 klTree13_c6_340 = true := by rfl
private theorem k13sub1_chk6_98 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 248589 klTree13_c6_341 = true := by rfl
private theorem k13sub1_chk6_99 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 249318 klTree13_c6_342 = true := by rfl
private theorem k13sub1_chk6_100 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 250047 klTree13_c6_343 = true := by rfl
private theorem k13sub1_chk6_101 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 250776 klTree13_c6_344 = true := by rfl
private theorem k13sub1_chk6_102 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 251505 klTree13_c6_345 = true := by rfl
private theorem k13sub1_chk6_103 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 252234 klTree13_c6_346 = true := by rfl
private theorem k13sub1_chk6_104 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 252963 klTree13_c6_347 = true := by rfl
private theorem k13sub1_chk6_105 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 253692 klTree13_c6_348 = true := by rfl
private theorem k13sub1_chk6_106 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 254421 klTree13_c6_349 = true := by rfl
private theorem k13sub1_chk6_107 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 255150 klTree13_c6_350 = true := by rfl
private theorem k13sub1_chk6_108 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 255879 klTree13_c6_351 = true := by rfl
private theorem k13sub1_chk6_109 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 256608 klTree13_c6_352 = true := by rfl
private theorem k13sub1_chk6_110 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 257337 klTree13_c6_353 = true := by rfl
private theorem k13sub1_chk6_111 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 258066 klTree13_c6_354 = true := by rfl
private theorem k13sub1_chk6_112 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 258795 klTree13_c6_355 = true := by rfl
private theorem k13sub1_chk6_113 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 259524 klTree13_c6_356 = true := by rfl
private theorem k13sub1_chk6_114 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 260253 klTree13_c6_357 = true := by rfl
private theorem k13sub1_chk6_115 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 260982 klTree13_c6_358 = true := by rfl
private theorem k13sub1_chk6_116 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 261711 klTree13_c6_359 = true := by rfl
private theorem k13sub1_chk6_117 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 262440 klTree13_c6_360 = true := by rfl
private theorem k13sub1_chk6_118 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 263169 klTree13_c6_361 = true := by rfl
private theorem k13sub1_chk6_119 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 263898 klTree13_c6_362 = true := by rfl
private theorem k13sub1_chk6_120 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 264627 klTree13_c6_363 = true := by rfl
private theorem k13sub1_chk6_121 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 265356 klTree13_c6_364 = true := by rfl
private theorem k13sub1_chk6_122 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 266085 klTree13_c6_365 = true := by rfl
private theorem k13sub1_chk6_123 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 266814 klTree13_c6_366 = true := by rfl
private theorem k13sub1_chk6_124 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 267543 klTree13_c6_367 = true := by rfl
private theorem k13sub1_chk6_125 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 268272 klTree13_c6_368 = true := by rfl
private theorem k13sub1_chk6_126 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 269001 klTree13_c6_369 = true := by rfl
private theorem k13sub1_chk6_127 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 269730 klTree13_c6_370 = true := by rfl
private theorem k13sub1_chk6_128 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 270459 klTree13_c6_371 = true := by rfl
private theorem k13sub1_chk6_129 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 271188 klTree13_c6_372 = true := by rfl
private theorem k13sub1_chk6_130 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 271917 klTree13_c6_373 = true := by rfl
private theorem k13sub1_chk6_131 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 272646 klTree13_c6_374 = true := by rfl
private theorem k13sub1_chk6_132 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 273375 klTree13_c6_375 = true := by rfl
private theorem k13sub1_chk6_133 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 274104 klTree13_c6_376 = true := by rfl
private theorem k13sub1_chk6_134 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 274833 klTree13_c6_377 = true := by rfl
private theorem k13sub1_chk6_135 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 275562 klTree13_c6_378 = true := by rfl
private theorem k13sub1_chk6_136 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 276291 klTree13_c6_379 = true := by rfl
private theorem k13sub1_chk6_137 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 277020 klTree13_c6_380 = true := by rfl
private theorem k13sub1_chk6_138 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 277749 klTree13_c6_381 = true := by rfl
private theorem k13sub1_chk6_139 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 278478 klTree13_c6_382 = true := by rfl
private theorem k13sub1_chk6_140 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 279207 klTree13_c6_383 = true := by rfl
private theorem k13sub1_chk6_141 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 279936 klTree13_c6_384 = true := by rfl
private theorem k13sub1_chk6_142 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 280665 klTree13_c6_385 = true := by rfl
private theorem k13sub1_chk6_143 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 281394 klTree13_c6_386 = true := by rfl
private theorem k13sub1_chk6_144 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 282123 klTree13_c6_387 = true := by rfl
private theorem k13sub1_chk6_145 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 282852 klTree13_c6_388 = true := by rfl
private theorem k13sub1_chk6_146 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 283581 klTree13_c6_389 = true := by rfl
private theorem k13sub1_chk6_147 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 284310 klTree13_c6_390 = true := by rfl
private theorem k13sub1_chk6_148 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 285039 klTree13_c6_391 = true := by rfl
private theorem k13sub1_chk6_149 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 285768 klTree13_c6_392 = true := by rfl
private theorem k13sub1_chk6_150 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 286497 klTree13_c6_393 = true := by rfl
private theorem k13sub1_chk6_151 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 287226 klTree13_c6_394 = true := by rfl
private theorem k13sub1_chk6_152 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 287955 klTree13_c6_395 = true := by rfl
private theorem k13sub1_chk6_153 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 288684 klTree13_c6_396 = true := by rfl
private theorem k13sub1_chk6_154 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 289413 klTree13_c6_397 = true := by rfl
private theorem k13sub1_chk6_155 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 290142 klTree13_c6_398 = true := by rfl
private theorem k13sub1_chk6_156 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 290871 klTree13_c6_399 = true := by rfl
private theorem k13sub1_chk6_157 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 291600 klTree13_c6_400 = true := by rfl
private theorem k13sub1_chk6_158 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 292329 klTree13_c6_401 = true := by rfl
private theorem k13sub1_chk6_159 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 293058 klTree13_c6_402 = true := by rfl
private theorem k13sub1_chk6_160 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 293787 klTree13_c6_403 = true := by rfl
private theorem k13sub1_chk6_161 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 294516 klTree13_c6_404 = true := by rfl
private theorem k13sub1_chk6_162 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 295245 klTree13_c6_405 = true := by rfl
private theorem k13sub1_chk6_163 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 295974 klTree13_c6_406 = true := by rfl
private theorem k13sub1_chk6_164 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 296703 klTree13_c6_407 = true := by rfl
private theorem k13sub1_chk6_165 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 297432 klTree13_c6_408 = true := by rfl
private theorem k13sub1_chk6_166 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 298161 klTree13_c6_409 = true := by rfl
private theorem k13sub1_chk6_167 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 298890 klTree13_c6_410 = true := by rfl
private theorem k13sub1_chk6_168 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 299619 klTree13_c6_411 = true := by rfl
private theorem k13sub1_chk6_169 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 300348 klTree13_c6_412 = true := by rfl
private theorem k13sub1_chk6_170 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 301077 klTree13_c6_413 = true := by rfl
private theorem k13sub1_chk6_171 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 301806 klTree13_c6_414 = true := by rfl
private theorem k13sub1_chk6_172 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 302535 klTree13_c6_415 = true := by rfl
private theorem k13sub1_chk6_173 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 303264 klTree13_c6_416 = true := by rfl
private theorem k13sub1_chk6_174 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 303993 klTree13_c6_417 = true := by rfl
private theorem k13sub1_chk6_175 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 304722 klTree13_c6_418 = true := by rfl
private theorem k13sub1_chk6_176 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 305451 klTree13_c6_419 = true := by rfl
private theorem k13sub1_chk6_177 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 306180 klTree13_c6_420 = true := by rfl
private theorem k13sub1_chk6_178 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 306909 klTree13_c6_421 = true := by rfl
private theorem k13sub1_chk6_179 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 307638 klTree13_c6_422 = true := by rfl
private theorem k13sub1_chk6_180 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 308367 klTree13_c6_423 = true := by rfl
private theorem k13sub1_chk6_181 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 309096 klTree13_c6_424 = true := by rfl
private theorem k13sub1_chk6_182 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 309825 klTree13_c6_425 = true := by rfl
private theorem k13sub1_chk6_183 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 310554 klTree13_c6_426 = true := by rfl
private theorem k13sub1_chk6_184 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 311283 klTree13_c6_427 = true := by rfl
private theorem k13sub1_chk6_185 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 312012 klTree13_c6_428 = true := by rfl
private theorem k13sub1_chk6_186 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 312741 klTree13_c6_429 = true := by rfl
private theorem k13sub1_chk6_187 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 313470 klTree13_c6_430 = true := by rfl
private theorem k13sub1_chk6_188 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 314199 klTree13_c6_431 = true := by rfl
private theorem k13sub1_chk6_189 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 314928 klTree13_c6_432 = true := by rfl
private theorem k13sub1_chk6_190 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 315657 klTree13_c6_433 = true := by rfl
private theorem k13sub1_chk6_191 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 316386 klTree13_c6_434 = true := by rfl
private theorem k13sub1_chk6_192 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 317115 klTree13_c6_435 = true := by rfl
private theorem k13sub1_chk6_193 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 317844 klTree13_c6_436 = true := by rfl
private theorem k13sub1_chk6_194 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 318573 klTree13_c6_437 = true := by rfl
private theorem k13sub1_chk6_195 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 319302 klTree13_c6_438 = true := by rfl
private theorem k13sub1_chk6_196 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 320031 klTree13_c6_439 = true := by rfl
private theorem k13sub1_chk6_197 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 320760 klTree13_c6_440 = true := by rfl
private theorem k13sub1_chk6_198 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 321489 klTree13_c6_441 = true := by rfl
private theorem k13sub1_chk6_199 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 322218 klTree13_c6_442 = true := by rfl
private theorem k13sub1_chk6_200 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 322947 klTree13_c6_443 = true := by rfl
private theorem k13sub1_chk6_201 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 323676 klTree13_c6_444 = true := by rfl
private theorem k13sub1_chk6_202 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 324405 klTree13_c6_445 = true := by rfl
private theorem k13sub1_chk6_203 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 325134 klTree13_c6_446 = true := by rfl
private theorem k13sub1_chk6_204 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 325863 klTree13_c6_447 = true := by rfl
private theorem k13sub1_chk6_205 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 326592 klTree13_c6_448 = true := by rfl
private theorem k13sub1_chk6_206 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 327321 klTree13_c6_449 = true := by rfl
private theorem k13sub1_chk6_207 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 328050 klTree13_c6_450 = true := by rfl
private theorem k13sub1_chk6_208 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 328779 klTree13_c6_451 = true := by rfl
private theorem k13sub1_chk6_209 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 329508 klTree13_c6_452 = true := by rfl
private theorem k13sub1_chk6_210 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 330237 klTree13_c6_453 = true := by rfl
private theorem k13sub1_chk6_211 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 330966 klTree13_c6_454 = true := by rfl
private theorem k13sub1_chk6_212 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 331695 klTree13_c6_455 = true := by rfl
private theorem k13sub1_chk6_213 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 332424 klTree13_c6_456 = true := by rfl
private theorem k13sub1_chk6_214 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 333153 klTree13_c6_457 = true := by rfl
private theorem k13sub1_chk6_215 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 333882 klTree13_c6_458 = true := by rfl
private theorem k13sub1_chk6_216 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 334611 klTree13_c6_459 = true := by rfl
private theorem k13sub1_chk6_217 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 335340 klTree13_c6_460 = true := by rfl
private theorem k13sub1_chk6_218 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 336069 klTree13_c6_461 = true := by rfl
private theorem k13sub1_chk6_219 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 336798 klTree13_c6_462 = true := by rfl
private theorem k13sub1_chk6_220 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 337527 klTree13_c6_463 = true := by rfl
private theorem k13sub1_chk6_221 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 338256 klTree13_c6_464 = true := by rfl
private theorem k13sub1_chk6_222 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 338985 klTree13_c6_465 = true := by rfl
private theorem k13sub1_chk6_223 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 339714 klTree13_c6_466 = true := by rfl
private theorem k13sub1_chk6_224 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 340443 klTree13_c6_467 = true := by rfl
private theorem k13sub1_chk6_225 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 341172 klTree13_c6_468 = true := by rfl
private theorem k13sub1_chk6_226 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 341901 klTree13_c6_469 = true := by rfl
private theorem k13sub1_chk6_227 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 342630 klTree13_c6_470 = true := by rfl
private theorem k13sub1_chk6_228 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 343359 klTree13_c6_471 = true := by rfl
private theorem k13sub1_chk6_229 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 344088 klTree13_c6_472 = true := by rfl
private theorem k13sub1_chk6_230 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 344817 klTree13_c6_473 = true := by rfl
private theorem k13sub1_chk6_231 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 345546 klTree13_c6_474 = true := by rfl
private theorem k13sub1_chk6_232 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 346275 klTree13_c6_475 = true := by rfl
private theorem k13sub1_chk6_233 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 347004 klTree13_c6_476 = true := by rfl
private theorem k13sub1_chk6_234 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 347733 klTree13_c6_477 = true := by rfl
private theorem k13sub1_chk6_235 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 348462 klTree13_c6_478 = true := by rfl
private theorem k13sub1_chk6_236 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 349191 klTree13_c6_479 = true := by rfl
private theorem k13sub1_chk6_237 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 349920 klTree13_c6_480 = true := by rfl
private theorem k13sub1_chk6_238 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 350649 klTree13_c6_481 = true := by rfl
private theorem k13sub1_chk6_239 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 351378 klTree13_c6_482 = true := by rfl
private theorem k13sub1_chk6_240 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 352107 klTree13_c6_483 = true := by rfl
private theorem k13sub1_chk6_241 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 352836 klTree13_c6_484 = true := by rfl
private theorem k13sub1_chk6_242 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 6 353565 klTree13_c6_485 = true := by rfl
private theorem k13sub1_chk7_0 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 177147 (.n klTree13_c6_243 klTree13_c6_244 klTree13_c6_245) = true :=
  klFastCheck_node k13sub1_chk6_0 k13sub1_chk6_1 k13sub1_chk6_2
private theorem k13sub1_chk7_1 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 179334 (.n klTree13_c6_246 klTree13_c6_247 klTree13_c6_248) = true :=
  klFastCheck_node k13sub1_chk6_3 k13sub1_chk6_4 k13sub1_chk6_5
private theorem k13sub1_chk7_2 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 181521 (.n klTree13_c6_249 klTree13_c6_250 klTree13_c6_251) = true :=
  klFastCheck_node k13sub1_chk6_6 k13sub1_chk6_7 k13sub1_chk6_8
private theorem k13sub1_chk7_3 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 183708 (.n klTree13_c6_252 klTree13_c6_253 klTree13_c6_254) = true :=
  klFastCheck_node k13sub1_chk6_9 k13sub1_chk6_10 k13sub1_chk6_11
private theorem k13sub1_chk7_4 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 185895 (.n klTree13_c6_255 klTree13_c6_256 klTree13_c6_257) = true :=
  klFastCheck_node k13sub1_chk6_12 k13sub1_chk6_13 k13sub1_chk6_14
private theorem k13sub1_chk7_5 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 188082 (.n klTree13_c6_258 klTree13_c6_259 klTree13_c6_260) = true :=
  klFastCheck_node k13sub1_chk6_15 k13sub1_chk6_16 k13sub1_chk6_17
private theorem k13sub1_chk7_6 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 190269 (.n klTree13_c6_261 klTree13_c6_262 klTree13_c6_263) = true :=
  klFastCheck_node k13sub1_chk6_18 k13sub1_chk6_19 k13sub1_chk6_20
private theorem k13sub1_chk7_7 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 192456 (.n klTree13_c6_264 klTree13_c6_265 klTree13_c6_266) = true :=
  klFastCheck_node k13sub1_chk6_21 k13sub1_chk6_22 k13sub1_chk6_23
private theorem k13sub1_chk7_8 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 194643 (.n klTree13_c6_267 klTree13_c6_268 klTree13_c6_269) = true :=
  klFastCheck_node k13sub1_chk6_24 k13sub1_chk6_25 k13sub1_chk6_26
private theorem k13sub1_chk7_9 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 196830 (.n klTree13_c6_270 klTree13_c6_271 klTree13_c6_272) = true :=
  klFastCheck_node k13sub1_chk6_27 k13sub1_chk6_28 k13sub1_chk6_29
private theorem k13sub1_chk7_10 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 199017 (.n klTree13_c6_273 klTree13_c6_274 klTree13_c6_275) = true :=
  klFastCheck_node k13sub1_chk6_30 k13sub1_chk6_31 k13sub1_chk6_32
private theorem k13sub1_chk7_11 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 201204 (.n klTree13_c6_276 klTree13_c6_277 klTree13_c6_278) = true :=
  klFastCheck_node k13sub1_chk6_33 k13sub1_chk6_34 k13sub1_chk6_35
private theorem k13sub1_chk7_12 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 203391 (.n klTree13_c6_279 klTree13_c6_280 klTree13_c6_281) = true :=
  klFastCheck_node k13sub1_chk6_36 k13sub1_chk6_37 k13sub1_chk6_38
private theorem k13sub1_chk7_13 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 205578 (.n klTree13_c6_282 klTree13_c6_283 klTree13_c6_284) = true :=
  klFastCheck_node k13sub1_chk6_39 k13sub1_chk6_40 k13sub1_chk6_41
private theorem k13sub1_chk7_14 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 207765 (.n klTree13_c6_285 klTree13_c6_286 klTree13_c6_287) = true :=
  klFastCheck_node k13sub1_chk6_42 k13sub1_chk6_43 k13sub1_chk6_44
private theorem k13sub1_chk7_15 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 209952 (.n klTree13_c6_288 klTree13_c6_289 klTree13_c6_290) = true :=
  klFastCheck_node k13sub1_chk6_45 k13sub1_chk6_46 k13sub1_chk6_47
private theorem k13sub1_chk7_16 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 212139 (.n klTree13_c6_291 klTree13_c6_292 klTree13_c6_293) = true :=
  klFastCheck_node k13sub1_chk6_48 k13sub1_chk6_49 k13sub1_chk6_50
private theorem k13sub1_chk7_17 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 214326 (.n klTree13_c6_294 klTree13_c6_295 klTree13_c6_296) = true :=
  klFastCheck_node k13sub1_chk6_51 k13sub1_chk6_52 k13sub1_chk6_53
private theorem k13sub1_chk7_18 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 216513 (.n klTree13_c6_297 klTree13_c6_298 klTree13_c6_299) = true :=
  klFastCheck_node k13sub1_chk6_54 k13sub1_chk6_55 k13sub1_chk6_56
private theorem k13sub1_chk7_19 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 218700 (.n klTree13_c6_300 klTree13_c6_301 klTree13_c6_302) = true :=
  klFastCheck_node k13sub1_chk6_57 k13sub1_chk6_58 k13sub1_chk6_59
private theorem k13sub1_chk7_20 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 220887 (.n klTree13_c6_303 klTree13_c6_304 klTree13_c6_305) = true :=
  klFastCheck_node k13sub1_chk6_60 k13sub1_chk6_61 k13sub1_chk6_62
private theorem k13sub1_chk7_21 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 223074 (.n klTree13_c6_306 klTree13_c6_307 klTree13_c6_308) = true :=
  klFastCheck_node k13sub1_chk6_63 k13sub1_chk6_64 k13sub1_chk6_65
private theorem k13sub1_chk7_22 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 225261 (.n klTree13_c6_309 klTree13_c6_310 klTree13_c6_311) = true :=
  klFastCheck_node k13sub1_chk6_66 k13sub1_chk6_67 k13sub1_chk6_68
private theorem k13sub1_chk7_23 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 227448 (.n klTree13_c6_312 klTree13_c6_313 klTree13_c6_314) = true :=
  klFastCheck_node k13sub1_chk6_69 k13sub1_chk6_70 k13sub1_chk6_71
private theorem k13sub1_chk7_24 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 229635 (.n klTree13_c6_315 klTree13_c6_316 klTree13_c6_317) = true :=
  klFastCheck_node k13sub1_chk6_72 k13sub1_chk6_73 k13sub1_chk6_74
private theorem k13sub1_chk7_25 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 231822 (.n klTree13_c6_318 klTree13_c6_319 klTree13_c6_320) = true :=
  klFastCheck_node k13sub1_chk6_75 k13sub1_chk6_76 k13sub1_chk6_77
private theorem k13sub1_chk7_26 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 234009 (.n klTree13_c6_321 klTree13_c6_322 klTree13_c6_323) = true :=
  klFastCheck_node k13sub1_chk6_78 k13sub1_chk6_79 k13sub1_chk6_80
private theorem k13sub1_chk7_27 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 236196 (.n klTree13_c6_324 klTree13_c6_325 klTree13_c6_326) = true :=
  klFastCheck_node k13sub1_chk6_81 k13sub1_chk6_82 k13sub1_chk6_83
private theorem k13sub1_chk7_28 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 238383 (.n klTree13_c6_327 klTree13_c6_328 klTree13_c6_329) = true :=
  klFastCheck_node k13sub1_chk6_84 k13sub1_chk6_85 k13sub1_chk6_86
private theorem k13sub1_chk7_29 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 240570 (.n klTree13_c6_330 klTree13_c6_331 klTree13_c6_332) = true :=
  klFastCheck_node k13sub1_chk6_87 k13sub1_chk6_88 k13sub1_chk6_89
private theorem k13sub1_chk7_30 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 242757 (.n klTree13_c6_333 klTree13_c6_334 klTree13_c6_335) = true :=
  klFastCheck_node k13sub1_chk6_90 k13sub1_chk6_91 k13sub1_chk6_92
private theorem k13sub1_chk7_31 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 244944 (.n klTree13_c6_336 klTree13_c6_337 klTree13_c6_338) = true :=
  klFastCheck_node k13sub1_chk6_93 k13sub1_chk6_94 k13sub1_chk6_95
private theorem k13sub1_chk7_32 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 247131 (.n klTree13_c6_339 klTree13_c6_340 klTree13_c6_341) = true :=
  klFastCheck_node k13sub1_chk6_96 k13sub1_chk6_97 k13sub1_chk6_98
private theorem k13sub1_chk7_33 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 249318 (.n klTree13_c6_342 klTree13_c6_343 klTree13_c6_344) = true :=
  klFastCheck_node k13sub1_chk6_99 k13sub1_chk6_100 k13sub1_chk6_101
private theorem k13sub1_chk7_34 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 251505 (.n klTree13_c6_345 klTree13_c6_346 klTree13_c6_347) = true :=
  klFastCheck_node k13sub1_chk6_102 k13sub1_chk6_103 k13sub1_chk6_104
private theorem k13sub1_chk7_35 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 253692 (.n klTree13_c6_348 klTree13_c6_349 klTree13_c6_350) = true :=
  klFastCheck_node k13sub1_chk6_105 k13sub1_chk6_106 k13sub1_chk6_107
private theorem k13sub1_chk7_36 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 255879 (.n klTree13_c6_351 klTree13_c6_352 klTree13_c6_353) = true :=
  klFastCheck_node k13sub1_chk6_108 k13sub1_chk6_109 k13sub1_chk6_110
private theorem k13sub1_chk7_37 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 258066 (.n klTree13_c6_354 klTree13_c6_355 klTree13_c6_356) = true :=
  klFastCheck_node k13sub1_chk6_111 k13sub1_chk6_112 k13sub1_chk6_113
private theorem k13sub1_chk7_38 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 260253 (.n klTree13_c6_357 klTree13_c6_358 klTree13_c6_359) = true :=
  klFastCheck_node k13sub1_chk6_114 k13sub1_chk6_115 k13sub1_chk6_116
private theorem k13sub1_chk7_39 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 262440 (.n klTree13_c6_360 klTree13_c6_361 klTree13_c6_362) = true :=
  klFastCheck_node k13sub1_chk6_117 k13sub1_chk6_118 k13sub1_chk6_119
private theorem k13sub1_chk7_40 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 264627 (.n klTree13_c6_363 klTree13_c6_364 klTree13_c6_365) = true :=
  klFastCheck_node k13sub1_chk6_120 k13sub1_chk6_121 k13sub1_chk6_122
private theorem k13sub1_chk7_41 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 266814 (.n klTree13_c6_366 klTree13_c6_367 klTree13_c6_368) = true :=
  klFastCheck_node k13sub1_chk6_123 k13sub1_chk6_124 k13sub1_chk6_125
private theorem k13sub1_chk7_42 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 269001 (.n klTree13_c6_369 klTree13_c6_370 klTree13_c6_371) = true :=
  klFastCheck_node k13sub1_chk6_126 k13sub1_chk6_127 k13sub1_chk6_128
private theorem k13sub1_chk7_43 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 271188 (.n klTree13_c6_372 klTree13_c6_373 klTree13_c6_374) = true :=
  klFastCheck_node k13sub1_chk6_129 k13sub1_chk6_130 k13sub1_chk6_131
private theorem k13sub1_chk7_44 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 273375 (.n klTree13_c6_375 klTree13_c6_376 klTree13_c6_377) = true :=
  klFastCheck_node k13sub1_chk6_132 k13sub1_chk6_133 k13sub1_chk6_134
private theorem k13sub1_chk7_45 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 275562 (.n klTree13_c6_378 klTree13_c6_379 klTree13_c6_380) = true :=
  klFastCheck_node k13sub1_chk6_135 k13sub1_chk6_136 k13sub1_chk6_137
private theorem k13sub1_chk7_46 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 277749 (.n klTree13_c6_381 klTree13_c6_382 klTree13_c6_383) = true :=
  klFastCheck_node k13sub1_chk6_138 k13sub1_chk6_139 k13sub1_chk6_140
private theorem k13sub1_chk7_47 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 279936 (.n klTree13_c6_384 klTree13_c6_385 klTree13_c6_386) = true :=
  klFastCheck_node k13sub1_chk6_141 k13sub1_chk6_142 k13sub1_chk6_143
private theorem k13sub1_chk7_48 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 282123 (.n klTree13_c6_387 klTree13_c6_388 klTree13_c6_389) = true :=
  klFastCheck_node k13sub1_chk6_144 k13sub1_chk6_145 k13sub1_chk6_146
private theorem k13sub1_chk7_49 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 284310 (.n klTree13_c6_390 klTree13_c6_391 klTree13_c6_392) = true :=
  klFastCheck_node k13sub1_chk6_147 k13sub1_chk6_148 k13sub1_chk6_149
private theorem k13sub1_chk7_50 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 286497 (.n klTree13_c6_393 klTree13_c6_394 klTree13_c6_395) = true :=
  klFastCheck_node k13sub1_chk6_150 k13sub1_chk6_151 k13sub1_chk6_152
private theorem k13sub1_chk7_51 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 288684 (.n klTree13_c6_396 klTree13_c6_397 klTree13_c6_398) = true :=
  klFastCheck_node k13sub1_chk6_153 k13sub1_chk6_154 k13sub1_chk6_155
private theorem k13sub1_chk7_52 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 290871 (.n klTree13_c6_399 klTree13_c6_400 klTree13_c6_401) = true :=
  klFastCheck_node k13sub1_chk6_156 k13sub1_chk6_157 k13sub1_chk6_158
private theorem k13sub1_chk7_53 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 293058 (.n klTree13_c6_402 klTree13_c6_403 klTree13_c6_404) = true :=
  klFastCheck_node k13sub1_chk6_159 k13sub1_chk6_160 k13sub1_chk6_161
private theorem k13sub1_chk7_54 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 295245 (.n klTree13_c6_405 klTree13_c6_406 klTree13_c6_407) = true :=
  klFastCheck_node k13sub1_chk6_162 k13sub1_chk6_163 k13sub1_chk6_164
private theorem k13sub1_chk7_55 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 297432 (.n klTree13_c6_408 klTree13_c6_409 klTree13_c6_410) = true :=
  klFastCheck_node k13sub1_chk6_165 k13sub1_chk6_166 k13sub1_chk6_167
private theorem k13sub1_chk7_56 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 299619 (.n klTree13_c6_411 klTree13_c6_412 klTree13_c6_413) = true :=
  klFastCheck_node k13sub1_chk6_168 k13sub1_chk6_169 k13sub1_chk6_170
private theorem k13sub1_chk7_57 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 301806 (.n klTree13_c6_414 klTree13_c6_415 klTree13_c6_416) = true :=
  klFastCheck_node k13sub1_chk6_171 k13sub1_chk6_172 k13sub1_chk6_173
private theorem k13sub1_chk7_58 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 303993 (.n klTree13_c6_417 klTree13_c6_418 klTree13_c6_419) = true :=
  klFastCheck_node k13sub1_chk6_174 k13sub1_chk6_175 k13sub1_chk6_176
private theorem k13sub1_chk7_59 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 306180 (.n klTree13_c6_420 klTree13_c6_421 klTree13_c6_422) = true :=
  klFastCheck_node k13sub1_chk6_177 k13sub1_chk6_178 k13sub1_chk6_179
private theorem k13sub1_chk7_60 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 308367 (.n klTree13_c6_423 klTree13_c6_424 klTree13_c6_425) = true :=
  klFastCheck_node k13sub1_chk6_180 k13sub1_chk6_181 k13sub1_chk6_182
private theorem k13sub1_chk7_61 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 310554 (.n klTree13_c6_426 klTree13_c6_427 klTree13_c6_428) = true :=
  klFastCheck_node k13sub1_chk6_183 k13sub1_chk6_184 k13sub1_chk6_185
private theorem k13sub1_chk7_62 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 312741 (.n klTree13_c6_429 klTree13_c6_430 klTree13_c6_431) = true :=
  klFastCheck_node k13sub1_chk6_186 k13sub1_chk6_187 k13sub1_chk6_188
private theorem k13sub1_chk7_63 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 314928 (.n klTree13_c6_432 klTree13_c6_433 klTree13_c6_434) = true :=
  klFastCheck_node k13sub1_chk6_189 k13sub1_chk6_190 k13sub1_chk6_191
private theorem k13sub1_chk7_64 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 317115 (.n klTree13_c6_435 klTree13_c6_436 klTree13_c6_437) = true :=
  klFastCheck_node k13sub1_chk6_192 k13sub1_chk6_193 k13sub1_chk6_194
private theorem k13sub1_chk7_65 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 319302 (.n klTree13_c6_438 klTree13_c6_439 klTree13_c6_440) = true :=
  klFastCheck_node k13sub1_chk6_195 k13sub1_chk6_196 k13sub1_chk6_197
private theorem k13sub1_chk7_66 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 321489 (.n klTree13_c6_441 klTree13_c6_442 klTree13_c6_443) = true :=
  klFastCheck_node k13sub1_chk6_198 k13sub1_chk6_199 k13sub1_chk6_200
private theorem k13sub1_chk7_67 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 323676 (.n klTree13_c6_444 klTree13_c6_445 klTree13_c6_446) = true :=
  klFastCheck_node k13sub1_chk6_201 k13sub1_chk6_202 k13sub1_chk6_203
private theorem k13sub1_chk7_68 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 325863 (.n klTree13_c6_447 klTree13_c6_448 klTree13_c6_449) = true :=
  klFastCheck_node k13sub1_chk6_204 k13sub1_chk6_205 k13sub1_chk6_206
private theorem k13sub1_chk7_69 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 328050 (.n klTree13_c6_450 klTree13_c6_451 klTree13_c6_452) = true :=
  klFastCheck_node k13sub1_chk6_207 k13sub1_chk6_208 k13sub1_chk6_209
private theorem k13sub1_chk7_70 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 330237 (.n klTree13_c6_453 klTree13_c6_454 klTree13_c6_455) = true :=
  klFastCheck_node k13sub1_chk6_210 k13sub1_chk6_211 k13sub1_chk6_212
private theorem k13sub1_chk7_71 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 332424 (.n klTree13_c6_456 klTree13_c6_457 klTree13_c6_458) = true :=
  klFastCheck_node k13sub1_chk6_213 k13sub1_chk6_214 k13sub1_chk6_215
private theorem k13sub1_chk7_72 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 334611 (.n klTree13_c6_459 klTree13_c6_460 klTree13_c6_461) = true :=
  klFastCheck_node k13sub1_chk6_216 k13sub1_chk6_217 k13sub1_chk6_218
private theorem k13sub1_chk7_73 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 336798 (.n klTree13_c6_462 klTree13_c6_463 klTree13_c6_464) = true :=
  klFastCheck_node k13sub1_chk6_219 k13sub1_chk6_220 k13sub1_chk6_221
private theorem k13sub1_chk7_74 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 338985 (.n klTree13_c6_465 klTree13_c6_466 klTree13_c6_467) = true :=
  klFastCheck_node k13sub1_chk6_222 k13sub1_chk6_223 k13sub1_chk6_224
private theorem k13sub1_chk7_75 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 341172 (.n klTree13_c6_468 klTree13_c6_469 klTree13_c6_470) = true :=
  klFastCheck_node k13sub1_chk6_225 k13sub1_chk6_226 k13sub1_chk6_227
private theorem k13sub1_chk7_76 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 343359 (.n klTree13_c6_471 klTree13_c6_472 klTree13_c6_473) = true :=
  klFastCheck_node k13sub1_chk6_228 k13sub1_chk6_229 k13sub1_chk6_230
private theorem k13sub1_chk7_77 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 345546 (.n klTree13_c6_474 klTree13_c6_475 klTree13_c6_476) = true :=
  klFastCheck_node k13sub1_chk6_231 k13sub1_chk6_232 k13sub1_chk6_233
private theorem k13sub1_chk7_78 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 347733 (.n klTree13_c6_477 klTree13_c6_478 klTree13_c6_479) = true :=
  klFastCheck_node k13sub1_chk6_234 k13sub1_chk6_235 k13sub1_chk6_236
private theorem k13sub1_chk7_79 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 349920 (.n klTree13_c6_480 klTree13_c6_481 klTree13_c6_482) = true :=
  klFastCheck_node k13sub1_chk6_237 k13sub1_chk6_238 k13sub1_chk6_239
private theorem k13sub1_chk7_80 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 7 352107 (.n klTree13_c6_483 klTree13_c6_484 klTree13_c6_485) = true :=
  klFastCheck_node k13sub1_chk6_240 k13sub1_chk6_241 k13sub1_chk6_242
private theorem k13sub1_chk8_0 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 177147 (.n (.n klTree13_c6_243 klTree13_c6_244 klTree13_c6_245) (.n klTree13_c6_246 klTree13_c6_247 klTree13_c6_248) (.n klTree13_c6_249 klTree13_c6_250 klTree13_c6_251)) = true :=
  klFastCheck_node k13sub1_chk7_0 k13sub1_chk7_1 k13sub1_chk7_2
private theorem k13sub1_chk8_1 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 183708 (.n (.n klTree13_c6_252 klTree13_c6_253 klTree13_c6_254) (.n klTree13_c6_255 klTree13_c6_256 klTree13_c6_257) (.n klTree13_c6_258 klTree13_c6_259 klTree13_c6_260)) = true :=
  klFastCheck_node k13sub1_chk7_3 k13sub1_chk7_4 k13sub1_chk7_5
private theorem k13sub1_chk8_2 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 190269 (.n (.n klTree13_c6_261 klTree13_c6_262 klTree13_c6_263) (.n klTree13_c6_264 klTree13_c6_265 klTree13_c6_266) (.n klTree13_c6_267 klTree13_c6_268 klTree13_c6_269)) = true :=
  klFastCheck_node k13sub1_chk7_6 k13sub1_chk7_7 k13sub1_chk7_8
private theorem k13sub1_chk8_3 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 196830 (.n (.n klTree13_c6_270 klTree13_c6_271 klTree13_c6_272) (.n klTree13_c6_273 klTree13_c6_274 klTree13_c6_275) (.n klTree13_c6_276 klTree13_c6_277 klTree13_c6_278)) = true :=
  klFastCheck_node k13sub1_chk7_9 k13sub1_chk7_10 k13sub1_chk7_11
private theorem k13sub1_chk8_4 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 203391 (.n (.n klTree13_c6_279 klTree13_c6_280 klTree13_c6_281) (.n klTree13_c6_282 klTree13_c6_283 klTree13_c6_284) (.n klTree13_c6_285 klTree13_c6_286 klTree13_c6_287)) = true :=
  klFastCheck_node k13sub1_chk7_12 k13sub1_chk7_13 k13sub1_chk7_14
private theorem k13sub1_chk8_5 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 209952 (.n (.n klTree13_c6_288 klTree13_c6_289 klTree13_c6_290) (.n klTree13_c6_291 klTree13_c6_292 klTree13_c6_293) (.n klTree13_c6_294 klTree13_c6_295 klTree13_c6_296)) = true :=
  klFastCheck_node k13sub1_chk7_15 k13sub1_chk7_16 k13sub1_chk7_17
private theorem k13sub1_chk8_6 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 216513 (.n (.n klTree13_c6_297 klTree13_c6_298 klTree13_c6_299) (.n klTree13_c6_300 klTree13_c6_301 klTree13_c6_302) (.n klTree13_c6_303 klTree13_c6_304 klTree13_c6_305)) = true :=
  klFastCheck_node k13sub1_chk7_18 k13sub1_chk7_19 k13sub1_chk7_20
private theorem k13sub1_chk8_7 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 223074 (.n (.n klTree13_c6_306 klTree13_c6_307 klTree13_c6_308) (.n klTree13_c6_309 klTree13_c6_310 klTree13_c6_311) (.n klTree13_c6_312 klTree13_c6_313 klTree13_c6_314)) = true :=
  klFastCheck_node k13sub1_chk7_21 k13sub1_chk7_22 k13sub1_chk7_23
private theorem k13sub1_chk8_8 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 229635 (.n (.n klTree13_c6_315 klTree13_c6_316 klTree13_c6_317) (.n klTree13_c6_318 klTree13_c6_319 klTree13_c6_320) (.n klTree13_c6_321 klTree13_c6_322 klTree13_c6_323)) = true :=
  klFastCheck_node k13sub1_chk7_24 k13sub1_chk7_25 k13sub1_chk7_26
private theorem k13sub1_chk8_9 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 236196 (.n (.n klTree13_c6_324 klTree13_c6_325 klTree13_c6_326) (.n klTree13_c6_327 klTree13_c6_328 klTree13_c6_329) (.n klTree13_c6_330 klTree13_c6_331 klTree13_c6_332)) = true :=
  klFastCheck_node k13sub1_chk7_27 k13sub1_chk7_28 k13sub1_chk7_29
private theorem k13sub1_chk8_10 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 242757 (.n (.n klTree13_c6_333 klTree13_c6_334 klTree13_c6_335) (.n klTree13_c6_336 klTree13_c6_337 klTree13_c6_338) (.n klTree13_c6_339 klTree13_c6_340 klTree13_c6_341)) = true :=
  klFastCheck_node k13sub1_chk7_30 k13sub1_chk7_31 k13sub1_chk7_32
private theorem k13sub1_chk8_11 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 249318 (.n (.n klTree13_c6_342 klTree13_c6_343 klTree13_c6_344) (.n klTree13_c6_345 klTree13_c6_346 klTree13_c6_347) (.n klTree13_c6_348 klTree13_c6_349 klTree13_c6_350)) = true :=
  klFastCheck_node k13sub1_chk7_33 k13sub1_chk7_34 k13sub1_chk7_35
private theorem k13sub1_chk8_12 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 255879 (.n (.n klTree13_c6_351 klTree13_c6_352 klTree13_c6_353) (.n klTree13_c6_354 klTree13_c6_355 klTree13_c6_356) (.n klTree13_c6_357 klTree13_c6_358 klTree13_c6_359)) = true :=
  klFastCheck_node k13sub1_chk7_36 k13sub1_chk7_37 k13sub1_chk7_38
private theorem k13sub1_chk8_13 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 262440 (.n (.n klTree13_c6_360 klTree13_c6_361 klTree13_c6_362) (.n klTree13_c6_363 klTree13_c6_364 klTree13_c6_365) (.n klTree13_c6_366 klTree13_c6_367 klTree13_c6_368)) = true :=
  klFastCheck_node k13sub1_chk7_39 k13sub1_chk7_40 k13sub1_chk7_41
private theorem k13sub1_chk8_14 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 269001 (.n (.n klTree13_c6_369 klTree13_c6_370 klTree13_c6_371) (.n klTree13_c6_372 klTree13_c6_373 klTree13_c6_374) (.n klTree13_c6_375 klTree13_c6_376 klTree13_c6_377)) = true :=
  klFastCheck_node k13sub1_chk7_42 k13sub1_chk7_43 k13sub1_chk7_44
private theorem k13sub1_chk8_15 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 275562 (.n (.n klTree13_c6_378 klTree13_c6_379 klTree13_c6_380) (.n klTree13_c6_381 klTree13_c6_382 klTree13_c6_383) (.n klTree13_c6_384 klTree13_c6_385 klTree13_c6_386)) = true :=
  klFastCheck_node k13sub1_chk7_45 k13sub1_chk7_46 k13sub1_chk7_47
private theorem k13sub1_chk8_16 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 282123 (.n (.n klTree13_c6_387 klTree13_c6_388 klTree13_c6_389) (.n klTree13_c6_390 klTree13_c6_391 klTree13_c6_392) (.n klTree13_c6_393 klTree13_c6_394 klTree13_c6_395)) = true :=
  klFastCheck_node k13sub1_chk7_48 k13sub1_chk7_49 k13sub1_chk7_50
private theorem k13sub1_chk8_17 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 288684 (.n (.n klTree13_c6_396 klTree13_c6_397 klTree13_c6_398) (.n klTree13_c6_399 klTree13_c6_400 klTree13_c6_401) (.n klTree13_c6_402 klTree13_c6_403 klTree13_c6_404)) = true :=
  klFastCheck_node k13sub1_chk7_51 k13sub1_chk7_52 k13sub1_chk7_53
private theorem k13sub1_chk8_18 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 295245 (.n (.n klTree13_c6_405 klTree13_c6_406 klTree13_c6_407) (.n klTree13_c6_408 klTree13_c6_409 klTree13_c6_410) (.n klTree13_c6_411 klTree13_c6_412 klTree13_c6_413)) = true :=
  klFastCheck_node k13sub1_chk7_54 k13sub1_chk7_55 k13sub1_chk7_56
private theorem k13sub1_chk8_19 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 301806 (.n (.n klTree13_c6_414 klTree13_c6_415 klTree13_c6_416) (.n klTree13_c6_417 klTree13_c6_418 klTree13_c6_419) (.n klTree13_c6_420 klTree13_c6_421 klTree13_c6_422)) = true :=
  klFastCheck_node k13sub1_chk7_57 k13sub1_chk7_58 k13sub1_chk7_59
private theorem k13sub1_chk8_20 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 308367 (.n (.n klTree13_c6_423 klTree13_c6_424 klTree13_c6_425) (.n klTree13_c6_426 klTree13_c6_427 klTree13_c6_428) (.n klTree13_c6_429 klTree13_c6_430 klTree13_c6_431)) = true :=
  klFastCheck_node k13sub1_chk7_60 k13sub1_chk7_61 k13sub1_chk7_62
private theorem k13sub1_chk8_21 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 314928 (.n (.n klTree13_c6_432 klTree13_c6_433 klTree13_c6_434) (.n klTree13_c6_435 klTree13_c6_436 klTree13_c6_437) (.n klTree13_c6_438 klTree13_c6_439 klTree13_c6_440)) = true :=
  klFastCheck_node k13sub1_chk7_63 k13sub1_chk7_64 k13sub1_chk7_65
private theorem k13sub1_chk8_22 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 321489 (.n (.n klTree13_c6_441 klTree13_c6_442 klTree13_c6_443) (.n klTree13_c6_444 klTree13_c6_445 klTree13_c6_446) (.n klTree13_c6_447 klTree13_c6_448 klTree13_c6_449)) = true :=
  klFastCheck_node k13sub1_chk7_66 k13sub1_chk7_67 k13sub1_chk7_68
private theorem k13sub1_chk8_23 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 328050 (.n (.n klTree13_c6_450 klTree13_c6_451 klTree13_c6_452) (.n klTree13_c6_453 klTree13_c6_454 klTree13_c6_455) (.n klTree13_c6_456 klTree13_c6_457 klTree13_c6_458)) = true :=
  klFastCheck_node k13sub1_chk7_69 k13sub1_chk7_70 k13sub1_chk7_71
private theorem k13sub1_chk8_24 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 334611 (.n (.n klTree13_c6_459 klTree13_c6_460 klTree13_c6_461) (.n klTree13_c6_462 klTree13_c6_463 klTree13_c6_464) (.n klTree13_c6_465 klTree13_c6_466 klTree13_c6_467)) = true :=
  klFastCheck_node k13sub1_chk7_72 k13sub1_chk7_73 k13sub1_chk7_74
private theorem k13sub1_chk8_25 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 341172 (.n (.n klTree13_c6_468 klTree13_c6_469 klTree13_c6_470) (.n klTree13_c6_471 klTree13_c6_472 klTree13_c6_473) (.n klTree13_c6_474 klTree13_c6_475 klTree13_c6_476)) = true :=
  klFastCheck_node k13sub1_chk7_75 k13sub1_chk7_76 k13sub1_chk7_77
private theorem k13sub1_chk8_26 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 8 347733 (.n (.n klTree13_c6_477 klTree13_c6_478 klTree13_c6_479) (.n klTree13_c6_480 klTree13_c6_481 klTree13_c6_482) (.n klTree13_c6_483 klTree13_c6_484 klTree13_c6_485)) = true :=
  klFastCheck_node k13sub1_chk7_78 k13sub1_chk7_79 k13sub1_chk7_80
private theorem k13sub1_chk9_0 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 9 177147 (.n (.n (.n klTree13_c6_243 klTree13_c6_244 klTree13_c6_245) (.n klTree13_c6_246 klTree13_c6_247 klTree13_c6_248) (.n klTree13_c6_249 klTree13_c6_250 klTree13_c6_251)) (.n (.n klTree13_c6_252 klTree13_c6_253 klTree13_c6_254) (.n klTree13_c6_255 klTree13_c6_256 klTree13_c6_257) (.n klTree13_c6_258 klTree13_c6_259 klTree13_c6_260)) (.n (.n klTree13_c6_261 klTree13_c6_262 klTree13_c6_263) (.n klTree13_c6_264 klTree13_c6_265 klTree13_c6_266) (.n klTree13_c6_267 klTree13_c6_268 klTree13_c6_269))) = true :=
  klFastCheck_node k13sub1_chk8_0 k13sub1_chk8_1 k13sub1_chk8_2
private theorem k13sub1_chk9_1 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 9 196830 (.n (.n (.n klTree13_c6_270 klTree13_c6_271 klTree13_c6_272) (.n klTree13_c6_273 klTree13_c6_274 klTree13_c6_275) (.n klTree13_c6_276 klTree13_c6_277 klTree13_c6_278)) (.n (.n klTree13_c6_279 klTree13_c6_280 klTree13_c6_281) (.n klTree13_c6_282 klTree13_c6_283 klTree13_c6_284) (.n klTree13_c6_285 klTree13_c6_286 klTree13_c6_287)) (.n (.n klTree13_c6_288 klTree13_c6_289 klTree13_c6_290) (.n klTree13_c6_291 klTree13_c6_292 klTree13_c6_293) (.n klTree13_c6_294 klTree13_c6_295 klTree13_c6_296))) = true :=
  klFastCheck_node k13sub1_chk8_3 k13sub1_chk8_4 k13sub1_chk8_5
private theorem k13sub1_chk9_2 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 9 216513 (.n (.n (.n klTree13_c6_297 klTree13_c6_298 klTree13_c6_299) (.n klTree13_c6_300 klTree13_c6_301 klTree13_c6_302) (.n klTree13_c6_303 klTree13_c6_304 klTree13_c6_305)) (.n (.n klTree13_c6_306 klTree13_c6_307 klTree13_c6_308) (.n klTree13_c6_309 klTree13_c6_310 klTree13_c6_311) (.n klTree13_c6_312 klTree13_c6_313 klTree13_c6_314)) (.n (.n klTree13_c6_315 klTree13_c6_316 klTree13_c6_317) (.n klTree13_c6_318 klTree13_c6_319 klTree13_c6_320) (.n klTree13_c6_321 klTree13_c6_322 klTree13_c6_323))) = true :=
  klFastCheck_node k13sub1_chk8_6 k13sub1_chk8_7 k13sub1_chk8_8
private theorem k13sub1_chk9_3 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 9 236196 (.n (.n (.n klTree13_c6_324 klTree13_c6_325 klTree13_c6_326) (.n klTree13_c6_327 klTree13_c6_328 klTree13_c6_329) (.n klTree13_c6_330 klTree13_c6_331 klTree13_c6_332)) (.n (.n klTree13_c6_333 klTree13_c6_334 klTree13_c6_335) (.n klTree13_c6_336 klTree13_c6_337 klTree13_c6_338) (.n klTree13_c6_339 klTree13_c6_340 klTree13_c6_341)) (.n (.n klTree13_c6_342 klTree13_c6_343 klTree13_c6_344) (.n klTree13_c6_345 klTree13_c6_346 klTree13_c6_347) (.n klTree13_c6_348 klTree13_c6_349 klTree13_c6_350))) = true :=
  klFastCheck_node k13sub1_chk8_9 k13sub1_chk8_10 k13sub1_chk8_11
private theorem k13sub1_chk9_4 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 9 255879 (.n (.n (.n klTree13_c6_351 klTree13_c6_352 klTree13_c6_353) (.n klTree13_c6_354 klTree13_c6_355 klTree13_c6_356) (.n klTree13_c6_357 klTree13_c6_358 klTree13_c6_359)) (.n (.n klTree13_c6_360 klTree13_c6_361 klTree13_c6_362) (.n klTree13_c6_363 klTree13_c6_364 klTree13_c6_365) (.n klTree13_c6_366 klTree13_c6_367 klTree13_c6_368)) (.n (.n klTree13_c6_369 klTree13_c6_370 klTree13_c6_371) (.n klTree13_c6_372 klTree13_c6_373 klTree13_c6_374) (.n klTree13_c6_375 klTree13_c6_376 klTree13_c6_377))) = true :=
  klFastCheck_node k13sub1_chk8_12 k13sub1_chk8_13 k13sub1_chk8_14
private theorem k13sub1_chk9_5 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 9 275562 (.n (.n (.n klTree13_c6_378 klTree13_c6_379 klTree13_c6_380) (.n klTree13_c6_381 klTree13_c6_382 klTree13_c6_383) (.n klTree13_c6_384 klTree13_c6_385 klTree13_c6_386)) (.n (.n klTree13_c6_387 klTree13_c6_388 klTree13_c6_389) (.n klTree13_c6_390 klTree13_c6_391 klTree13_c6_392) (.n klTree13_c6_393 klTree13_c6_394 klTree13_c6_395)) (.n (.n klTree13_c6_396 klTree13_c6_397 klTree13_c6_398) (.n klTree13_c6_399 klTree13_c6_400 klTree13_c6_401) (.n klTree13_c6_402 klTree13_c6_403 klTree13_c6_404))) = true :=
  klFastCheck_node k13sub1_chk8_15 k13sub1_chk8_16 k13sub1_chk8_17
private theorem k13sub1_chk9_6 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 9 295245 (.n (.n (.n klTree13_c6_405 klTree13_c6_406 klTree13_c6_407) (.n klTree13_c6_408 klTree13_c6_409 klTree13_c6_410) (.n klTree13_c6_411 klTree13_c6_412 klTree13_c6_413)) (.n (.n klTree13_c6_414 klTree13_c6_415 klTree13_c6_416) (.n klTree13_c6_417 klTree13_c6_418 klTree13_c6_419) (.n klTree13_c6_420 klTree13_c6_421 klTree13_c6_422)) (.n (.n klTree13_c6_423 klTree13_c6_424 klTree13_c6_425) (.n klTree13_c6_426 klTree13_c6_427 klTree13_c6_428) (.n klTree13_c6_429 klTree13_c6_430 klTree13_c6_431))) = true :=
  klFastCheck_node k13sub1_chk8_18 k13sub1_chk8_19 k13sub1_chk8_20
private theorem k13sub1_chk9_7 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 9 314928 (.n (.n (.n klTree13_c6_432 klTree13_c6_433 klTree13_c6_434) (.n klTree13_c6_435 klTree13_c6_436 klTree13_c6_437) (.n klTree13_c6_438 klTree13_c6_439 klTree13_c6_440)) (.n (.n klTree13_c6_441 klTree13_c6_442 klTree13_c6_443) (.n klTree13_c6_444 klTree13_c6_445 klTree13_c6_446) (.n klTree13_c6_447 klTree13_c6_448 klTree13_c6_449)) (.n (.n klTree13_c6_450 klTree13_c6_451 klTree13_c6_452) (.n klTree13_c6_453 klTree13_c6_454 klTree13_c6_455) (.n klTree13_c6_456 klTree13_c6_457 klTree13_c6_458))) = true :=
  klFastCheck_node k13sub1_chk8_21 k13sub1_chk8_22 k13sub1_chk8_23
private theorem k13sub1_chk9_8 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 9 334611 (.n (.n (.n klTree13_c6_459 klTree13_c6_460 klTree13_c6_461) (.n klTree13_c6_462 klTree13_c6_463 klTree13_c6_464) (.n klTree13_c6_465 klTree13_c6_466 klTree13_c6_467)) (.n (.n klTree13_c6_468 klTree13_c6_469 klTree13_c6_470) (.n klTree13_c6_471 klTree13_c6_472 klTree13_c6_473) (.n klTree13_c6_474 klTree13_c6_475 klTree13_c6_476)) (.n (.n klTree13_c6_477 klTree13_c6_478 klTree13_c6_479) (.n klTree13_c6_480 klTree13_c6_481 klTree13_c6_482) (.n klTree13_c6_483 klTree13_c6_484 klTree13_c6_485))) = true :=
  klFastCheck_node k13sub1_chk8_24 k13sub1_chk8_25 k13sub1_chk8_26
private theorem k13sub1_chk10_0 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 10 177147 (.n (.n (.n (.n klTree13_c6_243 klTree13_c6_244 klTree13_c6_245) (.n klTree13_c6_246 klTree13_c6_247 klTree13_c6_248) (.n klTree13_c6_249 klTree13_c6_250 klTree13_c6_251)) (.n (.n klTree13_c6_252 klTree13_c6_253 klTree13_c6_254) (.n klTree13_c6_255 klTree13_c6_256 klTree13_c6_257) (.n klTree13_c6_258 klTree13_c6_259 klTree13_c6_260)) (.n (.n klTree13_c6_261 klTree13_c6_262 klTree13_c6_263) (.n klTree13_c6_264 klTree13_c6_265 klTree13_c6_266) (.n klTree13_c6_267 klTree13_c6_268 klTree13_c6_269))) (.n (.n (.n klTree13_c6_270 klTree13_c6_271 klTree13_c6_272) (.n klTree13_c6_273 klTree13_c6_274 klTree13_c6_275) (.n klTree13_c6_276 klTree13_c6_277 klTree13_c6_278)) (.n (.n klTree13_c6_279 klTree13_c6_280 klTree13_c6_281) (.n klTree13_c6_282 klTree13_c6_283 klTree13_c6_284) (.n klTree13_c6_285 klTree13_c6_286 klTree13_c6_287)) (.n (.n klTree13_c6_288 klTree13_c6_289 klTree13_c6_290) (.n klTree13_c6_291 klTree13_c6_292 klTree13_c6_293) (.n klTree13_c6_294 klTree13_c6_295 klTree13_c6_296))) (.n (.n (.n klTree13_c6_297 klTree13_c6_298 klTree13_c6_299) (.n klTree13_c6_300 klTree13_c6_301 klTree13_c6_302) (.n klTree13_c6_303 klTree13_c6_304 klTree13_c6_305)) (.n (.n klTree13_c6_306 klTree13_c6_307 klTree13_c6_308) (.n klTree13_c6_309 klTree13_c6_310 klTree13_c6_311) (.n klTree13_c6_312 klTree13_c6_313 klTree13_c6_314)) (.n (.n klTree13_c6_315 klTree13_c6_316 klTree13_c6_317) (.n klTree13_c6_318 klTree13_c6_319 klTree13_c6_320) (.n klTree13_c6_321 klTree13_c6_322 klTree13_c6_323)))) = true :=
  klFastCheck_node k13sub1_chk9_0 k13sub1_chk9_1 k13sub1_chk9_2
private theorem k13sub1_chk10_1 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 10 236196 (.n (.n (.n (.n klTree13_c6_324 klTree13_c6_325 klTree13_c6_326) (.n klTree13_c6_327 klTree13_c6_328 klTree13_c6_329) (.n klTree13_c6_330 klTree13_c6_331 klTree13_c6_332)) (.n (.n klTree13_c6_333 klTree13_c6_334 klTree13_c6_335) (.n klTree13_c6_336 klTree13_c6_337 klTree13_c6_338) (.n klTree13_c6_339 klTree13_c6_340 klTree13_c6_341)) (.n (.n klTree13_c6_342 klTree13_c6_343 klTree13_c6_344) (.n klTree13_c6_345 klTree13_c6_346 klTree13_c6_347) (.n klTree13_c6_348 klTree13_c6_349 klTree13_c6_350))) (.n (.n (.n klTree13_c6_351 klTree13_c6_352 klTree13_c6_353) (.n klTree13_c6_354 klTree13_c6_355 klTree13_c6_356) (.n klTree13_c6_357 klTree13_c6_358 klTree13_c6_359)) (.n (.n klTree13_c6_360 klTree13_c6_361 klTree13_c6_362) (.n klTree13_c6_363 klTree13_c6_364 klTree13_c6_365) (.n klTree13_c6_366 klTree13_c6_367 klTree13_c6_368)) (.n (.n klTree13_c6_369 klTree13_c6_370 klTree13_c6_371) (.n klTree13_c6_372 klTree13_c6_373 klTree13_c6_374) (.n klTree13_c6_375 klTree13_c6_376 klTree13_c6_377))) (.n (.n (.n klTree13_c6_378 klTree13_c6_379 klTree13_c6_380) (.n klTree13_c6_381 klTree13_c6_382 klTree13_c6_383) (.n klTree13_c6_384 klTree13_c6_385 klTree13_c6_386)) (.n (.n klTree13_c6_387 klTree13_c6_388 klTree13_c6_389) (.n klTree13_c6_390 klTree13_c6_391 klTree13_c6_392) (.n klTree13_c6_393 klTree13_c6_394 klTree13_c6_395)) (.n (.n klTree13_c6_396 klTree13_c6_397 klTree13_c6_398) (.n klTree13_c6_399 klTree13_c6_400 klTree13_c6_401) (.n klTree13_c6_402 klTree13_c6_403 klTree13_c6_404)))) = true :=
  klFastCheck_node k13sub1_chk9_3 k13sub1_chk9_4 k13sub1_chk9_5
private theorem k13sub1_chk10_2 : klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 10 295245 (.n (.n (.n (.n klTree13_c6_405 klTree13_c6_406 klTree13_c6_407) (.n klTree13_c6_408 klTree13_c6_409 klTree13_c6_410) (.n klTree13_c6_411 klTree13_c6_412 klTree13_c6_413)) (.n (.n klTree13_c6_414 klTree13_c6_415 klTree13_c6_416) (.n klTree13_c6_417 klTree13_c6_418 klTree13_c6_419) (.n klTree13_c6_420 klTree13_c6_421 klTree13_c6_422)) (.n (.n klTree13_c6_423 klTree13_c6_424 klTree13_c6_425) (.n klTree13_c6_426 klTree13_c6_427 klTree13_c6_428) (.n klTree13_c6_429 klTree13_c6_430 klTree13_c6_431))) (.n (.n (.n klTree13_c6_432 klTree13_c6_433 klTree13_c6_434) (.n klTree13_c6_435 klTree13_c6_436 klTree13_c6_437) (.n klTree13_c6_438 klTree13_c6_439 klTree13_c6_440)) (.n (.n klTree13_c6_441 klTree13_c6_442 klTree13_c6_443) (.n klTree13_c6_444 klTree13_c6_445 klTree13_c6_446) (.n klTree13_c6_447 klTree13_c6_448 klTree13_c6_449)) (.n (.n klTree13_c6_450 klTree13_c6_451 klTree13_c6_452) (.n klTree13_c6_453 klTree13_c6_454 klTree13_c6_455) (.n klTree13_c6_456 klTree13_c6_457 klTree13_c6_458))) (.n (.n (.n klTree13_c6_459 klTree13_c6_460 klTree13_c6_461) (.n klTree13_c6_462 klTree13_c6_463 klTree13_c6_464) (.n klTree13_c6_465 klTree13_c6_466 klTree13_c6_467)) (.n (.n klTree13_c6_468 klTree13_c6_469 klTree13_c6_470) (.n klTree13_c6_471 klTree13_c6_472 klTree13_c6_473) (.n klTree13_c6_474 klTree13_c6_475 klTree13_c6_476)) (.n (.n klTree13_c6_477 klTree13_c6_478 klTree13_c6_479) (.n klTree13_c6_480 klTree13_c6_481 klTree13_c6_482) (.n klTree13_c6_483 klTree13_c6_484 klTree13_c6_485)))) = true :=
  klFastCheck_node k13sub1_chk9_6 k13sub1_chk9_7 k13sub1_chk9_8

/-- Verified `2`-step Krasikov–Lagarias difference inequality across Subtree `1` (`i ∈ [177,147..354,293]`, `177,147` states). -/
theorem klTree13_sub1_check :
    klFastCheck 177147 531441 100000 30341 78058 141711 218043 klTree13 klWt13 12 11 11 177147 klTree13_sub1 = true :=
  klFastCheck_node k13sub1_chk10_0 k13sub1_chk10_1 k13sub1_chk10_2

end Subtree1Check

end
