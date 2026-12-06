module

public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightySevenFiveTreeZero
public import Collatz.KrasikovLagariasEightySevenFiveTreeTwo

/-!
# Krasikov–Lagarias `γ = 7/8` (`0.875`) Check Shard `TwoF`

Kernel-verified `klMinCheckSub2` leaf-inequality shard covering `3` depth-3 subtrees
(`p200`, `p201`, `p202`; `66,127` leaves) of `klMinTree875_t2`.
-/

@[expose] public section

private theorem chk_klMinTree875_t2_c1191 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2 klMinTree875_t2_c1191 = true := rfl

private theorem chk_klMinTree875_t2_c1192 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 731 klMinTree875_t2_c1192 = true := rfl

private theorem chk_klMinTree875_t2_c1193 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1460 klMinTree875_t2_c1193 = true := rfl

private theorem chk_klMinTree875_t2_n1194 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 2 klMinTree875_t2_n1194 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1191 chk_klMinTree875_t2_c1192 chk_klMinTree875_t2_c1193

private theorem chk_klMinTree875_t2_c1195 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 245 klMinTree875_t2_c1195 = true := rfl

private theorem chk_klMinTree875_t2_c1196 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 488 klMinTree875_t2_c1196 = true := rfl

private theorem chk_klMinTree875_t2_n1197 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 2 klMinTree875_t2_n1197 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1194 chk_klMinTree875_t2_c1195 chk_klMinTree875_t2_c1196

private theorem chk_klMinTree875_t2_c1198 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 83 klMinTree875_t2_c1198 = true := rfl

private theorem chk_klMinTree875_t2_c1199 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 812 klMinTree875_t2_c1199 = true := rfl

private theorem chk_klMinTree875_t2_c1200 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1541 klMinTree875_t2_c1200 = true := rfl

private theorem chk_klMinTree875_t2_n1201 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 83 klMinTree875_t2_n1201 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1198 chk_klMinTree875_t2_c1199 chk_klMinTree875_t2_c1200

private theorem chk_klMinTree875_t2_c1202 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 326 klMinTree875_t2_c1202 = true := rfl

private theorem chk_klMinTree875_t2_c1203 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1055 klMinTree875_t2_c1203 = true := rfl

private theorem chk_klMinTree875_t2_c1204 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1784 klMinTree875_t2_c1204 = true := rfl

private theorem chk_klMinTree875_t2_n1205 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 326 klMinTree875_t2_n1205 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1202 chk_klMinTree875_t2_c1203 chk_klMinTree875_t2_c1204

private theorem chk_klMinTree875_t2_c1206 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 569 klMinTree875_t2_c1206 = true := rfl

private theorem chk_klMinTree875_t2_n1207 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 83 klMinTree875_t2_n1207 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1201 chk_klMinTree875_t2_n1205 chk_klMinTree875_t2_c1206

private theorem chk_klMinTree875_t2_c1208 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 164 klMinTree875_t2_c1208 = true := rfl

private theorem chk_klMinTree875_t2_c1209 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 893 klMinTree875_t2_c1209 = true := rfl

private theorem chk_klMinTree875_t2_c1210 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1622 klMinTree875_t2_c1210 = true := rfl

private theorem chk_klMinTree875_t2_n1211 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 164 klMinTree875_t2_n1211 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1208 chk_klMinTree875_t2_c1209 chk_klMinTree875_t2_c1210

private theorem chk_klMinTree875_t2_c1212 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 407 klMinTree875_t2_c1212 = true := rfl

private theorem chk_klMinTree875_t2_c1213 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1136 klMinTree875_t2_c1213 = true := rfl

private theorem chk_klMinTree875_t2_c1214 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1865 klMinTree875_t2_c1214 = true := rfl

private theorem chk_klMinTree875_t2_n1215 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 407 klMinTree875_t2_n1215 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1212 chk_klMinTree875_t2_c1213 chk_klMinTree875_t2_c1214

private theorem chk_klMinTree875_t2_c1216 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 650 klMinTree875_t2_c1216 = true := rfl

private theorem chk_klMinTree875_t2_n1217 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 164 klMinTree875_t2_n1217 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1211 chk_klMinTree875_t2_n1215 chk_klMinTree875_t2_c1216

private theorem chk_klMinTree875_t2_n1218 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 2 klMinTree875_t2_n1218 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1197 chk_klMinTree875_t2_n1207 chk_klMinTree875_t2_n1217

private theorem chk_klMinTree875_t2_c1219 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 29 klMinTree875_t2_c1219 = true := rfl

private theorem chk_klMinTree875_t2_c1220 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 758 klMinTree875_t2_c1220 = true := rfl

private theorem chk_klMinTree875_t2_c1221 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1487 klMinTree875_t2_c1221 = true := rfl

private theorem chk_klMinTree875_t2_n1222 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 29 klMinTree875_t2_n1222 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1219 chk_klMinTree875_t2_c1220 chk_klMinTree875_t2_c1221

private theorem chk_klMinTree875_t2_c1223 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 272 klMinTree875_t2_c1223 = true := rfl

private theorem chk_klMinTree875_t2_c1224 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 515 klMinTree875_t2_c1224 = true := rfl

private theorem chk_klMinTree875_t2_n1225 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 29 klMinTree875_t2_n1225 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1222 chk_klMinTree875_t2_c1223 chk_klMinTree875_t2_c1224

private theorem chk_klMinTree875_t2_c1226 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 110 klMinTree875_t2_c1226 = true := rfl

private theorem chk_klMinTree875_t2_c1227 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 839 klMinTree875_t2_c1227 = true := rfl

private theorem chk_klMinTree875_t2_c1228 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1568 klMinTree875_t2_c1228 = true := rfl

private theorem chk_klMinTree875_t2_n1229 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 110 klMinTree875_t2_n1229 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1226 chk_klMinTree875_t2_c1227 chk_klMinTree875_t2_c1228

private theorem chk_klMinTree875_t2_c1230 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 353 klMinTree875_t2_c1230 = true := rfl

private theorem chk_klMinTree875_t2_c1231 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 596 klMinTree875_t2_c1231 = true := rfl

private theorem chk_klMinTree875_t2_c1232 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1325 klMinTree875_t2_c1232 = true := rfl

private theorem chk_klMinTree875_t2_c1233 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2054 klMinTree875_t2_c1233 = true := rfl

private theorem chk_klMinTree875_t2_n1234 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 596 klMinTree875_t2_n1234 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1231 chk_klMinTree875_t2_c1232 chk_klMinTree875_t2_c1233

private theorem chk_klMinTree875_t2_n1235 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 110 klMinTree875_t2_n1235 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1229 chk_klMinTree875_t2_c1230 chk_klMinTree875_t2_n1234

private theorem chk_klMinTree875_t2_c1236 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 191 klMinTree875_t2_c1236 = true := rfl

private theorem chk_klMinTree875_t2_c1237 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 920 klMinTree875_t2_c1237 = true := rfl

private theorem chk_klMinTree875_t2_c1238 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1649 klMinTree875_t2_c1238 = true := rfl

private theorem chk_klMinTree875_t2_n1239 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 191 klMinTree875_t2_n1239 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1236 chk_klMinTree875_t2_c1237 chk_klMinTree875_t2_c1238

private theorem chk_klMinTree875_t2_c1240 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 434 klMinTree875_t2_c1240 = true := rfl

private theorem chk_klMinTree875_t2_c1241 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1163 klMinTree875_t2_c1241 = true := rfl

private theorem chk_klMinTree875_t2_c1242 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1892 klMinTree875_t2_c1242 = true := rfl

private theorem chk_klMinTree875_t2_n1243 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 434 klMinTree875_t2_n1243 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1240 chk_klMinTree875_t2_c1241 chk_klMinTree875_t2_c1242

private theorem chk_klMinTree875_t2_c1244 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 677 klMinTree875_t2_c1244 = true := rfl

private theorem chk_klMinTree875_t2_n1245 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 191 klMinTree875_t2_n1245 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1239 chk_klMinTree875_t2_n1243 chk_klMinTree875_t2_c1244

private theorem chk_klMinTree875_t2_n1246 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 29 klMinTree875_t2_n1246 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1225 chk_klMinTree875_t2_n1235 chk_klMinTree875_t2_n1245

private theorem chk_klMinTree875_t2_c1247 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 56 klMinTree875_t2_c1247 = true := rfl

private theorem chk_klMinTree875_t2_c1248 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 785 klMinTree875_t2_c1248 = true := rfl

private theorem chk_klMinTree875_t2_c1249 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1514 klMinTree875_t2_c1249 = true := rfl

private theorem chk_klMinTree875_t2_n1250 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 56 klMinTree875_t2_n1250 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1247 chk_klMinTree875_t2_c1248 chk_klMinTree875_t2_c1249

private theorem chk_klMinTree875_t2_c1251 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 299 klMinTree875_t2_c1251 = true := rfl

private theorem chk_klMinTree875_t2_c1252 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1028 klMinTree875_t2_c1252 = true := rfl

private theorem chk_klMinTree875_t2_c1253 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1757 klMinTree875_t2_c1253 = true := rfl

private theorem chk_klMinTree875_t2_n1254 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 299 klMinTree875_t2_n1254 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1251 chk_klMinTree875_t2_c1252 chk_klMinTree875_t2_c1253

private theorem chk_klMinTree875_t2_c1255 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 542 klMinTree875_t2_c1255 = true := rfl

private theorem chk_klMinTree875_t2_n1256 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 56 klMinTree875_t2_n1256 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1250 chk_klMinTree875_t2_n1254 chk_klMinTree875_t2_c1255

private theorem chk_klMinTree875_t2_c1257 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 137 klMinTree875_t2_c1257 = true := rfl

private theorem chk_klMinTree875_t2_c1258 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 866 klMinTree875_t2_c1258 = true := rfl

private theorem chk_klMinTree875_t2_c1259 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1595 klMinTree875_t2_c1259 = true := rfl

private theorem chk_klMinTree875_t2_n1260 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 137 klMinTree875_t2_n1260 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1257 chk_klMinTree875_t2_c1258 chk_klMinTree875_t2_c1259

private theorem chk_klMinTree875_t2_c1261 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 380 klMinTree875_t2_c1261 = true := rfl

private theorem chk_klMinTree875_t2_c1262 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 623 klMinTree875_t2_c1262 = true := rfl

private theorem chk_klMinTree875_t2_n1263 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 137 klMinTree875_t2_n1263 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1260 chk_klMinTree875_t2_c1261 chk_klMinTree875_t2_c1262

private theorem chk_klMinTree875_t2_c1264 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 218 klMinTree875_t2_c1264 = true := rfl

private theorem chk_klMinTree875_t2_c1265 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 947 klMinTree875_t2_c1265 = true := rfl

private theorem chk_klMinTree875_t2_c1266 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1676 klMinTree875_t2_c1266 = true := rfl

private theorem chk_klMinTree875_t2_n1267 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 218 klMinTree875_t2_n1267 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1264 chk_klMinTree875_t2_c1265 chk_klMinTree875_t2_c1266

private theorem chk_klMinTree875_t2_c1268 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 461 klMinTree875_t2_c1268 = true := rfl

private theorem chk_klMinTree875_t2_c1269 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1190 klMinTree875_t2_c1269 = true := rfl

private theorem chk_klMinTree875_t2_c1270 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1919 klMinTree875_t2_c1270 = true := rfl

private theorem chk_klMinTree875_t2_n1271 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 461 klMinTree875_t2_n1271 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1268 chk_klMinTree875_t2_c1269 chk_klMinTree875_t2_c1270

private theorem chk_klMinTree875_t2_c1272 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 704 klMinTree875_t2_c1272 = true := rfl

private theorem chk_klMinTree875_t2_n1273 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 218 klMinTree875_t2_n1273 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1267 chk_klMinTree875_t2_n1271 chk_klMinTree875_t2_c1272

private theorem chk_klMinTree875_t2_n1274 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 56 klMinTree875_t2_n1274 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1256 chk_klMinTree875_t2_n1263 chk_klMinTree875_t2_n1273

private theorem chk_klMinTree875_t2_p200 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 2 klMinTree875_t2_p200 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1218 chk_klMinTree875_t2_n1246 chk_klMinTree875_t2_n1274

private theorem chk_klMinTree875_t2_c1275 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 11 klMinTree875_t2_c1275 = true := rfl

private theorem chk_klMinTree875_t2_c1276 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 254 klMinTree875_t2_c1276 = true := rfl

private theorem chk_klMinTree875_t2_c1277 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 983 klMinTree875_t2_c1277 = true := rfl

private theorem chk_klMinTree875_t2_c1278 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1712 klMinTree875_t2_c1278 = true := rfl

private theorem chk_klMinTree875_t2_n1279 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 254 klMinTree875_t2_n1279 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1276 chk_klMinTree875_t2_c1277 chk_klMinTree875_t2_c1278

private theorem chk_klMinTree875_t2_c1280 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 497 klMinTree875_t2_c1280 = true := rfl

private theorem chk_klMinTree875_t2_n1281 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 11 klMinTree875_t2_n1281 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1275 chk_klMinTree875_t2_n1279 chk_klMinTree875_t2_c1280

private theorem chk_klMinTree875_t2_c1282 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 92 klMinTree875_t2_c1282 = true := rfl

private theorem chk_klMinTree875_t2_c1283 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 821 klMinTree875_t2_c1283 = true := rfl

private theorem chk_klMinTree875_t2_c1284 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1550 klMinTree875_t2_c1284 = true := rfl

private theorem chk_klMinTree875_t2_n1285 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 92 klMinTree875_t2_n1285 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1282 chk_klMinTree875_t2_c1283 chk_klMinTree875_t2_c1284

private theorem chk_klMinTree875_t2_c1286 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 335 klMinTree875_t2_c1286 = true := rfl

private theorem chk_klMinTree875_t2_c1287 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1064 klMinTree875_t2_c1287 = true := rfl

private theorem chk_klMinTree875_t2_c1288 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1793 klMinTree875_t2_c1288 = true := rfl

private theorem chk_klMinTree875_t2_n1289 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 335 klMinTree875_t2_n1289 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1286 chk_klMinTree875_t2_c1287 chk_klMinTree875_t2_c1288

private theorem chk_klMinTree875_t2_c1290 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 578 klMinTree875_t2_c1290 = true := rfl

private theorem chk_klMinTree875_t2_c1291 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1307 klMinTree875_t2_c1291 = true := rfl

private theorem chk_klMinTree875_t2_c1292 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2036 klMinTree875_t2_c1292 = true := rfl

private theorem chk_klMinTree875_t2_n1293 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 578 klMinTree875_t2_n1293 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1290 chk_klMinTree875_t2_c1291 chk_klMinTree875_t2_c1292

private theorem chk_klMinTree875_t2_n1294 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 92 klMinTree875_t2_n1294 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1285 chk_klMinTree875_t2_n1289 chk_klMinTree875_t2_n1293

private theorem chk_klMinTree875_t2_c1295 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 173 klMinTree875_t2_c1295 = true := rfl

private theorem chk_klMinTree875_t2_c1296 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 902 klMinTree875_t2_c1296 = true := rfl

private theorem chk_klMinTree875_t2_c1297 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1631 klMinTree875_t2_c1297 = true := rfl

private theorem chk_klMinTree875_t2_n1298 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 173 klMinTree875_t2_n1298 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1295 chk_klMinTree875_t2_c1296 chk_klMinTree875_t2_c1297

private theorem chk_klMinTree875_t2_c1299 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 416 klMinTree875_t2_c1299 = true := rfl

private theorem chk_klMinTree875_t2_c1300 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1145 klMinTree875_t2_c1300 = true := rfl

private theorem chk_klMinTree875_t2_c1301 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1874 klMinTree875_t2_c1301 = true := rfl

private theorem chk_klMinTree875_t2_n1302 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 416 klMinTree875_t2_n1302 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1299 chk_klMinTree875_t2_c1300 chk_klMinTree875_t2_c1301

private theorem chk_klMinTree875_t2_c1303 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 659 klMinTree875_t2_c1303 = true := rfl

private theorem chk_klMinTree875_t2_c1304 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1388 klMinTree875_t2_c1304 = true := rfl

private theorem chk_klMinTree875_t2_c1305 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2117 klMinTree875_t2_c1305 = true := rfl

private theorem chk_klMinTree875_t2_n1306 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 659 klMinTree875_t2_n1306 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1303 chk_klMinTree875_t2_c1304 chk_klMinTree875_t2_c1305

private theorem chk_klMinTree875_t2_n1307 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 173 klMinTree875_t2_n1307 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1298 chk_klMinTree875_t2_n1302 chk_klMinTree875_t2_n1306

private theorem chk_klMinTree875_t2_n1308 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 11 klMinTree875_t2_n1308 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1281 chk_klMinTree875_t2_n1294 chk_klMinTree875_t2_n1307

private theorem chk_klMinTree875_t2_c1309 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 38 klMinTree875_t2_c1309 = true := rfl

private theorem chk_klMinTree875_t2_c1310 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 767 klMinTree875_t2_c1310 = true := rfl

private theorem chk_klMinTree875_t2_c1311 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1496 klMinTree875_t2_c1311 = true := rfl

private theorem chk_klMinTree875_t2_n1312 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 38 klMinTree875_t2_n1312 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1309 chk_klMinTree875_t2_c1310 chk_klMinTree875_t2_c1311

private theorem chk_klMinTree875_t2_c1313 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 281 klMinTree875_t2_c1313 = true := rfl

private theorem chk_klMinTree875_t2_c1314 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1010 klMinTree875_t2_c1314 = true := rfl

private theorem chk_klMinTree875_t2_c1315 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1739 klMinTree875_t2_c1315 = true := rfl

private theorem chk_klMinTree875_t2_n1316 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 281 klMinTree875_t2_n1316 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1313 chk_klMinTree875_t2_c1314 chk_klMinTree875_t2_c1315

private theorem chk_klMinTree875_t2_c1317 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 524 klMinTree875_t2_c1317 = true := rfl

private theorem chk_klMinTree875_t2_c1318 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1253 klMinTree875_t2_c1318 = true := rfl

private theorem chk_klMinTree875_t2_c1319 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1982 klMinTree875_t2_c1319 = true := rfl

private theorem chk_klMinTree875_t2_n1320 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 524 klMinTree875_t2_n1320 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1317 chk_klMinTree875_t2_c1318 chk_klMinTree875_t2_c1319

private theorem chk_klMinTree875_t2_n1321 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 38 klMinTree875_t2_n1321 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1312 chk_klMinTree875_t2_n1316 chk_klMinTree875_t2_n1320

private theorem chk_klMinTree875_t2_c1322 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 119 klMinTree875_t2_c1322 = true := rfl

private theorem chk_klMinTree875_t2_c1323 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 848 klMinTree875_t2_c1323 = true := rfl

private theorem chk_klMinTree875_t2_c1324 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1577 klMinTree875_t2_c1324 = true := rfl

private theorem chk_klMinTree875_t2_n1325 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 119 klMinTree875_t2_n1325 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1322 chk_klMinTree875_t2_c1323 chk_klMinTree875_t2_c1324

private theorem chk_klMinTree875_t2_c1326 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 362 klMinTree875_t2_c1326 = true := rfl

private theorem chk_klMinTree875_t2_c1327 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1091 klMinTree875_t2_c1327 = true := rfl

private theorem chk_klMinTree875_t2_c1328 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1820 klMinTree875_t2_c1328 = true := rfl

private theorem chk_klMinTree875_t2_n1329 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 362 klMinTree875_t2_n1329 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1326 chk_klMinTree875_t2_c1327 chk_klMinTree875_t2_c1328

private theorem chk_klMinTree875_t2_c1330 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 605 klMinTree875_t2_c1330 = true := rfl

private theorem chk_klMinTree875_t2_c1331 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1334 klMinTree875_t2_c1331 = true := rfl

private theorem chk_klMinTree875_t2_c1332 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2063 klMinTree875_t2_c1332 = true := rfl

private theorem chk_klMinTree875_t2_n1333 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 605 klMinTree875_t2_n1333 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1330 chk_klMinTree875_t2_c1331 chk_klMinTree875_t2_c1332

private theorem chk_klMinTree875_t2_n1334 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 119 klMinTree875_t2_n1334 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1325 chk_klMinTree875_t2_n1329 chk_klMinTree875_t2_n1333

private theorem chk_klMinTree875_t2_c1335 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 200 klMinTree875_t2_c1335 = true := rfl

private theorem chk_klMinTree875_t2_c1336 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 929 klMinTree875_t2_c1336 = true := rfl

private theorem chk_klMinTree875_t2_c1337 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1658 klMinTree875_t2_c1337 = true := rfl

private theorem chk_klMinTree875_t2_n1338 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 200 klMinTree875_t2_n1338 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1335 chk_klMinTree875_t2_c1336 chk_klMinTree875_t2_c1337

private theorem chk_klMinTree875_t2_c1339 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 443 klMinTree875_t2_c1339 = true := rfl

private theorem chk_klMinTree875_t2_c1340 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1172 klMinTree875_t2_c1340 = true := rfl

private theorem chk_klMinTree875_t2_c1341 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1901 klMinTree875_t2_c1341 = true := rfl

private theorem chk_klMinTree875_t2_n1342 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 443 klMinTree875_t2_n1342 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1339 chk_klMinTree875_t2_c1340 chk_klMinTree875_t2_c1341

private theorem chk_klMinTree875_t2_c1343 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 686 klMinTree875_t2_c1343 = true := rfl

private theorem chk_klMinTree875_t2_c1344 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1415 klMinTree875_t2_c1344 = true := rfl

private theorem chk_klMinTree875_t2_c1345 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2144 klMinTree875_t2_c1345 = true := rfl

private theorem chk_klMinTree875_t2_n1346 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 686 klMinTree875_t2_n1346 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1343 chk_klMinTree875_t2_c1344 chk_klMinTree875_t2_c1345

private theorem chk_klMinTree875_t2_n1347 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 200 klMinTree875_t2_n1347 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1338 chk_klMinTree875_t2_n1342 chk_klMinTree875_t2_n1346

private theorem chk_klMinTree875_t2_n1348 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 38 klMinTree875_t2_n1348 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1321 chk_klMinTree875_t2_n1334 chk_klMinTree875_t2_n1347

private theorem chk_klMinTree875_t2_c1349 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 65 klMinTree875_t2_c1349 = true := rfl

private theorem chk_klMinTree875_t2_c1350 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 794 klMinTree875_t2_c1350 = true := rfl

private theorem chk_klMinTree875_t2_c1351 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1523 klMinTree875_t2_c1351 = true := rfl

private theorem chk_klMinTree875_t2_n1352 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 65 klMinTree875_t2_n1352 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1349 chk_klMinTree875_t2_c1350 chk_klMinTree875_t2_c1351

private theorem chk_klMinTree875_t2_c1353 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 308 klMinTree875_t2_c1353 = true := rfl

private theorem chk_klMinTree875_t2_c1354 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1037 klMinTree875_t2_c1354 = true := rfl

private theorem chk_klMinTree875_t2_c1355 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1766 klMinTree875_t2_c1355 = true := rfl

private theorem chk_klMinTree875_t2_n1356 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 308 klMinTree875_t2_n1356 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1353 chk_klMinTree875_t2_c1354 chk_klMinTree875_t2_c1355

private theorem chk_klMinTree875_t2_c1357 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 551 klMinTree875_t2_c1357 = true := rfl

private theorem chk_klMinTree875_t2_c1358 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1280 klMinTree875_t2_c1358 = true := rfl

private theorem chk_klMinTree875_t2_c1359 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2009 klMinTree875_t2_c1359 = true := rfl

private theorem chk_klMinTree875_t2_n1360 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 551 klMinTree875_t2_n1360 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1357 chk_klMinTree875_t2_c1358 chk_klMinTree875_t2_c1359

private theorem chk_klMinTree875_t2_n1361 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 65 klMinTree875_t2_n1361 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1352 chk_klMinTree875_t2_n1356 chk_klMinTree875_t2_n1360

private theorem chk_klMinTree875_t2_c1362 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 146 klMinTree875_t2_c1362 = true := rfl

private theorem chk_klMinTree875_t2_c1363 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 875 klMinTree875_t2_c1363 = true := rfl

private theorem chk_klMinTree875_t2_c1364 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1604 klMinTree875_t2_c1364 = true := rfl

private theorem chk_klMinTree875_t2_n1365 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 146 klMinTree875_t2_n1365 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1362 chk_klMinTree875_t2_c1363 chk_klMinTree875_t2_c1364

private theorem chk_klMinTree875_t2_c1366 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 389 klMinTree875_t2_c1366 = true := rfl

private theorem chk_klMinTree875_t2_c1367 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1118 klMinTree875_t2_c1367 = true := rfl

private theorem chk_klMinTree875_t2_c1368 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1847 klMinTree875_t2_c1368 = true := rfl

private theorem chk_klMinTree875_t2_n1369 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 389 klMinTree875_t2_n1369 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1366 chk_klMinTree875_t2_c1367 chk_klMinTree875_t2_c1368

private theorem chk_klMinTree875_t2_c1370 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 632 klMinTree875_t2_c1370 = true := rfl

private theorem chk_klMinTree875_t2_c1371 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1361 klMinTree875_t2_c1371 = true := rfl

private theorem chk_klMinTree875_t2_c1372 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2090 klMinTree875_t2_c1372 = true := rfl

private theorem chk_klMinTree875_t2_n1373 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 632 klMinTree875_t2_n1373 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1370 chk_klMinTree875_t2_c1371 chk_klMinTree875_t2_c1372

private theorem chk_klMinTree875_t2_n1374 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 146 klMinTree875_t2_n1374 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1365 chk_klMinTree875_t2_n1369 chk_klMinTree875_t2_n1373

private theorem chk_klMinTree875_t2_c1375 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 227 klMinTree875_t2_c1375 = true := rfl

private theorem chk_klMinTree875_t2_c1376 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 956 klMinTree875_t2_c1376 = true := rfl

private theorem chk_klMinTree875_t2_c1377 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1685 klMinTree875_t2_c1377 = true := rfl

private theorem chk_klMinTree875_t2_n1378 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 227 klMinTree875_t2_n1378 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1375 chk_klMinTree875_t2_c1376 chk_klMinTree875_t2_c1377

private theorem chk_klMinTree875_t2_c1379 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 470 klMinTree875_t2_c1379 = true := rfl

private theorem chk_klMinTree875_t2_c1380 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1199 klMinTree875_t2_c1380 = true := rfl

private theorem chk_klMinTree875_t2_c1381 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1928 klMinTree875_t2_c1381 = true := rfl

private theorem chk_klMinTree875_t2_n1382 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 470 klMinTree875_t2_n1382 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1379 chk_klMinTree875_t2_c1380 chk_klMinTree875_t2_c1381

private theorem chk_klMinTree875_t2_c1383 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 713 klMinTree875_t2_c1383 = true := rfl

private theorem chk_klMinTree875_t2_n1384 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 227 klMinTree875_t2_n1384 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1378 chk_klMinTree875_t2_n1382 chk_klMinTree875_t2_c1383

private theorem chk_klMinTree875_t2_n1385 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 65 klMinTree875_t2_n1385 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1361 chk_klMinTree875_t2_n1374 chk_klMinTree875_t2_n1384

private theorem chk_klMinTree875_t2_p201 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 11 klMinTree875_t2_p201 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1308 chk_klMinTree875_t2_n1348 chk_klMinTree875_t2_n1385

private theorem chk_klMinTree875_t2_c1386 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 20 klMinTree875_t2_c1386 = true := rfl

private theorem chk_klMinTree875_t2_c1387 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 749 klMinTree875_t2_c1387 = true := rfl

private theorem chk_klMinTree875_t2_c1388 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1478 klMinTree875_t2_c1388 = true := rfl

private theorem chk_klMinTree875_t2_n1389 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 20 klMinTree875_t2_n1389 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1386 chk_klMinTree875_t2_c1387 chk_klMinTree875_t2_c1388

private theorem chk_klMinTree875_t2_c1390 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 263 klMinTree875_t2_c1390 = true := rfl

private theorem chk_klMinTree875_t2_c1391 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 992 klMinTree875_t2_c1391 = true := rfl

private theorem chk_klMinTree875_t2_c1392 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1721 klMinTree875_t2_c1392 = true := rfl

private theorem chk_klMinTree875_t2_n1393 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 263 klMinTree875_t2_n1393 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1390 chk_klMinTree875_t2_c1391 chk_klMinTree875_t2_c1392

private theorem chk_klMinTree875_t2_c1394 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 506 klMinTree875_t2_c1394 = true := rfl

private theorem chk_klMinTree875_t2_c1395 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1235 klMinTree875_t2_c1395 = true := rfl

private theorem chk_klMinTree875_t2_c1396 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1964 klMinTree875_t2_c1396 = true := rfl

private theorem chk_klMinTree875_t2_n1397 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 506 klMinTree875_t2_n1397 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1394 chk_klMinTree875_t2_c1395 chk_klMinTree875_t2_c1396

private theorem chk_klMinTree875_t2_n1398 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 20 klMinTree875_t2_n1398 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1389 chk_klMinTree875_t2_n1393 chk_klMinTree875_t2_n1397

private theorem chk_klMinTree875_t2_c1399 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 101 klMinTree875_t2_c1399 = true := rfl

private theorem chk_klMinTree875_t2_c1400 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 830 klMinTree875_t2_c1400 = true := rfl

private theorem chk_klMinTree875_t2_c1401 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1559 klMinTree875_t2_c1401 = true := rfl

private theorem chk_klMinTree875_t2_n1402 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 101 klMinTree875_t2_n1402 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1399 chk_klMinTree875_t2_c1400 chk_klMinTree875_t2_c1401

private theorem chk_klMinTree875_t2_c1403 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 344 klMinTree875_t2_c1403 = true := rfl

private theorem chk_klMinTree875_t2_c1404 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1073 klMinTree875_t2_c1404 = true := rfl

private theorem chk_klMinTree875_t2_c1405 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1802 klMinTree875_t2_c1405 = true := rfl

private theorem chk_klMinTree875_t2_n1406 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 344 klMinTree875_t2_n1406 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1403 chk_klMinTree875_t2_c1404 chk_klMinTree875_t2_c1405

private theorem chk_klMinTree875_t2_c1407 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 587 klMinTree875_t2_c1407 = true := rfl

private theorem chk_klMinTree875_t2_c1408 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1316 klMinTree875_t2_c1408 = true := rfl

private theorem chk_klMinTree875_t2_c1409 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2045 klMinTree875_t2_c1409 = true := rfl

private theorem chk_klMinTree875_t2_n1410 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 587 klMinTree875_t2_n1410 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1407 chk_klMinTree875_t2_c1408 chk_klMinTree875_t2_c1409

private theorem chk_klMinTree875_t2_n1411 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 101 klMinTree875_t2_n1411 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1402 chk_klMinTree875_t2_n1406 chk_klMinTree875_t2_n1410

private theorem chk_klMinTree875_t2_c1412 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 182 klMinTree875_t2_c1412 = true := rfl

private theorem chk_klMinTree875_t2_c1413 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 911 klMinTree875_t2_c1413 = true := rfl

private theorem chk_klMinTree875_t2_c1414 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1640 klMinTree875_t2_c1414 = true := rfl

private theorem chk_klMinTree875_t2_n1415 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 182 klMinTree875_t2_n1415 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1412 chk_klMinTree875_t2_c1413 chk_klMinTree875_t2_c1414

private theorem chk_klMinTree875_t2_c1416 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 425 klMinTree875_t2_c1416 = true := rfl

private theorem chk_klMinTree875_t2_c1417 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1154 klMinTree875_t2_c1417 = true := rfl

private theorem chk_klMinTree875_t2_c1418 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1883 klMinTree875_t2_c1418 = true := rfl

private theorem chk_klMinTree875_t2_n1419 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 425 klMinTree875_t2_n1419 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1416 chk_klMinTree875_t2_c1417 chk_klMinTree875_t2_c1418

private theorem chk_klMinTree875_t2_c1420 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 668 klMinTree875_t2_c1420 = true := rfl

private theorem chk_klMinTree875_t2_c1421 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1397 klMinTree875_t2_c1421 = true := rfl

private theorem chk_klMinTree875_t2_c1422 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2126 klMinTree875_t2_c1422 = true := rfl

private theorem chk_klMinTree875_t2_n1423 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 668 klMinTree875_t2_n1423 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1420 chk_klMinTree875_t2_c1421 chk_klMinTree875_t2_c1422

private theorem chk_klMinTree875_t2_n1424 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 182 klMinTree875_t2_n1424 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1415 chk_klMinTree875_t2_n1419 chk_klMinTree875_t2_n1423

private theorem chk_klMinTree875_t2_n1425 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 20 klMinTree875_t2_n1425 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1398 chk_klMinTree875_t2_n1411 chk_klMinTree875_t2_n1424

private theorem chk_klMinTree875_t2_c1426 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 47 klMinTree875_t2_c1426 = true := rfl

private theorem chk_klMinTree875_t2_c1427 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 776 klMinTree875_t2_c1427 = true := rfl

private theorem chk_klMinTree875_t2_c1428 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1505 klMinTree875_t2_c1428 = true := rfl

private theorem chk_klMinTree875_t2_n1429 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 47 klMinTree875_t2_n1429 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1426 chk_klMinTree875_t2_c1427 chk_klMinTree875_t2_c1428

private theorem chk_klMinTree875_t2_c1430 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 290 klMinTree875_t2_c1430 = true := rfl

private theorem chk_klMinTree875_t2_c1431 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1019 klMinTree875_t2_c1431 = true := rfl

private theorem chk_klMinTree875_t2_c1432 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1748 klMinTree875_t2_c1432 = true := rfl

private theorem chk_klMinTree875_t2_n1433 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 290 klMinTree875_t2_n1433 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1430 chk_klMinTree875_t2_c1431 chk_klMinTree875_t2_c1432

private theorem chk_klMinTree875_t2_c1434 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 533 klMinTree875_t2_c1434 = true := rfl

private theorem chk_klMinTree875_t2_c1435 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1262 klMinTree875_t2_c1435 = true := rfl

private theorem chk_klMinTree875_t2_c1436 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1991 klMinTree875_t2_c1436 = true := rfl

private theorem chk_klMinTree875_t2_n1437 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 533 klMinTree875_t2_n1437 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1434 chk_klMinTree875_t2_c1435 chk_klMinTree875_t2_c1436

private theorem chk_klMinTree875_t2_n1438 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 47 klMinTree875_t2_n1438 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1429 chk_klMinTree875_t2_n1433 chk_klMinTree875_t2_n1437

private theorem chk_klMinTree875_t2_c1439 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 128 klMinTree875_t2_c1439 = true := rfl

private theorem chk_klMinTree875_t2_c1440 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 857 klMinTree875_t2_c1440 = true := rfl

private theorem chk_klMinTree875_t2_c1441 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1586 klMinTree875_t2_c1441 = true := rfl

private theorem chk_klMinTree875_t2_n1442 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 128 klMinTree875_t2_n1442 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1439 chk_klMinTree875_t2_c1440 chk_klMinTree875_t2_c1441

private theorem chk_klMinTree875_t2_c1443 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 371 klMinTree875_t2_c1443 = true := rfl

private theorem chk_klMinTree875_t2_c1444 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1100 klMinTree875_t2_c1444 = true := rfl

private theorem chk_klMinTree875_t2_c1445 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1829 klMinTree875_t2_c1445 = true := rfl

private theorem chk_klMinTree875_t2_n1446 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 371 klMinTree875_t2_n1446 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1443 chk_klMinTree875_t2_c1444 chk_klMinTree875_t2_c1445

private theorem chk_klMinTree875_t2_c1447 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 614 klMinTree875_t2_c1447 = true := rfl

private theorem chk_klMinTree875_t2_c1448 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1343 klMinTree875_t2_c1448 = true := rfl

private theorem chk_klMinTree875_t2_c1449 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2072 klMinTree875_t2_c1449 = true := rfl

private theorem chk_klMinTree875_t2_n1450 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 614 klMinTree875_t2_n1450 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1447 chk_klMinTree875_t2_c1448 chk_klMinTree875_t2_c1449

private theorem chk_klMinTree875_t2_n1451 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 128 klMinTree875_t2_n1451 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1442 chk_klMinTree875_t2_n1446 chk_klMinTree875_t2_n1450

private theorem chk_klMinTree875_t2_c1452 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 209 klMinTree875_t2_c1452 = true := rfl

private theorem chk_klMinTree875_t2_c1453 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 452 klMinTree875_t2_c1453 = true := rfl

private theorem chk_klMinTree875_t2_c1454 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1181 klMinTree875_t2_c1454 = true := rfl

private theorem chk_klMinTree875_t2_c1455 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1910 klMinTree875_t2_c1455 = true := rfl

private theorem chk_klMinTree875_t2_n1456 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 452 klMinTree875_t2_n1456 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1453 chk_klMinTree875_t2_c1454 chk_klMinTree875_t2_c1455

private theorem chk_klMinTree875_t2_c1457 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 695 klMinTree875_t2_c1457 = true := rfl

private theorem chk_klMinTree875_t2_n1458 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 209 klMinTree875_t2_n1458 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1452 chk_klMinTree875_t2_n1456 chk_klMinTree875_t2_c1457

private theorem chk_klMinTree875_t2_n1459 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 47 klMinTree875_t2_n1459 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1438 chk_klMinTree875_t2_n1451 chk_klMinTree875_t2_n1458

private theorem chk_klMinTree875_t2_c1460 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 74 klMinTree875_t2_c1460 = true := rfl

private theorem chk_klMinTree875_t2_c1461 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 803 klMinTree875_t2_c1461 = true := rfl

private theorem chk_klMinTree875_t2_c1462 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1532 klMinTree875_t2_c1462 = true := rfl

private theorem chk_klMinTree875_t2_n1463 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 74 klMinTree875_t2_n1463 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1460 chk_klMinTree875_t2_c1461 chk_klMinTree875_t2_c1462

private theorem chk_klMinTree875_t2_c1464 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 317 klMinTree875_t2_c1464 = true := rfl

private theorem chk_klMinTree875_t2_c1465 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1046 klMinTree875_t2_c1465 = true := rfl

private theorem chk_klMinTree875_t2_c1466 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1775 klMinTree875_t2_c1466 = true := rfl

private theorem chk_klMinTree875_t2_n1467 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 317 klMinTree875_t2_n1467 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1464 chk_klMinTree875_t2_c1465 chk_klMinTree875_t2_c1466

private theorem chk_klMinTree875_t2_c1468 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 560 klMinTree875_t2_c1468 = true := rfl

private theorem chk_klMinTree875_t2_c1469 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1289 klMinTree875_t2_c1469 = true := rfl

private theorem chk_klMinTree875_t2_c1470 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 2018 klMinTree875_t2_c1470 = true := rfl

private theorem chk_klMinTree875_t2_n1471 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 560 klMinTree875_t2_n1471 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1468 chk_klMinTree875_t2_c1469 chk_klMinTree875_t2_c1470

private theorem chk_klMinTree875_t2_n1472 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 74 klMinTree875_t2_n1472 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1463 chk_klMinTree875_t2_n1467 chk_klMinTree875_t2_n1471

private theorem chk_klMinTree875_t2_c1473 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 155 klMinTree875_t2_c1473 = true := rfl

private theorem chk_klMinTree875_t2_c1474 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 884 klMinTree875_t2_c1474 = true := rfl

private theorem chk_klMinTree875_t2_c1475 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1613 klMinTree875_t2_c1475 = true := rfl

private theorem chk_klMinTree875_t2_n1476 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 155 klMinTree875_t2_n1476 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1473 chk_klMinTree875_t2_c1474 chk_klMinTree875_t2_c1475

private theorem chk_klMinTree875_t2_c1477 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 398 klMinTree875_t2_c1477 = true := rfl

private theorem chk_klMinTree875_t2_c1478 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1127 klMinTree875_t2_c1478 = true := rfl

private theorem chk_klMinTree875_t2_c1479 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1856 klMinTree875_t2_c1479 = true := rfl

private theorem chk_klMinTree875_t2_n1480 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 398 klMinTree875_t2_n1480 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1477 chk_klMinTree875_t2_c1478 chk_klMinTree875_t2_c1479

private theorem chk_klMinTree875_t2_c1481 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 641 klMinTree875_t2_c1481 = true := rfl

private theorem chk_klMinTree875_t2_n1482 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 155 klMinTree875_t2_n1482 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1476 chk_klMinTree875_t2_n1480 chk_klMinTree875_t2_c1481

private theorem chk_klMinTree875_t2_c1483 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 236 klMinTree875_t2_c1483 = true := rfl

private theorem chk_klMinTree875_t2_c1484 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 965 klMinTree875_t2_c1484 = true := rfl

private theorem chk_klMinTree875_t2_c1485 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1694 klMinTree875_t2_c1485 = true := rfl

private theorem chk_klMinTree875_t2_n1486 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 236 klMinTree875_t2_n1486 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1483 chk_klMinTree875_t2_c1484 chk_klMinTree875_t2_c1485

private theorem chk_klMinTree875_t2_c1487 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 479 klMinTree875_t2_c1487 = true := rfl

private theorem chk_klMinTree875_t2_c1488 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1208 klMinTree875_t2_c1488 = true := rfl

private theorem chk_klMinTree875_t2_c1489 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 7 2187 1937 klMinTree875_t2_c1489 = true := rfl

private theorem chk_klMinTree875_t2_n1490 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 479 klMinTree875_t2_n1490 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_c1487 chk_klMinTree875_t2_c1488 chk_klMinTree875_t2_c1489

private theorem chk_klMinTree875_t2_c1491 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 6 729 722 klMinTree875_t2_c1491 = true := rfl

private theorem chk_klMinTree875_t2_n1492 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 5 243 236 klMinTree875_t2_n1492 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1486 chk_klMinTree875_t2_n1490 chk_klMinTree875_t2_c1491

private theorem chk_klMinTree875_t2_n1493 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 4 81 74 klMinTree875_t2_n1493 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1472 chk_klMinTree875_t2_n1482 chk_klMinTree875_t2_n1492

private theorem chk_klMinTree875_t2_p202 :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 20 klMinTree875_t2_p202 = true :=
  klMinCheckSub2_node chk_klMinTree875_t2_n1425 chk_klMinTree875_t2_n1459 chk_klMinTree875_t2_n1493

/-- Verified `klMinCheckSub2` certificate shard `TwoF` (`66,127` leaves). -/
theorem klMinTree875_checkTwoF :
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 2 klMinTree875_t2_p200 = true ∧
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 11 klMinTree875_t2_p201 = true ∧
    klMinCheckSub2 klMinTree875_t0 klMinTree875_t2 100000 29705 142591 3 27 20 klMinTree875_t2_p202 = true :=
  ⟨chk_klMinTree875_t2_p200, chk_klMinTree875_t2_p201, chk_klMinTree875_t2_p202⟩

end
