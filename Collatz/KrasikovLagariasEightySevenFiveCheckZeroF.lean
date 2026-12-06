module

public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightySevenFiveTreeZero
public import Collatz.KrasikovLagariasEightySevenFiveTreeTwo

/-!
# Krasikov–Lagarias `γ = 7/8` (`0.875`) Check Shard `ZeroF`

Kernel-verified `klMinCheckSub0` leaf-inequality shard covering `4` depth-3 subtrees
(`p202`, `p210`, `p211`, `p212`; `77,464` leaves) of `klMinTree875_t0`.
-/

@[expose] public section

private theorem chk_klMinTree875_t0_c1140 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 20 klMinTree875_t0_c1140 = true := rfl

private theorem chk_klMinTree875_t0_c1141 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 749 klMinTree875_t0_c1141 = true := rfl

private theorem chk_klMinTree875_t0_c1142 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1478 klMinTree875_t0_c1142 = true := rfl

private theorem chk_klMinTree875_t0_n1143 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 20 klMinTree875_t0_n1143 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1140 chk_klMinTree875_t0_c1141 chk_klMinTree875_t0_c1142

private theorem chk_klMinTree875_t0_c1144 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 263 klMinTree875_t0_c1144 = true := rfl

private theorem chk_klMinTree875_t0_c1145 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 506 klMinTree875_t0_c1145 = true := rfl

private theorem chk_klMinTree875_t0_c1146 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1235 klMinTree875_t0_c1146 = true := rfl

private theorem chk_klMinTree875_t0_c1147 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1964 klMinTree875_t0_c1147 = true := rfl

private theorem chk_klMinTree875_t0_n1148 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 506 klMinTree875_t0_n1148 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1145 chk_klMinTree875_t0_c1146 chk_klMinTree875_t0_c1147

private theorem chk_klMinTree875_t0_n1149 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 20 klMinTree875_t0_n1149 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1143 chk_klMinTree875_t0_c1144 chk_klMinTree875_t0_n1148

private theorem chk_klMinTree875_t0_c1150 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 101 klMinTree875_t0_c1150 = true := rfl

private theorem chk_klMinTree875_t0_c1151 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 830 klMinTree875_t0_c1151 = true := rfl

private theorem chk_klMinTree875_t0_c1152 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1559 klMinTree875_t0_c1152 = true := rfl

private theorem chk_klMinTree875_t0_n1153 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 101 klMinTree875_t0_n1153 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1150 chk_klMinTree875_t0_c1151 chk_klMinTree875_t0_c1152

private theorem chk_klMinTree875_t0_c1154 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 344 klMinTree875_t0_c1154 = true := rfl

private theorem chk_klMinTree875_t0_c1155 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1073 klMinTree875_t0_c1155 = true := rfl

private theorem chk_klMinTree875_t0_c1156 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1802 klMinTree875_t0_c1156 = true := rfl

private theorem chk_klMinTree875_t0_n1157 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 344 klMinTree875_t0_n1157 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1154 chk_klMinTree875_t0_c1155 chk_klMinTree875_t0_c1156

private theorem chk_klMinTree875_t0_c1158 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 587 klMinTree875_t0_c1158 = true := rfl

private theorem chk_klMinTree875_t0_c1159 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1316 klMinTree875_t0_c1159 = true := rfl

private theorem chk_klMinTree875_t0_c1160 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 2045 klMinTree875_t0_c1160 = true := rfl

private theorem chk_klMinTree875_t0_n1161 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 587 klMinTree875_t0_n1161 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1158 chk_klMinTree875_t0_c1159 chk_klMinTree875_t0_c1160

private theorem chk_klMinTree875_t0_n1162 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 101 klMinTree875_t0_n1162 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1153 chk_klMinTree875_t0_n1157 chk_klMinTree875_t0_n1161

private theorem chk_klMinTree875_t0_c1163 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 182 klMinTree875_t0_c1163 = true := rfl

private theorem chk_klMinTree875_t0_c1164 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 911 klMinTree875_t0_c1164 = true := rfl

private theorem chk_klMinTree875_t0_c1165 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1640 klMinTree875_t0_c1165 = true := rfl

private theorem chk_klMinTree875_t0_n1166 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 182 klMinTree875_t0_n1166 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1163 chk_klMinTree875_t0_c1164 chk_klMinTree875_t0_c1165

private theorem chk_klMinTree875_t0_c1167 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 425 klMinTree875_t0_c1167 = true := rfl

private theorem chk_klMinTree875_t0_c1168 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1154 klMinTree875_t0_c1168 = true := rfl

private theorem chk_klMinTree875_t0_c1169 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1883 klMinTree875_t0_c1169 = true := rfl

private theorem chk_klMinTree875_t0_n1170 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 425 klMinTree875_t0_n1170 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1167 chk_klMinTree875_t0_c1168 chk_klMinTree875_t0_c1169

private theorem chk_klMinTree875_t0_c1171 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 668 klMinTree875_t0_c1171 = true := rfl

private theorem chk_klMinTree875_t0_c1172 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1397 klMinTree875_t0_c1172 = true := rfl

private theorem chk_klMinTree875_t0_c1173 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 2126 klMinTree875_t0_c1173 = true := rfl

private theorem chk_klMinTree875_t0_n1174 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 668 klMinTree875_t0_n1174 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1171 chk_klMinTree875_t0_c1172 chk_klMinTree875_t0_c1173

private theorem chk_klMinTree875_t0_n1175 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 182 klMinTree875_t0_n1175 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1166 chk_klMinTree875_t0_n1170 chk_klMinTree875_t0_n1174

private theorem chk_klMinTree875_t0_n1176 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 20 klMinTree875_t0_n1176 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1149 chk_klMinTree875_t0_n1162 chk_klMinTree875_t0_n1175

private theorem chk_klMinTree875_t0_c1177 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 47 klMinTree875_t0_c1177 = true := rfl

private theorem chk_klMinTree875_t0_c1178 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 290 klMinTree875_t0_c1178 = true := rfl

private theorem chk_klMinTree875_t0_c1179 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1019 klMinTree875_t0_c1179 = true := rfl

private theorem chk_klMinTree875_t0_c1180 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1748 klMinTree875_t0_c1180 = true := rfl

private theorem chk_klMinTree875_t0_n1181 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 290 klMinTree875_t0_n1181 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1178 chk_klMinTree875_t0_c1179 chk_klMinTree875_t0_c1180

private theorem chk_klMinTree875_t0_c1182 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 533 klMinTree875_t0_c1182 = true := rfl

private theorem chk_klMinTree875_t0_c1183 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1262 klMinTree875_t0_c1183 = true := rfl

private theorem chk_klMinTree875_t0_c1184 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1991 klMinTree875_t0_c1184 = true := rfl

private theorem chk_klMinTree875_t0_n1185 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 533 klMinTree875_t0_n1185 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1182 chk_klMinTree875_t0_c1183 chk_klMinTree875_t0_c1184

private theorem chk_klMinTree875_t0_n1186 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 47 klMinTree875_t0_n1186 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1177 chk_klMinTree875_t0_n1181 chk_klMinTree875_t0_n1185

private theorem chk_klMinTree875_t0_c1187 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 128 klMinTree875_t0_c1187 = true := rfl

private theorem chk_klMinTree875_t0_c1188 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 857 klMinTree875_t0_c1188 = true := rfl

private theorem chk_klMinTree875_t0_c1189 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1586 klMinTree875_t0_c1189 = true := rfl

private theorem chk_klMinTree875_t0_n1190 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 128 klMinTree875_t0_n1190 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1187 chk_klMinTree875_t0_c1188 chk_klMinTree875_t0_c1189

private theorem chk_klMinTree875_t0_c1191 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 371 klMinTree875_t0_c1191 = true := rfl

private theorem chk_klMinTree875_t0_c1192 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 614 klMinTree875_t0_c1192 = true := rfl

private theorem chk_klMinTree875_t0_c1193 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1343 klMinTree875_t0_c1193 = true := rfl

private theorem chk_klMinTree875_t0_c1194 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 2072 klMinTree875_t0_c1194 = true := rfl

private theorem chk_klMinTree875_t0_n1195 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 614 klMinTree875_t0_n1195 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1192 chk_klMinTree875_t0_c1193 chk_klMinTree875_t0_c1194

private theorem chk_klMinTree875_t0_n1196 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 128 klMinTree875_t0_n1196 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1190 chk_klMinTree875_t0_c1191 chk_klMinTree875_t0_n1195

private theorem chk_klMinTree875_t0_c1197 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 209 klMinTree875_t0_c1197 = true := rfl

private theorem chk_klMinTree875_t0_c1198 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 452 klMinTree875_t0_c1198 = true := rfl

private theorem chk_klMinTree875_t0_c1199 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1181 klMinTree875_t0_c1199 = true := rfl

private theorem chk_klMinTree875_t0_c1200 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1910 klMinTree875_t0_c1200 = true := rfl

private theorem chk_klMinTree875_t0_n1201 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 452 klMinTree875_t0_n1201 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1198 chk_klMinTree875_t0_c1199 chk_klMinTree875_t0_c1200

private theorem chk_klMinTree875_t0_c1202 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 695 klMinTree875_t0_c1202 = true := rfl

private theorem chk_klMinTree875_t0_n1203 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 209 klMinTree875_t0_n1203 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1197 chk_klMinTree875_t0_n1201 chk_klMinTree875_t0_c1202

private theorem chk_klMinTree875_t0_n1204 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 47 klMinTree875_t0_n1204 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1186 chk_klMinTree875_t0_n1196 chk_klMinTree875_t0_n1203

private theorem chk_klMinTree875_t0_c1205 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 74 klMinTree875_t0_c1205 = true := rfl

private theorem chk_klMinTree875_t0_c1206 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 803 klMinTree875_t0_c1206 = true := rfl

private theorem chk_klMinTree875_t0_c1207 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1532 klMinTree875_t0_c1207 = true := rfl

private theorem chk_klMinTree875_t0_n1208 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 74 klMinTree875_t0_n1208 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1205 chk_klMinTree875_t0_c1206 chk_klMinTree875_t0_c1207

private theorem chk_klMinTree875_t0_c1209 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 317 klMinTree875_t0_c1209 = true := rfl

private theorem chk_klMinTree875_t0_c1210 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1046 klMinTree875_t0_c1210 = true := rfl

private theorem chk_klMinTree875_t0_c1211 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1775 klMinTree875_t0_c1211 = true := rfl

private theorem chk_klMinTree875_t0_n1212 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 317 klMinTree875_t0_n1212 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1209 chk_klMinTree875_t0_c1210 chk_klMinTree875_t0_c1211

private theorem chk_klMinTree875_t0_c1213 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 560 klMinTree875_t0_c1213 = true := rfl

private theorem chk_klMinTree875_t0_c1214 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1289 klMinTree875_t0_c1214 = true := rfl

private theorem chk_klMinTree875_t0_c1215 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 2018 klMinTree875_t0_c1215 = true := rfl

private theorem chk_klMinTree875_t0_n1216 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 560 klMinTree875_t0_n1216 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1213 chk_klMinTree875_t0_c1214 chk_klMinTree875_t0_c1215

private theorem chk_klMinTree875_t0_n1217 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 74 klMinTree875_t0_n1217 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1208 chk_klMinTree875_t0_n1212 chk_klMinTree875_t0_n1216

private theorem chk_klMinTree875_t0_c1218 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 155 klMinTree875_t0_c1218 = true := rfl

private theorem chk_klMinTree875_t0_c1219 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 884 klMinTree875_t0_c1219 = true := rfl

private theorem chk_klMinTree875_t0_c1220 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1613 klMinTree875_t0_c1220 = true := rfl

private theorem chk_klMinTree875_t0_n1221 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 155 klMinTree875_t0_n1221 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1218 chk_klMinTree875_t0_c1219 chk_klMinTree875_t0_c1220

private theorem chk_klMinTree875_t0_c1222 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 398 klMinTree875_t0_c1222 = true := rfl

private theorem chk_klMinTree875_t0_c1223 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1127 klMinTree875_t0_c1223 = true := rfl

private theorem chk_klMinTree875_t0_c1224 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1856 klMinTree875_t0_c1224 = true := rfl

private theorem chk_klMinTree875_t0_n1225 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 398 klMinTree875_t0_n1225 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1222 chk_klMinTree875_t0_c1223 chk_klMinTree875_t0_c1224

private theorem chk_klMinTree875_t0_c1226 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 641 klMinTree875_t0_c1226 = true := rfl

private theorem chk_klMinTree875_t0_c1227 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1370 klMinTree875_t0_c1227 = true := rfl

private theorem chk_klMinTree875_t0_c1228 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 2099 klMinTree875_t0_c1228 = true := rfl

private theorem chk_klMinTree875_t0_n1229 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 641 klMinTree875_t0_n1229 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1226 chk_klMinTree875_t0_c1227 chk_klMinTree875_t0_c1228

private theorem chk_klMinTree875_t0_n1230 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 155 klMinTree875_t0_n1230 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1221 chk_klMinTree875_t0_n1225 chk_klMinTree875_t0_n1229

private theorem chk_klMinTree875_t0_c1231 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 236 klMinTree875_t0_c1231 = true := rfl

private theorem chk_klMinTree875_t0_c1232 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 965 klMinTree875_t0_c1232 = true := rfl

private theorem chk_klMinTree875_t0_c1233 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1694 klMinTree875_t0_c1233 = true := rfl

private theorem chk_klMinTree875_t0_n1234 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 236 klMinTree875_t0_n1234 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1231 chk_klMinTree875_t0_c1232 chk_klMinTree875_t0_c1233

private theorem chk_klMinTree875_t0_c1235 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 479 klMinTree875_t0_c1235 = true := rfl

private theorem chk_klMinTree875_t0_c1236 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1208 klMinTree875_t0_c1236 = true := rfl

private theorem chk_klMinTree875_t0_c1237 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1937 klMinTree875_t0_c1237 = true := rfl

private theorem chk_klMinTree875_t0_n1238 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 479 klMinTree875_t0_n1238 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1235 chk_klMinTree875_t0_c1236 chk_klMinTree875_t0_c1237

private theorem chk_klMinTree875_t0_c1239 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 722 klMinTree875_t0_c1239 = true := rfl

private theorem chk_klMinTree875_t0_n1240 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 236 klMinTree875_t0_n1240 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1234 chk_klMinTree875_t0_n1238 chk_klMinTree875_t0_c1239

private theorem chk_klMinTree875_t0_n1241 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 74 klMinTree875_t0_n1241 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1217 chk_klMinTree875_t0_n1230 chk_klMinTree875_t0_n1240

private theorem chk_klMinTree875_t0_p202 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 20 klMinTree875_t0_p202 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1176 chk_klMinTree875_t0_n1204 chk_klMinTree875_t0_n1241

private theorem chk_klMinTree875_t0_c1242 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 5 klMinTree875_t0_c1242 = true := rfl

private theorem chk_klMinTree875_t0_c1243 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 248 klMinTree875_t0_c1243 = true := rfl

private theorem chk_klMinTree875_t0_c1244 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 977 klMinTree875_t0_c1244 = true := rfl

private theorem chk_klMinTree875_t0_c1245 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1706 klMinTree875_t0_c1245 = true := rfl

private theorem chk_klMinTree875_t0_n1246 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 248 klMinTree875_t0_n1246 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1243 chk_klMinTree875_t0_c1244 chk_klMinTree875_t0_c1245

private theorem chk_klMinTree875_t0_c1247 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 491 klMinTree875_t0_c1247 = true := rfl

private theorem chk_klMinTree875_t0_n1248 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 5 klMinTree875_t0_n1248 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1242 chk_klMinTree875_t0_n1246 chk_klMinTree875_t0_c1247

private theorem chk_klMinTree875_t0_c1249 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 86 klMinTree875_t0_c1249 = true := rfl

private theorem chk_klMinTree875_t0_c1250 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 815 klMinTree875_t0_c1250 = true := rfl

private theorem chk_klMinTree875_t0_c1251 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1544 klMinTree875_t0_c1251 = true := rfl

private theorem chk_klMinTree875_t0_n1252 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 86 klMinTree875_t0_n1252 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1249 chk_klMinTree875_t0_c1250 chk_klMinTree875_t0_c1251

private theorem chk_klMinTree875_t0_c1253 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 329 klMinTree875_t0_c1253 = true := rfl

private theorem chk_klMinTree875_t0_c1254 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 572 klMinTree875_t0_c1254 = true := rfl

private theorem chk_klMinTree875_t0_c1255 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1301 klMinTree875_t0_c1255 = true := rfl

private theorem chk_klMinTree875_t0_c1256 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 2030 klMinTree875_t0_c1256 = true := rfl

private theorem chk_klMinTree875_t0_n1257 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 572 klMinTree875_t0_n1257 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1254 chk_klMinTree875_t0_c1255 chk_klMinTree875_t0_c1256

private theorem chk_klMinTree875_t0_n1258 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 86 klMinTree875_t0_n1258 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1252 chk_klMinTree875_t0_c1253 chk_klMinTree875_t0_n1257

private theorem chk_klMinTree875_t0_c1259 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 167 klMinTree875_t0_c1259 = true := rfl

private theorem chk_klMinTree875_t0_c1260 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 410 klMinTree875_t0_c1260 = true := rfl

private theorem chk_klMinTree875_t0_c1261 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 653 klMinTree875_t0_c1261 = true := rfl

private theorem chk_klMinTree875_t0_n1262 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 167 klMinTree875_t0_n1262 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1259 chk_klMinTree875_t0_c1260 chk_klMinTree875_t0_c1261

private theorem chk_klMinTree875_t0_n1263 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 5 klMinTree875_t0_n1263 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1248 chk_klMinTree875_t0_n1258 chk_klMinTree875_t0_n1262

private theorem chk_klMinTree875_t0_c1264 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 32 klMinTree875_t0_c1264 = true := rfl

private theorem chk_klMinTree875_t0_c1265 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 761 klMinTree875_t0_c1265 = true := rfl

private theorem chk_klMinTree875_t0_c1266 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1490 klMinTree875_t0_c1266 = true := rfl

private theorem chk_klMinTree875_t0_n1267 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 32 klMinTree875_t0_n1267 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1264 chk_klMinTree875_t0_c1265 chk_klMinTree875_t0_c1266

private theorem chk_klMinTree875_t0_c1268 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 275 klMinTree875_t0_c1268 = true := rfl

private theorem chk_klMinTree875_t0_c1269 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 518 klMinTree875_t0_c1269 = true := rfl

private theorem chk_klMinTree875_t0_c1270 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1247 klMinTree875_t0_c1270 = true := rfl

private theorem chk_klMinTree875_t0_c1271 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1976 klMinTree875_t0_c1271 = true := rfl

private theorem chk_klMinTree875_t0_n1272 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 518 klMinTree875_t0_n1272 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1269 chk_klMinTree875_t0_c1270 chk_klMinTree875_t0_c1271

private theorem chk_klMinTree875_t0_n1273 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 32 klMinTree875_t0_n1273 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1267 chk_klMinTree875_t0_c1268 chk_klMinTree875_t0_n1272

private theorem chk_klMinTree875_t0_c1274 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 113 klMinTree875_t0_c1274 = true := rfl

private theorem chk_klMinTree875_t0_c1275 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 356 klMinTree875_t0_c1275 = true := rfl

private theorem chk_klMinTree875_t0_c1276 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 599 klMinTree875_t0_c1276 = true := rfl

private theorem chk_klMinTree875_t0_n1277 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 113 klMinTree875_t0_n1277 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1274 chk_klMinTree875_t0_c1275 chk_klMinTree875_t0_c1276

private theorem chk_klMinTree875_t0_c1278 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 194 klMinTree875_t0_c1278 = true := rfl

private theorem chk_klMinTree875_t0_c1279 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 923 klMinTree875_t0_c1279 = true := rfl

private theorem chk_klMinTree875_t0_c1280 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1652 klMinTree875_t0_c1280 = true := rfl

private theorem chk_klMinTree875_t0_n1281 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 194 klMinTree875_t0_n1281 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1278 chk_klMinTree875_t0_c1279 chk_klMinTree875_t0_c1280

private theorem chk_klMinTree875_t0_c1282 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 437 klMinTree875_t0_c1282 = true := rfl

private theorem chk_klMinTree875_t0_c1283 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1166 klMinTree875_t0_c1283 = true := rfl

private theorem chk_klMinTree875_t0_c1284 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1895 klMinTree875_t0_c1284 = true := rfl

private theorem chk_klMinTree875_t0_n1285 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 437 klMinTree875_t0_n1285 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1282 chk_klMinTree875_t0_c1283 chk_klMinTree875_t0_c1284

private theorem chk_klMinTree875_t0_c1286 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 680 klMinTree875_t0_c1286 = true := rfl

private theorem chk_klMinTree875_t0_n1287 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 194 klMinTree875_t0_n1287 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1281 chk_klMinTree875_t0_n1285 chk_klMinTree875_t0_c1286

private theorem chk_klMinTree875_t0_n1288 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 32 klMinTree875_t0_n1288 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1273 chk_klMinTree875_t0_n1277 chk_klMinTree875_t0_n1287

private theorem chk_klMinTree875_t0_c1289 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 59 klMinTree875_t0_c1289 = true := rfl

private theorem chk_klMinTree875_t0_c1290 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 788 klMinTree875_t0_c1290 = true := rfl

private theorem chk_klMinTree875_t0_c1291 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1517 klMinTree875_t0_c1291 = true := rfl

private theorem chk_klMinTree875_t0_n1292 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 59 klMinTree875_t0_n1292 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1289 chk_klMinTree875_t0_c1290 chk_klMinTree875_t0_c1291

private theorem chk_klMinTree875_t0_c1293 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 302 klMinTree875_t0_c1293 = true := rfl

private theorem chk_klMinTree875_t0_c1294 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1031 klMinTree875_t0_c1294 = true := rfl

private theorem chk_klMinTree875_t0_c1295 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1760 klMinTree875_t0_c1295 = true := rfl

private theorem chk_klMinTree875_t0_n1296 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 302 klMinTree875_t0_n1296 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1293 chk_klMinTree875_t0_c1294 chk_klMinTree875_t0_c1295

private theorem chk_klMinTree875_t0_c1297 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 545 klMinTree875_t0_c1297 = true := rfl

private theorem chk_klMinTree875_t0_n1298 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 59 klMinTree875_t0_n1298 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1292 chk_klMinTree875_t0_n1296 chk_klMinTree875_t0_c1297

private theorem chk_klMinTree875_t0_c1299 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 140 klMinTree875_t0_c1299 = true := rfl

private theorem chk_klMinTree875_t0_c1300 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 869 klMinTree875_t0_c1300 = true := rfl

private theorem chk_klMinTree875_t0_c1301 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1598 klMinTree875_t0_c1301 = true := rfl

private theorem chk_klMinTree875_t0_n1302 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 140 klMinTree875_t0_n1302 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1299 chk_klMinTree875_t0_c1300 chk_klMinTree875_t0_c1301

private theorem chk_klMinTree875_t0_c1303 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 383 klMinTree875_t0_c1303 = true := rfl

private theorem chk_klMinTree875_t0_c1304 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 626 klMinTree875_t0_c1304 = true := rfl

private theorem chk_klMinTree875_t0_n1305 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 140 klMinTree875_t0_n1305 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1302 chk_klMinTree875_t0_c1303 chk_klMinTree875_t0_c1304

private theorem chk_klMinTree875_t0_c1306 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 221 klMinTree875_t0_c1306 = true := rfl

private theorem chk_klMinTree875_t0_c1307 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 464 klMinTree875_t0_c1307 = true := rfl

private theorem chk_klMinTree875_t0_c1308 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 707 klMinTree875_t0_c1308 = true := rfl

private theorem chk_klMinTree875_t0_n1309 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 221 klMinTree875_t0_n1309 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1306 chk_klMinTree875_t0_c1307 chk_klMinTree875_t0_c1308

private theorem chk_klMinTree875_t0_n1310 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 59 klMinTree875_t0_n1310 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1298 chk_klMinTree875_t0_n1305 chk_klMinTree875_t0_n1309

private theorem chk_klMinTree875_t0_p210 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 5 klMinTree875_t0_p210 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1263 chk_klMinTree875_t0_n1288 chk_klMinTree875_t0_n1310

private theorem chk_klMinTree875_t0_c1311 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 14 klMinTree875_t0_c1311 = true := rfl

private theorem chk_klMinTree875_t0_c1312 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 743 klMinTree875_t0_c1312 = true := rfl

private theorem chk_klMinTree875_t0_c1313 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1472 klMinTree875_t0_c1313 = true := rfl

private theorem chk_klMinTree875_t0_n1314 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 14 klMinTree875_t0_n1314 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1311 chk_klMinTree875_t0_c1312 chk_klMinTree875_t0_c1313

private theorem chk_klMinTree875_t0_c1315 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 257 klMinTree875_t0_c1315 = true := rfl

private theorem chk_klMinTree875_t0_c1316 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 500 klMinTree875_t0_c1316 = true := rfl

private theorem chk_klMinTree875_t0_n1317 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 14 klMinTree875_t0_n1317 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1314 chk_klMinTree875_t0_c1315 chk_klMinTree875_t0_c1316

private theorem chk_klMinTree875_t0_c1318 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 95 klMinTree875_t0_c1318 = true := rfl

private theorem chk_klMinTree875_t0_c1319 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 338 klMinTree875_t0_c1319 = true := rfl

private theorem chk_klMinTree875_t0_c1320 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 581 klMinTree875_t0_c1320 = true := rfl

private theorem chk_klMinTree875_t0_n1321 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 95 klMinTree875_t0_n1321 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1318 chk_klMinTree875_t0_c1319 chk_klMinTree875_t0_c1320

private theorem chk_klMinTree875_t0_c1322 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 176 klMinTree875_t0_c1322 = true := rfl

private theorem chk_klMinTree875_t0_c1323 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 419 klMinTree875_t0_c1323 = true := rfl

private theorem chk_klMinTree875_t0_c1324 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 662 klMinTree875_t0_c1324 = true := rfl

private theorem chk_klMinTree875_t0_n1325 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 176 klMinTree875_t0_n1325 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1322 chk_klMinTree875_t0_c1323 chk_klMinTree875_t0_c1324

private theorem chk_klMinTree875_t0_n1326 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 14 klMinTree875_t0_n1326 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1317 chk_klMinTree875_t0_n1321 chk_klMinTree875_t0_n1325

private theorem chk_klMinTree875_t0_c1327 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 41 klMinTree875_t0_c1327 = true := rfl

private theorem chk_klMinTree875_t0_c1328 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 770 klMinTree875_t0_c1328 = true := rfl

private theorem chk_klMinTree875_t0_c1329 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1499 klMinTree875_t0_c1329 = true := rfl

private theorem chk_klMinTree875_t0_n1330 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 41 klMinTree875_t0_n1330 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1327 chk_klMinTree875_t0_c1328 chk_klMinTree875_t0_c1329

private theorem chk_klMinTree875_t0_c1331 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 284 klMinTree875_t0_c1331 = true := rfl

private theorem chk_klMinTree875_t0_c1332 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1013 klMinTree875_t0_c1332 = true := rfl

private theorem chk_klMinTree875_t0_c1333 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1742 klMinTree875_t0_c1333 = true := rfl

private theorem chk_klMinTree875_t0_n1334 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 284 klMinTree875_t0_n1334 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1331 chk_klMinTree875_t0_c1332 chk_klMinTree875_t0_c1333

private theorem chk_klMinTree875_t0_c1335 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 527 klMinTree875_t0_c1335 = true := rfl

private theorem chk_klMinTree875_t0_n1336 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 41 klMinTree875_t0_n1336 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1330 chk_klMinTree875_t0_n1334 chk_klMinTree875_t0_c1335

private theorem chk_klMinTree875_t0_c1337 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 122 klMinTree875_t0_c1337 = true := rfl

private theorem chk_klMinTree875_t0_c1338 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 365 klMinTree875_t0_c1338 = true := rfl

private theorem chk_klMinTree875_t0_c1339 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 608 klMinTree875_t0_c1339 = true := rfl

private theorem chk_klMinTree875_t0_n1340 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 122 klMinTree875_t0_n1340 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1337 chk_klMinTree875_t0_c1338 chk_klMinTree875_t0_c1339

private theorem chk_klMinTree875_t0_c1341 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 203 klMinTree875_t0_c1341 = true := rfl

private theorem chk_klMinTree875_t0_c1342 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 932 klMinTree875_t0_c1342 = true := rfl

private theorem chk_klMinTree875_t0_c1343 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1661 klMinTree875_t0_c1343 = true := rfl

private theorem chk_klMinTree875_t0_n1344 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 203 klMinTree875_t0_n1344 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1341 chk_klMinTree875_t0_c1342 chk_klMinTree875_t0_c1343

private theorem chk_klMinTree875_t0_c1345 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 446 klMinTree875_t0_c1345 = true := rfl

private theorem chk_klMinTree875_t0_c1346 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 689 klMinTree875_t0_c1346 = true := rfl

private theorem chk_klMinTree875_t0_n1347 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 203 klMinTree875_t0_n1347 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1344 chk_klMinTree875_t0_c1345 chk_klMinTree875_t0_c1346

private theorem chk_klMinTree875_t0_n1348 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 41 klMinTree875_t0_n1348 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1336 chk_klMinTree875_t0_n1340 chk_klMinTree875_t0_n1347

private theorem chk_klMinTree875_t0_c1349 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 68 klMinTree875_t0_c1349 = true := rfl

private theorem chk_klMinTree875_t0_c1350 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 311 klMinTree875_t0_c1350 = true := rfl

private theorem chk_klMinTree875_t0_c1351 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 554 klMinTree875_t0_c1351 = true := rfl

private theorem chk_klMinTree875_t0_n1352 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 68 klMinTree875_t0_n1352 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1349 chk_klMinTree875_t0_c1350 chk_klMinTree875_t0_c1351

private theorem chk_klMinTree875_t0_c1353 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 149 klMinTree875_t0_c1353 = true := rfl

private theorem chk_klMinTree875_t0_c1354 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 392 klMinTree875_t0_c1354 = true := rfl

private theorem chk_klMinTree875_t0_c1355 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1121 klMinTree875_t0_c1355 = true := rfl

private theorem chk_klMinTree875_t0_c1356 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1850 klMinTree875_t0_c1356 = true := rfl

private theorem chk_klMinTree875_t0_n1357 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 392 klMinTree875_t0_n1357 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1354 chk_klMinTree875_t0_c1355 chk_klMinTree875_t0_c1356

private theorem chk_klMinTree875_t0_c1358 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 635 klMinTree875_t0_c1358 = true := rfl

private theorem chk_klMinTree875_t0_n1359 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 149 klMinTree875_t0_n1359 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1353 chk_klMinTree875_t0_n1357 chk_klMinTree875_t0_c1358

private theorem chk_klMinTree875_t0_c1360 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 230 klMinTree875_t0_c1360 = true := rfl

private theorem chk_klMinTree875_t0_c1361 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 473 klMinTree875_t0_c1361 = true := rfl

private theorem chk_klMinTree875_t0_c1362 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1202 klMinTree875_t0_c1362 = true := rfl

private theorem chk_klMinTree875_t0_c1363 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1931 klMinTree875_t0_c1363 = true := rfl

private theorem chk_klMinTree875_t0_n1364 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 473 klMinTree875_t0_n1364 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1361 chk_klMinTree875_t0_c1362 chk_klMinTree875_t0_c1363

private theorem chk_klMinTree875_t0_c1365 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 716 klMinTree875_t0_c1365 = true := rfl

private theorem chk_klMinTree875_t0_n1366 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 230 klMinTree875_t0_n1366 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1360 chk_klMinTree875_t0_n1364 chk_klMinTree875_t0_c1365

private theorem chk_klMinTree875_t0_n1367 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 68 klMinTree875_t0_n1367 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1352 chk_klMinTree875_t0_n1359 chk_klMinTree875_t0_n1366

private theorem chk_klMinTree875_t0_p211 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 14 klMinTree875_t0_p211 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1326 chk_klMinTree875_t0_n1348 chk_klMinTree875_t0_n1367

private theorem chk_klMinTree875_t0_c1368 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 23 klMinTree875_t0_c1368 = true := rfl

private theorem chk_klMinTree875_t0_c1369 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 752 klMinTree875_t0_c1369 = true := rfl

private theorem chk_klMinTree875_t0_c1370 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1481 klMinTree875_t0_c1370 = true := rfl

private theorem chk_klMinTree875_t0_n1371 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 23 klMinTree875_t0_n1371 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1368 chk_klMinTree875_t0_c1369 chk_klMinTree875_t0_c1370

private theorem chk_klMinTree875_t0_c1372 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 266 klMinTree875_t0_c1372 = true := rfl

private theorem chk_klMinTree875_t0_c1373 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 509 klMinTree875_t0_c1373 = true := rfl

private theorem chk_klMinTree875_t0_c1374 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1238 klMinTree875_t0_c1374 = true := rfl

private theorem chk_klMinTree875_t0_c1375 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1967 klMinTree875_t0_c1375 = true := rfl

private theorem chk_klMinTree875_t0_n1376 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 509 klMinTree875_t0_n1376 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1373 chk_klMinTree875_t0_c1374 chk_klMinTree875_t0_c1375

private theorem chk_klMinTree875_t0_n1377 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 23 klMinTree875_t0_n1377 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1371 chk_klMinTree875_t0_c1372 chk_klMinTree875_t0_n1376

private theorem chk_klMinTree875_t0_c1378 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 104 klMinTree875_t0_c1378 = true := rfl

private theorem chk_klMinTree875_t0_c1379 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 833 klMinTree875_t0_c1379 = true := rfl

private theorem chk_klMinTree875_t0_c1380 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1562 klMinTree875_t0_c1380 = true := rfl

private theorem chk_klMinTree875_t0_n1381 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 104 klMinTree875_t0_n1381 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1378 chk_klMinTree875_t0_c1379 chk_klMinTree875_t0_c1380

private theorem chk_klMinTree875_t0_c1382 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 347 klMinTree875_t0_c1382 = true := rfl

private theorem chk_klMinTree875_t0_c1383 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 590 klMinTree875_t0_c1383 = true := rfl

private theorem chk_klMinTree875_t0_c1384 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1319 klMinTree875_t0_c1384 = true := rfl

private theorem chk_klMinTree875_t0_c1385 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 2048 klMinTree875_t0_c1385 = true := rfl

private theorem chk_klMinTree875_t0_n1386 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 590 klMinTree875_t0_n1386 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1383 chk_klMinTree875_t0_c1384 chk_klMinTree875_t0_c1385

private theorem chk_klMinTree875_t0_n1387 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 104 klMinTree875_t0_n1387 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1381 chk_klMinTree875_t0_c1382 chk_klMinTree875_t0_n1386

private theorem chk_klMinTree875_t0_c1388 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 185 klMinTree875_t0_c1388 = true := rfl

private theorem chk_klMinTree875_t0_c1389 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 428 klMinTree875_t0_c1389 = true := rfl

private theorem chk_klMinTree875_t0_c1390 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1157 klMinTree875_t0_c1390 = true := rfl

private theorem chk_klMinTree875_t0_c1391 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1886 klMinTree875_t0_c1391 = true := rfl

private theorem chk_klMinTree875_t0_n1392 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 428 klMinTree875_t0_n1392 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1389 chk_klMinTree875_t0_c1390 chk_klMinTree875_t0_c1391

private theorem chk_klMinTree875_t0_c1393 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 671 klMinTree875_t0_c1393 = true := rfl

private theorem chk_klMinTree875_t0_n1394 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 185 klMinTree875_t0_n1394 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1388 chk_klMinTree875_t0_n1392 chk_klMinTree875_t0_c1393

private theorem chk_klMinTree875_t0_n1395 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 23 klMinTree875_t0_n1395 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1377 chk_klMinTree875_t0_n1387 chk_klMinTree875_t0_n1394

private theorem chk_klMinTree875_t0_c1396 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 50 klMinTree875_t0_c1396 = true := rfl

private theorem chk_klMinTree875_t0_c1397 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 779 klMinTree875_t0_c1397 = true := rfl

private theorem chk_klMinTree875_t0_c1398 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1508 klMinTree875_t0_c1398 = true := rfl

private theorem chk_klMinTree875_t0_n1399 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 50 klMinTree875_t0_n1399 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1396 chk_klMinTree875_t0_c1397 chk_klMinTree875_t0_c1398

private theorem chk_klMinTree875_t0_c1400 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 293 klMinTree875_t0_c1400 = true := rfl

private theorem chk_klMinTree875_t0_c1401 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1022 klMinTree875_t0_c1401 = true := rfl

private theorem chk_klMinTree875_t0_c1402 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1751 klMinTree875_t0_c1402 = true := rfl

private theorem chk_klMinTree875_t0_n1403 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 293 klMinTree875_t0_n1403 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1400 chk_klMinTree875_t0_c1401 chk_klMinTree875_t0_c1402

private theorem chk_klMinTree875_t0_c1404 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 536 klMinTree875_t0_c1404 = true := rfl

private theorem chk_klMinTree875_t0_n1405 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 50 klMinTree875_t0_n1405 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1399 chk_klMinTree875_t0_n1403 chk_klMinTree875_t0_c1404

private theorem chk_klMinTree875_t0_c1406 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 131 klMinTree875_t0_c1406 = true := rfl

private theorem chk_klMinTree875_t0_c1407 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 374 klMinTree875_t0_c1407 = true := rfl

private theorem chk_klMinTree875_t0_c1408 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1103 klMinTree875_t0_c1408 = true := rfl

private theorem chk_klMinTree875_t0_c1409 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1832 klMinTree875_t0_c1409 = true := rfl

private theorem chk_klMinTree875_t0_n1410 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 374 klMinTree875_t0_n1410 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1407 chk_klMinTree875_t0_c1408 chk_klMinTree875_t0_c1409

private theorem chk_klMinTree875_t0_c1411 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 617 klMinTree875_t0_c1411 = true := rfl

private theorem chk_klMinTree875_t0_c1412 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1346 klMinTree875_t0_c1412 = true := rfl

private theorem chk_klMinTree875_t0_c1413 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 2075 klMinTree875_t0_c1413 = true := rfl

private theorem chk_klMinTree875_t0_n1414 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 617 klMinTree875_t0_n1414 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1411 chk_klMinTree875_t0_c1412 chk_klMinTree875_t0_c1413

private theorem chk_klMinTree875_t0_n1415 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 131 klMinTree875_t0_n1415 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1406 chk_klMinTree875_t0_n1410 chk_klMinTree875_t0_n1414

private theorem chk_klMinTree875_t0_c1416 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 212 klMinTree875_t0_c1416 = true := rfl

private theorem chk_klMinTree875_t0_c1417 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 455 klMinTree875_t0_c1417 = true := rfl

private theorem chk_klMinTree875_t0_c1418 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 698 klMinTree875_t0_c1418 = true := rfl

private theorem chk_klMinTree875_t0_n1419 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 212 klMinTree875_t0_n1419 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1416 chk_klMinTree875_t0_c1417 chk_klMinTree875_t0_c1418

private theorem chk_klMinTree875_t0_n1420 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 50 klMinTree875_t0_n1420 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1405 chk_klMinTree875_t0_n1415 chk_klMinTree875_t0_n1419

private theorem chk_klMinTree875_t0_c1421 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 77 klMinTree875_t0_c1421 = true := rfl

private theorem chk_klMinTree875_t0_c1422 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 806 klMinTree875_t0_c1422 = true := rfl

private theorem chk_klMinTree875_t0_c1423 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1535 klMinTree875_t0_c1423 = true := rfl

private theorem chk_klMinTree875_t0_n1424 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 77 klMinTree875_t0_n1424 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1421 chk_klMinTree875_t0_c1422 chk_klMinTree875_t0_c1423

private theorem chk_klMinTree875_t0_c1425 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 320 klMinTree875_t0_c1425 = true := rfl

private theorem chk_klMinTree875_t0_c1426 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 563 klMinTree875_t0_c1426 = true := rfl

private theorem chk_klMinTree875_t0_c1427 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1292 klMinTree875_t0_c1427 = true := rfl

private theorem chk_klMinTree875_t0_c1428 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 2021 klMinTree875_t0_c1428 = true := rfl

private theorem chk_klMinTree875_t0_n1429 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 563 klMinTree875_t0_n1429 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1426 chk_klMinTree875_t0_c1427 chk_klMinTree875_t0_c1428

private theorem chk_klMinTree875_t0_n1430 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 77 klMinTree875_t0_n1430 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1424 chk_klMinTree875_t0_c1425 chk_klMinTree875_t0_n1429

private theorem chk_klMinTree875_t0_c1431 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 158 klMinTree875_t0_c1431 = true := rfl

private theorem chk_klMinTree875_t0_c1432 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 401 klMinTree875_t0_c1432 = true := rfl

private theorem chk_klMinTree875_t0_c1433 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 644 klMinTree875_t0_c1433 = true := rfl

private theorem chk_klMinTree875_t0_c1434 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 1373 klMinTree875_t0_c1434 = true := rfl

private theorem chk_klMinTree875_t0_c1435 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 7 2187 2102 klMinTree875_t0_c1435 = true := rfl

private theorem chk_klMinTree875_t0_n1436 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 644 klMinTree875_t0_n1436 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1433 chk_klMinTree875_t0_c1434 chk_klMinTree875_t0_c1435

private theorem chk_klMinTree875_t0_n1437 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 158 klMinTree875_t0_n1437 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1431 chk_klMinTree875_t0_c1432 chk_klMinTree875_t0_n1436

private theorem chk_klMinTree875_t0_c1438 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 239 klMinTree875_t0_c1438 = true := rfl

private theorem chk_klMinTree875_t0_c1439 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 482 klMinTree875_t0_c1439 = true := rfl

private theorem chk_klMinTree875_t0_c1440 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 6 729 725 klMinTree875_t0_c1440 = true := rfl

private theorem chk_klMinTree875_t0_n1441 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 5 243 239 klMinTree875_t0_n1441 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_c1438 chk_klMinTree875_t0_c1439 chk_klMinTree875_t0_c1440

private theorem chk_klMinTree875_t0_n1442 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 4 81 77 klMinTree875_t0_n1442 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1430 chk_klMinTree875_t0_n1437 chk_klMinTree875_t0_n1441

private theorem chk_klMinTree875_t0_p212 :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 23 klMinTree875_t0_p212 = true :=
  klMinCheckSub0_node chk_klMinTree875_t0_n1395 chk_klMinTree875_t0_n1420 chk_klMinTree875_t0_n1442

/-- Verified `klMinCheckSub0` certificate shard `ZeroF` (`77,464` leaves). -/
theorem klMinTree875_checkZeroF :
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 20 klMinTree875_t0_p202 = true ∧
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 5 klMinTree875_t0_p210 = true ∧
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 14 klMinTree875_t0_p211 = true ∧
    klMinCheckSub0 klMinTree875_t0 klMinTree875_t2 100000 29705 77716 3 27 23 klMinTree875_t0_p212 = true :=
  ⟨chk_klMinTree875_t0_p202, chk_klMinTree875_t0_p210, chk_klMinTree875_t0_p211, chk_klMinTree875_t0_p212⟩

end
