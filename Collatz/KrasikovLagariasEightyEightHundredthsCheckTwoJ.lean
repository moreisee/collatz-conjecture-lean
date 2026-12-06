module

public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeZero
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeTwo

/-!
# Krasikov–Lagarias `γ = 22/25 = 0.880` Check Shard `TwoJ`

Kernel-verified `klMinCheckSub2` leaf-inequality shard covering `2` depth-3 subtrees
(`p201`, `p202`; `69,284` leaves) of `klMinTree880_t2`.
-/

@[expose] public section

private theorem chk_klMinTree880_t2_b2_c126 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 11 klMinTree880_t2_b2_c126 = true := rfl

private theorem chk_klMinTree880_t2_b2_c127 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 740 klMinTree880_t2_b2_c127 = true := rfl

private theorem chk_klMinTree880_t2_b2_c128 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1469 klMinTree880_t2_b2_c128 = true := rfl

private theorem chk_klMinTree880_t2_b2_n129 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 11 klMinTree880_t2_b2_n129 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c126 chk_klMinTree880_t2_b2_c127 chk_klMinTree880_t2_b2_c128

private theorem chk_klMinTree880_t2_b2_c130 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 254 klMinTree880_t2_b2_c130 = true := rfl

private theorem chk_klMinTree880_t2_b2_c131 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 983 klMinTree880_t2_b2_c131 = true := rfl

private theorem chk_klMinTree880_t2_b2_c132 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1712 klMinTree880_t2_b2_c132 = true := rfl

private theorem chk_klMinTree880_t2_b2_n133 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 254 klMinTree880_t2_b2_n133 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c130 chk_klMinTree880_t2_b2_c131 chk_klMinTree880_t2_b2_c132

private theorem chk_klMinTree880_t2_b2_c134 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 497 klMinTree880_t2_b2_c134 = true := rfl

private theorem chk_klMinTree880_t2_b2_c135 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1226 klMinTree880_t2_b2_c135 = true := rfl

private theorem chk_klMinTree880_t2_b2_c136 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1955 klMinTree880_t2_b2_c136 = true := rfl

private theorem chk_klMinTree880_t2_b2_n137 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 497 klMinTree880_t2_b2_n137 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c134 chk_klMinTree880_t2_b2_c135 chk_klMinTree880_t2_b2_c136

private theorem chk_klMinTree880_t2_b2_n138 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 11 klMinTree880_t2_b2_n138 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n129 chk_klMinTree880_t2_b2_n133 chk_klMinTree880_t2_b2_n137

private theorem chk_klMinTree880_t2_b2_c139 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 92 klMinTree880_t2_b2_c139 = true := rfl

private theorem chk_klMinTree880_t2_b2_c140 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 821 klMinTree880_t2_b2_c140 = true := rfl

private theorem chk_klMinTree880_t2_b2_c141 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1550 klMinTree880_t2_b2_c141 = true := rfl

private theorem chk_klMinTree880_t2_b2_n142 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 92 klMinTree880_t2_b2_n142 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c139 chk_klMinTree880_t2_b2_c140 chk_klMinTree880_t2_b2_c141

private theorem chk_klMinTree880_t2_b2_c143 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 335 klMinTree880_t2_b2_c143 = true := rfl

private theorem chk_klMinTree880_t2_b2_c144 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1064 klMinTree880_t2_b2_c144 = true := rfl

private theorem chk_klMinTree880_t2_b2_c145 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1793 klMinTree880_t2_b2_c145 = true := rfl

private theorem chk_klMinTree880_t2_b2_n146 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 335 klMinTree880_t2_b2_n146 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c143 chk_klMinTree880_t2_b2_c144 chk_klMinTree880_t2_b2_c145

private theorem chk_klMinTree880_t2_b2_c147 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 578 klMinTree880_t2_b2_c147 = true := rfl

private theorem chk_klMinTree880_t2_b2_c148 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1307 klMinTree880_t2_b2_c148 = true := rfl

private theorem chk_klMinTree880_t2_b2_c149 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2036 klMinTree880_t2_b2_c149 = true := rfl

private theorem chk_klMinTree880_t2_b2_n150 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 578 klMinTree880_t2_b2_n150 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c147 chk_klMinTree880_t2_b2_c148 chk_klMinTree880_t2_b2_c149

private theorem chk_klMinTree880_t2_b2_n151 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 92 klMinTree880_t2_b2_n151 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n142 chk_klMinTree880_t2_b2_n146 chk_klMinTree880_t2_b2_n150

private theorem chk_klMinTree880_t2_b2_c152 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 173 klMinTree880_t2_b2_c152 = true := rfl

private theorem chk_klMinTree880_t2_b2_c153 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2360 klMinTree880_t2_b2_c153 = true := rfl

private theorem chk_klMinTree880_t2_b2_c154 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4547 klMinTree880_t2_b2_c154 = true := rfl

private theorem chk_klMinTree880_t2_b2_n155 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 173 klMinTree880_t2_b2_n155 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c152 chk_klMinTree880_t2_b2_c153 chk_klMinTree880_t2_b2_c154

private theorem chk_klMinTree880_t2_b2_c156 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 902 klMinTree880_t2_b2_c156 = true := rfl

private theorem chk_klMinTree880_t2_b2_c157 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3089 klMinTree880_t2_b2_c157 = true := rfl

private theorem chk_klMinTree880_t2_b2_c158 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5276 klMinTree880_t2_b2_c158 = true := rfl

private theorem chk_klMinTree880_t2_b2_n159 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 902 klMinTree880_t2_b2_n159 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c156 chk_klMinTree880_t2_b2_c157 chk_klMinTree880_t2_b2_c158

private theorem chk_klMinTree880_t2_b2_c160 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1631 klMinTree880_t2_b2_c160 = true := rfl

private theorem chk_klMinTree880_t2_b2_n161 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 173 klMinTree880_t2_b2_n161 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n155 chk_klMinTree880_t2_b2_n159 chk_klMinTree880_t2_b2_c160

private theorem chk_klMinTree880_t2_b2_c162 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 416 klMinTree880_t2_b2_c162 = true := rfl

private theorem chk_klMinTree880_t2_b2_c163 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1145 klMinTree880_t2_b2_c163 = true := rfl

private theorem chk_klMinTree880_t2_b2_c164 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1874 klMinTree880_t2_b2_c164 = true := rfl

private theorem chk_klMinTree880_t2_b2_n165 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 416 klMinTree880_t2_b2_n165 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c162 chk_klMinTree880_t2_b2_c163 chk_klMinTree880_t2_b2_c164

private theorem chk_klMinTree880_t2_b2_c166 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 659 klMinTree880_t2_b2_c166 = true := rfl

private theorem chk_klMinTree880_t2_b2_c167 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1388 klMinTree880_t2_b2_c167 = true := rfl

private theorem chk_klMinTree880_t2_b2_c168 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2117 klMinTree880_t2_b2_c168 = true := rfl

private theorem chk_klMinTree880_t2_b2_n169 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 659 klMinTree880_t2_b2_n169 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c166 chk_klMinTree880_t2_b2_c167 chk_klMinTree880_t2_b2_c168

private theorem chk_klMinTree880_t2_b2_n170 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 173 klMinTree880_t2_b2_n170 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n161 chk_klMinTree880_t2_b2_n165 chk_klMinTree880_t2_b2_n169

private theorem chk_klMinTree880_t2_b2_n171 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 11 klMinTree880_t2_b2_n171 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n138 chk_klMinTree880_t2_b2_n151 chk_klMinTree880_t2_b2_n170

private theorem chk_klMinTree880_t2_b2_c172 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 38 klMinTree880_t2_b2_c172 = true := rfl

private theorem chk_klMinTree880_t2_b2_c173 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 767 klMinTree880_t2_b2_c173 = true := rfl

private theorem chk_klMinTree880_t2_b2_c174 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2954 klMinTree880_t2_b2_c174 = true := rfl

private theorem chk_klMinTree880_t2_b2_c175 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5141 klMinTree880_t2_b2_c175 = true := rfl

private theorem chk_klMinTree880_t2_b2_n176 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 767 klMinTree880_t2_b2_n176 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c173 chk_klMinTree880_t2_b2_c174 chk_klMinTree880_t2_b2_c175

private theorem chk_klMinTree880_t2_b2_c177 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1496 klMinTree880_t2_b2_c177 = true := rfl

private theorem chk_klMinTree880_t2_b2_n178 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 38 klMinTree880_t2_b2_n178 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c172 chk_klMinTree880_t2_b2_n176 chk_klMinTree880_t2_b2_c177

private theorem chk_klMinTree880_t2_b2_c179 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 281 klMinTree880_t2_b2_c179 = true := rfl

private theorem chk_klMinTree880_t2_b2_c180 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1010 klMinTree880_t2_b2_c180 = true := rfl

private theorem chk_klMinTree880_t2_b2_c181 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3197 klMinTree880_t2_b2_c181 = true := rfl

private theorem chk_klMinTree880_t2_b2_c182 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5384 klMinTree880_t2_b2_c182 = true := rfl

private theorem chk_klMinTree880_t2_b2_n183 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1010 klMinTree880_t2_b2_n183 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c180 chk_klMinTree880_t2_b2_c181 chk_klMinTree880_t2_b2_c182

private theorem chk_klMinTree880_t2_b2_c184 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1739 klMinTree880_t2_b2_c184 = true := rfl

private theorem chk_klMinTree880_t2_b2_n185 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 281 klMinTree880_t2_b2_n185 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c179 chk_klMinTree880_t2_b2_n183 chk_klMinTree880_t2_b2_c184

private theorem chk_klMinTree880_t2_b2_c186 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 524 klMinTree880_t2_b2_c186 = true := rfl

private theorem chk_klMinTree880_t2_b2_c187 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1253 klMinTree880_t2_b2_c187 = true := rfl

private theorem chk_klMinTree880_t2_b2_c188 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1982 klMinTree880_t2_b2_c188 = true := rfl

private theorem chk_klMinTree880_t2_b2_n189 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 524 klMinTree880_t2_b2_n189 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c186 chk_klMinTree880_t2_b2_c187 chk_klMinTree880_t2_b2_c188

private theorem chk_klMinTree880_t2_b2_n190 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 38 klMinTree880_t2_b2_n190 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n178 chk_klMinTree880_t2_b2_n185 chk_klMinTree880_t2_b2_n189

private theorem chk_klMinTree880_t2_b2_c191 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 119 klMinTree880_t2_b2_c191 = true := rfl

private theorem chk_klMinTree880_t2_b2_c192 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 848 klMinTree880_t2_b2_c192 = true := rfl

private theorem chk_klMinTree880_t2_b2_c193 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1577 klMinTree880_t2_b2_c193 = true := rfl

private theorem chk_klMinTree880_t2_b2_n194 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 119 klMinTree880_t2_b2_n194 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c191 chk_klMinTree880_t2_b2_c192 chk_klMinTree880_t2_b2_c193

private theorem chk_klMinTree880_t2_b2_c195 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 362 klMinTree880_t2_b2_c195 = true := rfl

private theorem chk_klMinTree880_t2_b2_c196 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2549 klMinTree880_t2_b2_c196 = true := rfl

private theorem chk_klMinTree880_t2_b2_c197 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4736 klMinTree880_t2_b2_c197 = true := rfl

private theorem chk_klMinTree880_t2_b2_n198 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 362 klMinTree880_t2_b2_n198 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c195 chk_klMinTree880_t2_b2_c196 chk_klMinTree880_t2_b2_c197

private theorem chk_klMinTree880_t2_b2_c199 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1091 klMinTree880_t2_b2_c199 = true := rfl

private theorem chk_klMinTree880_t2_b2_c200 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1820 klMinTree880_t2_b2_c200 = true := rfl

private theorem chk_klMinTree880_t2_b2_n201 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 362 klMinTree880_t2_b2_n201 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n198 chk_klMinTree880_t2_b2_c199 chk_klMinTree880_t2_b2_c200

private theorem chk_klMinTree880_t2_b2_c202 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 605 klMinTree880_t2_b2_c202 = true := rfl

private theorem chk_klMinTree880_t2_b2_c203 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2792 klMinTree880_t2_b2_c203 = true := rfl

private theorem chk_klMinTree880_t2_b2_c204 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4979 klMinTree880_t2_b2_c204 = true := rfl

private theorem chk_klMinTree880_t2_b2_n205 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 605 klMinTree880_t2_b2_n205 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c202 chk_klMinTree880_t2_b2_c203 chk_klMinTree880_t2_b2_c204

private theorem chk_klMinTree880_t2_b2_c206 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1334 klMinTree880_t2_b2_c206 = true := rfl

private theorem chk_klMinTree880_t2_b2_c207 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2063 klMinTree880_t2_b2_c207 = true := rfl

private theorem chk_klMinTree880_t2_b2_n208 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 605 klMinTree880_t2_b2_n208 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n205 chk_klMinTree880_t2_b2_c206 chk_klMinTree880_t2_b2_c207

private theorem chk_klMinTree880_t2_b2_n209 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 119 klMinTree880_t2_b2_n209 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n194 chk_klMinTree880_t2_b2_n201 chk_klMinTree880_t2_b2_n208

private theorem chk_klMinTree880_t2_b2_c210 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 200 klMinTree880_t2_b2_c210 = true := rfl

private theorem chk_klMinTree880_t2_b2_c211 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 929 klMinTree880_t2_b2_c211 = true := rfl

private theorem chk_klMinTree880_t2_b2_c212 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1658 klMinTree880_t2_b2_c212 = true := rfl

private theorem chk_klMinTree880_t2_b2_n213 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 200 klMinTree880_t2_b2_n213 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c210 chk_klMinTree880_t2_b2_c211 chk_klMinTree880_t2_b2_c212

private theorem chk_klMinTree880_t2_b2_c214 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 443 klMinTree880_t2_b2_c214 = true := rfl

private theorem chk_klMinTree880_t2_b2_c215 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1172 klMinTree880_t2_b2_c215 = true := rfl

private theorem chk_klMinTree880_t2_b2_c216 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1901 klMinTree880_t2_b2_c216 = true := rfl

private theorem chk_klMinTree880_t2_b2_n217 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 443 klMinTree880_t2_b2_n217 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c214 chk_klMinTree880_t2_b2_c215 chk_klMinTree880_t2_b2_c216

private theorem chk_klMinTree880_t2_b2_c218 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 686 klMinTree880_t2_b2_c218 = true := rfl

private theorem chk_klMinTree880_t2_b2_c219 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1415 klMinTree880_t2_b2_c219 = true := rfl

private theorem chk_klMinTree880_t2_b2_c220 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2144 klMinTree880_t2_b2_c220 = true := rfl

private theorem chk_klMinTree880_t2_b2_n221 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 686 klMinTree880_t2_b2_n221 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c218 chk_klMinTree880_t2_b2_c219 chk_klMinTree880_t2_b2_c220

private theorem chk_klMinTree880_t2_b2_n222 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 200 klMinTree880_t2_b2_n222 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n213 chk_klMinTree880_t2_b2_n217 chk_klMinTree880_t2_b2_n221

private theorem chk_klMinTree880_t2_b2_n223 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 38 klMinTree880_t2_b2_n223 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n190 chk_klMinTree880_t2_b2_n209 chk_klMinTree880_t2_b2_n222

private theorem chk_klMinTree880_t2_b2_c224 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 65 klMinTree880_t2_b2_c224 = true := rfl

private theorem chk_klMinTree880_t2_b2_c225 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2252 klMinTree880_t2_b2_c225 = true := rfl

private theorem chk_klMinTree880_t2_b2_c226 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4439 klMinTree880_t2_b2_c226 = true := rfl

private theorem chk_klMinTree880_t2_b2_n227 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 65 klMinTree880_t2_b2_n227 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c224 chk_klMinTree880_t2_b2_c225 chk_klMinTree880_t2_b2_c226

private theorem chk_klMinTree880_t2_b2_c228 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 794 klMinTree880_t2_b2_c228 = true := rfl

private theorem chk_klMinTree880_t2_b2_c229 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1523 klMinTree880_t2_b2_c229 = true := rfl

private theorem chk_klMinTree880_t2_b2_n230 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 65 klMinTree880_t2_b2_n230 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n227 chk_klMinTree880_t2_b2_c228 chk_klMinTree880_t2_b2_c229

private theorem chk_klMinTree880_t2_b2_c231 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 308 klMinTree880_t2_b2_c231 = true := rfl

private theorem chk_klMinTree880_t2_b2_c232 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1037 klMinTree880_t2_b2_c232 = true := rfl

private theorem chk_klMinTree880_t2_b2_c233 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1766 klMinTree880_t2_b2_c233 = true := rfl

private theorem chk_klMinTree880_t2_b2_n234 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 308 klMinTree880_t2_b2_n234 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c231 chk_klMinTree880_t2_b2_c232 chk_klMinTree880_t2_b2_c233

private theorem chk_klMinTree880_t2_b2_c235 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 551 klMinTree880_t2_b2_c235 = true := rfl

private theorem chk_klMinTree880_t2_b2_c236 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1280 klMinTree880_t2_b2_c236 = true := rfl

private theorem chk_klMinTree880_t2_b2_c237 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2009 klMinTree880_t2_b2_c237 = true := rfl

private theorem chk_klMinTree880_t2_b2_n238 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 551 klMinTree880_t2_b2_n238 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c235 chk_klMinTree880_t2_b2_c236 chk_klMinTree880_t2_b2_c237

private theorem chk_klMinTree880_t2_b2_n239 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 65 klMinTree880_t2_b2_n239 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n230 chk_klMinTree880_t2_b2_n234 chk_klMinTree880_t2_b2_n238

private theorem chk_klMinTree880_t2_b2_c240 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 146 klMinTree880_t2_b2_c240 = true := rfl

private theorem chk_klMinTree880_t2_b2_c241 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2333 klMinTree880_t2_b2_c241 = true := rfl

private theorem chk_klMinTree880_t2_b2_c242 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4520 klMinTree880_t2_b2_c242 = true := rfl

private theorem chk_klMinTree880_t2_b2_n243 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 146 klMinTree880_t2_b2_n243 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c240 chk_klMinTree880_t2_b2_c241 chk_klMinTree880_t2_b2_c242

private theorem chk_klMinTree880_t2_b2_c244 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 875 klMinTree880_t2_b2_c244 = true := rfl

private theorem chk_klMinTree880_t2_b2_c245 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1604 klMinTree880_t2_b2_c245 = true := rfl

private theorem chk_klMinTree880_t2_b2_n246 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 146 klMinTree880_t2_b2_n246 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n243 chk_klMinTree880_t2_b2_c244 chk_klMinTree880_t2_b2_c245

private theorem chk_klMinTree880_t2_b2_c247 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 389 klMinTree880_t2_b2_c247 = true := rfl

private theorem chk_klMinTree880_t2_b2_c248 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2576 klMinTree880_t2_b2_c248 = true := rfl

private theorem chk_klMinTree880_t2_b2_c249 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4763 klMinTree880_t2_b2_c249 = true := rfl

private theorem chk_klMinTree880_t2_b2_n250 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 389 klMinTree880_t2_b2_n250 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c247 chk_klMinTree880_t2_b2_c248 chk_klMinTree880_t2_b2_c249

private theorem chk_klMinTree880_t2_b2_c251 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1118 klMinTree880_t2_b2_c251 = true := rfl

private theorem chk_klMinTree880_t2_b2_c252 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1847 klMinTree880_t2_b2_c252 = true := rfl

private theorem chk_klMinTree880_t2_b2_n253 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 389 klMinTree880_t2_b2_n253 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n250 chk_klMinTree880_t2_b2_c251 chk_klMinTree880_t2_b2_c252

private theorem chk_klMinTree880_t2_b2_c254 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 632 klMinTree880_t2_b2_c254 = true := rfl

private theorem chk_klMinTree880_t2_b2_c255 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1361 klMinTree880_t2_b2_c255 = true := rfl

private theorem chk_klMinTree880_t2_b2_c256 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2090 klMinTree880_t2_b2_c256 = true := rfl

private theorem chk_klMinTree880_t2_b2_n257 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 632 klMinTree880_t2_b2_n257 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c254 chk_klMinTree880_t2_b2_c255 chk_klMinTree880_t2_b2_c256

private theorem chk_klMinTree880_t2_b2_n258 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 146 klMinTree880_t2_b2_n258 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n246 chk_klMinTree880_t2_b2_n253 chk_klMinTree880_t2_b2_n257

private theorem chk_klMinTree880_t2_b2_c259 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 227 klMinTree880_t2_b2_c259 = true := rfl

private theorem chk_klMinTree880_t2_b2_c260 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2414 klMinTree880_t2_b2_c260 = true := rfl

private theorem chk_klMinTree880_t2_b2_c261 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4601 klMinTree880_t2_b2_c261 = true := rfl

private theorem chk_klMinTree880_t2_b2_n262 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 227 klMinTree880_t2_b2_n262 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c259 chk_klMinTree880_t2_b2_c260 chk_klMinTree880_t2_b2_c261

private theorem chk_klMinTree880_t2_b2_c263 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 956 klMinTree880_t2_b2_c263 = true := rfl

private theorem chk_klMinTree880_t2_b2_c264 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1685 klMinTree880_t2_b2_c264 = true := rfl

private theorem chk_klMinTree880_t2_b2_n265 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 227 klMinTree880_t2_b2_n265 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n262 chk_klMinTree880_t2_b2_c263 chk_klMinTree880_t2_b2_c264

private theorem chk_klMinTree880_t2_b2_c266 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 470 klMinTree880_t2_b2_c266 = true := rfl

private theorem chk_klMinTree880_t2_b2_c267 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1199 klMinTree880_t2_b2_c267 = true := rfl

private theorem chk_klMinTree880_t2_b2_c268 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3386 klMinTree880_t2_b2_c268 = true := rfl

private theorem chk_klMinTree880_t2_b2_c269 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5573 klMinTree880_t2_b2_c269 = true := rfl

private theorem chk_klMinTree880_t2_b2_n270 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1199 klMinTree880_t2_b2_n270 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c267 chk_klMinTree880_t2_b2_c268 chk_klMinTree880_t2_b2_c269

private theorem chk_klMinTree880_t2_b2_c271 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1928 klMinTree880_t2_b2_c271 = true := rfl

private theorem chk_klMinTree880_t2_b2_n272 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 470 klMinTree880_t2_b2_n272 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c266 chk_klMinTree880_t2_b2_n270 chk_klMinTree880_t2_b2_c271

private theorem chk_klMinTree880_t2_b2_c273 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 713 klMinTree880_t2_b2_c273 = true := rfl

private theorem chk_klMinTree880_t2_b2_c274 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1442 klMinTree880_t2_b2_c274 = true := rfl

private theorem chk_klMinTree880_t2_b2_c275 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2171 klMinTree880_t2_b2_c275 = true := rfl

private theorem chk_klMinTree880_t2_b2_n276 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 713 klMinTree880_t2_b2_n276 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c273 chk_klMinTree880_t2_b2_c274 chk_klMinTree880_t2_b2_c275

private theorem chk_klMinTree880_t2_b2_n277 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 227 klMinTree880_t2_b2_n277 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n265 chk_klMinTree880_t2_b2_n272 chk_klMinTree880_t2_b2_n276

private theorem chk_klMinTree880_t2_b2_n278 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 65 klMinTree880_t2_b2_n278 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n239 chk_klMinTree880_t2_b2_n258 chk_klMinTree880_t2_b2_n277

private theorem chk_klMinTree880_t2_p201 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 11 klMinTree880_t2_p201 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n171 chk_klMinTree880_t2_b2_n223 chk_klMinTree880_t2_b2_n278

private theorem chk_klMinTree880_t2_b2_c279 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 20 klMinTree880_t2_b2_c279 = true := rfl

private theorem chk_klMinTree880_t2_b2_c280 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 749 klMinTree880_t2_b2_c280 = true := rfl

private theorem chk_klMinTree880_t2_b2_c281 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1478 klMinTree880_t2_b2_c281 = true := rfl

private theorem chk_klMinTree880_t2_b2_n282 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 20 klMinTree880_t2_b2_n282 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c279 chk_klMinTree880_t2_b2_c280 chk_klMinTree880_t2_b2_c281

private theorem chk_klMinTree880_t2_b2_c283 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 263 klMinTree880_t2_b2_c283 = true := rfl

private theorem chk_klMinTree880_t2_b2_c284 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2450 klMinTree880_t2_b2_c284 = true := rfl

private theorem chk_klMinTree880_t2_b2_c285 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4637 klMinTree880_t2_b2_c285 = true := rfl

private theorem chk_klMinTree880_t2_b2_n286 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 263 klMinTree880_t2_b2_n286 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c283 chk_klMinTree880_t2_b2_c284 chk_klMinTree880_t2_b2_c285

private theorem chk_klMinTree880_t2_b2_c287 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 992 klMinTree880_t2_b2_c287 = true := rfl

private theorem chk_klMinTree880_t2_b2_c288 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1721 klMinTree880_t2_b2_c288 = true := rfl

private theorem chk_klMinTree880_t2_b2_n289 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 263 klMinTree880_t2_b2_n289 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n286 chk_klMinTree880_t2_b2_c287 chk_klMinTree880_t2_b2_c288

private theorem chk_klMinTree880_t2_b2_c290 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 506 klMinTree880_t2_b2_c290 = true := rfl

private theorem chk_klMinTree880_t2_b2_c291 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2693 klMinTree880_t2_b2_c291 = true := rfl

private theorem chk_klMinTree880_t2_b2_c292 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4880 klMinTree880_t2_b2_c292 = true := rfl

private theorem chk_klMinTree880_t2_b2_n293 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 506 klMinTree880_t2_b2_n293 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c290 chk_klMinTree880_t2_b2_c291 chk_klMinTree880_t2_b2_c292

private theorem chk_klMinTree880_t2_b2_c294 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1235 klMinTree880_t2_b2_c294 = true := rfl

private theorem chk_klMinTree880_t2_b2_c295 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1964 klMinTree880_t2_b2_c295 = true := rfl

private theorem chk_klMinTree880_t2_b2_n296 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 506 klMinTree880_t2_b2_n296 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n293 chk_klMinTree880_t2_b2_c294 chk_klMinTree880_t2_b2_c295

private theorem chk_klMinTree880_t2_b2_n297 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 20 klMinTree880_t2_b2_n297 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n282 chk_klMinTree880_t2_b2_n289 chk_klMinTree880_t2_b2_n296

private theorem chk_klMinTree880_t2_b2_c298 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 101 klMinTree880_t2_b2_c298 = true := rfl

private theorem chk_klMinTree880_t2_b2_c299 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 830 klMinTree880_t2_b2_c299 = true := rfl

private theorem chk_klMinTree880_t2_b2_c300 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1559 klMinTree880_t2_b2_c300 = true := rfl

private theorem chk_klMinTree880_t2_b2_n301 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 101 klMinTree880_t2_b2_n301 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c298 chk_klMinTree880_t2_b2_c299 chk_klMinTree880_t2_b2_c300

private theorem chk_klMinTree880_t2_b2_c302 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 344 klMinTree880_t2_b2_c302 = true := rfl

private theorem chk_klMinTree880_t2_b2_c303 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2531 klMinTree880_t2_b2_c303 = true := rfl

private theorem chk_klMinTree880_t2_b2_c304 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4718 klMinTree880_t2_b2_c304 = true := rfl

private theorem chk_klMinTree880_t2_b2_n305 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 344 klMinTree880_t2_b2_n305 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c302 chk_klMinTree880_t2_b2_c303 chk_klMinTree880_t2_b2_c304

private theorem chk_klMinTree880_t2_b2_c306 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1073 klMinTree880_t2_b2_c306 = true := rfl

private theorem chk_klMinTree880_t2_b2_c307 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1802 klMinTree880_t2_b2_c307 = true := rfl

private theorem chk_klMinTree880_t2_b2_n308 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 344 klMinTree880_t2_b2_n308 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n305 chk_klMinTree880_t2_b2_c306 chk_klMinTree880_t2_b2_c307

private theorem chk_klMinTree880_t2_b2_c309 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 587 klMinTree880_t2_b2_c309 = true := rfl

private theorem chk_klMinTree880_t2_b2_c310 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1316 klMinTree880_t2_b2_c310 = true := rfl

private theorem chk_klMinTree880_t2_b2_c311 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2045 klMinTree880_t2_b2_c311 = true := rfl

private theorem chk_klMinTree880_t2_b2_n312 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 587 klMinTree880_t2_b2_n312 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c309 chk_klMinTree880_t2_b2_c310 chk_klMinTree880_t2_b2_c311

private theorem chk_klMinTree880_t2_b2_n313 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 101 klMinTree880_t2_b2_n313 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n301 chk_klMinTree880_t2_b2_n308 chk_klMinTree880_t2_b2_n312

private theorem chk_klMinTree880_t2_b2_c314 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 182 klMinTree880_t2_b2_c314 = true := rfl

private theorem chk_klMinTree880_t2_b2_c315 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 911 klMinTree880_t2_b2_c315 = true := rfl

private theorem chk_klMinTree880_t2_b2_c316 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1640 klMinTree880_t2_b2_c316 = true := rfl

private theorem chk_klMinTree880_t2_b2_n317 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 182 klMinTree880_t2_b2_n317 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c314 chk_klMinTree880_t2_b2_c315 chk_klMinTree880_t2_b2_c316

private theorem chk_klMinTree880_t2_b2_c318 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 425 klMinTree880_t2_b2_c318 = true := rfl

private theorem chk_klMinTree880_t2_b2_c319 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1154 klMinTree880_t2_b2_c319 = true := rfl

private theorem chk_klMinTree880_t2_b2_c320 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1883 klMinTree880_t2_b2_c320 = true := rfl

private theorem chk_klMinTree880_t2_b2_n321 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 425 klMinTree880_t2_b2_n321 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c318 chk_klMinTree880_t2_b2_c319 chk_klMinTree880_t2_b2_c320

private theorem chk_klMinTree880_t2_b2_c322 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 668 klMinTree880_t2_b2_c322 = true := rfl

private theorem chk_klMinTree880_t2_b2_c323 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1397 klMinTree880_t2_b2_c323 = true := rfl

private theorem chk_klMinTree880_t2_b2_c324 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3584 klMinTree880_t2_b2_c324 = true := rfl

private theorem chk_klMinTree880_t2_b2_c325 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5771 klMinTree880_t2_b2_c325 = true := rfl

private theorem chk_klMinTree880_t2_b2_n326 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1397 klMinTree880_t2_b2_n326 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c323 chk_klMinTree880_t2_b2_c324 chk_klMinTree880_t2_b2_c325

private theorem chk_klMinTree880_t2_b2_c327 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2126 klMinTree880_t2_b2_c327 = true := rfl

private theorem chk_klMinTree880_t2_b2_n328 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 668 klMinTree880_t2_b2_n328 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c322 chk_klMinTree880_t2_b2_n326 chk_klMinTree880_t2_b2_c327

private theorem chk_klMinTree880_t2_b2_n329 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 182 klMinTree880_t2_b2_n329 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n317 chk_klMinTree880_t2_b2_n321 chk_klMinTree880_t2_b2_n328

private theorem chk_klMinTree880_t2_b2_n330 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 20 klMinTree880_t2_b2_n330 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n297 chk_klMinTree880_t2_b2_n313 chk_klMinTree880_t2_b2_n329

private theorem chk_klMinTree880_t2_b2_c331 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 47 klMinTree880_t2_b2_c331 = true := rfl

private theorem chk_klMinTree880_t2_b2_c332 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 776 klMinTree880_t2_b2_c332 = true := rfl

private theorem chk_klMinTree880_t2_b2_c333 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1505 klMinTree880_t2_b2_c333 = true := rfl

private theorem chk_klMinTree880_t2_b2_n334 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 47 klMinTree880_t2_b2_n334 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c331 chk_klMinTree880_t2_b2_c332 chk_klMinTree880_t2_b2_c333

private theorem chk_klMinTree880_t2_b2_c335 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 290 klMinTree880_t2_b2_c335 = true := rfl

private theorem chk_klMinTree880_t2_b2_c336 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1019 klMinTree880_t2_b2_c336 = true := rfl

private theorem chk_klMinTree880_t2_b2_c337 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1748 klMinTree880_t2_b2_c337 = true := rfl

private theorem chk_klMinTree880_t2_b2_n338 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 290 klMinTree880_t2_b2_n338 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c335 chk_klMinTree880_t2_b2_c336 chk_klMinTree880_t2_b2_c337

private theorem chk_klMinTree880_t2_b2_c339 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 533 klMinTree880_t2_b2_c339 = true := rfl

private theorem chk_klMinTree880_t2_b2_c340 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1262 klMinTree880_t2_b2_c340 = true := rfl

private theorem chk_klMinTree880_t2_b2_c341 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1991 klMinTree880_t2_b2_c341 = true := rfl

private theorem chk_klMinTree880_t2_b2_n342 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 533 klMinTree880_t2_b2_n342 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c339 chk_klMinTree880_t2_b2_c340 chk_klMinTree880_t2_b2_c341

private theorem chk_klMinTree880_t2_b2_n343 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 47 klMinTree880_t2_b2_n343 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n334 chk_klMinTree880_t2_b2_n338 chk_klMinTree880_t2_b2_n342

private theorem chk_klMinTree880_t2_b2_c344 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 128 klMinTree880_t2_b2_c344 = true := rfl

private theorem chk_klMinTree880_t2_b2_c345 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 857 klMinTree880_t2_b2_c345 = true := rfl

private theorem chk_klMinTree880_t2_b2_c346 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1586 klMinTree880_t2_b2_c346 = true := rfl

private theorem chk_klMinTree880_t2_b2_n347 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 128 klMinTree880_t2_b2_n347 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c344 chk_klMinTree880_t2_b2_c345 chk_klMinTree880_t2_b2_c346

private theorem chk_klMinTree880_t2_b2_c348 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 371 klMinTree880_t2_b2_c348 = true := rfl

private theorem chk_klMinTree880_t2_b2_c349 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1100 klMinTree880_t2_b2_c349 = true := rfl

private theorem chk_klMinTree880_t2_b2_c350 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1829 klMinTree880_t2_b2_c350 = true := rfl

private theorem chk_klMinTree880_t2_b2_n351 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 371 klMinTree880_t2_b2_n351 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c348 chk_klMinTree880_t2_b2_c349 chk_klMinTree880_t2_b2_c350

private theorem chk_klMinTree880_t2_b2_c352 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 614 klMinTree880_t2_b2_c352 = true := rfl

private theorem chk_klMinTree880_t2_b2_c353 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1343 klMinTree880_t2_b2_c353 = true := rfl

private theorem chk_klMinTree880_t2_b2_c354 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2072 klMinTree880_t2_b2_c354 = true := rfl

private theorem chk_klMinTree880_t2_b2_n355 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 614 klMinTree880_t2_b2_n355 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c352 chk_klMinTree880_t2_b2_c353 chk_klMinTree880_t2_b2_c354

private theorem chk_klMinTree880_t2_b2_n356 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 128 klMinTree880_t2_b2_n356 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n347 chk_klMinTree880_t2_b2_n351 chk_klMinTree880_t2_b2_n355

private theorem chk_klMinTree880_t2_b2_c357 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 209 klMinTree880_t2_b2_c357 = true := rfl

private theorem chk_klMinTree880_t2_b2_c358 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 938 klMinTree880_t2_b2_c358 = true := rfl

private theorem chk_klMinTree880_t2_b2_c359 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1667 klMinTree880_t2_b2_c359 = true := rfl

private theorem chk_klMinTree880_t2_b2_n360 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 209 klMinTree880_t2_b2_n360 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c357 chk_klMinTree880_t2_b2_c358 chk_klMinTree880_t2_b2_c359

private theorem chk_klMinTree880_t2_b2_c361 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 452 klMinTree880_t2_b2_c361 = true := rfl

private theorem chk_klMinTree880_t2_b2_c362 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1181 klMinTree880_t2_b2_c362 = true := rfl

private theorem chk_klMinTree880_t2_b2_c363 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3368 klMinTree880_t2_b2_c363 = true := rfl

private theorem chk_klMinTree880_t2_b2_c364 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5555 klMinTree880_t2_b2_c364 = true := rfl

private theorem chk_klMinTree880_t2_b2_n365 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1181 klMinTree880_t2_b2_n365 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c362 chk_klMinTree880_t2_b2_c363 chk_klMinTree880_t2_b2_c364

private theorem chk_klMinTree880_t2_b2_c366 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1910 klMinTree880_t2_b2_c366 = true := rfl

private theorem chk_klMinTree880_t2_b2_n367 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 452 klMinTree880_t2_b2_n367 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c361 chk_klMinTree880_t2_b2_n365 chk_klMinTree880_t2_b2_c366

private theorem chk_klMinTree880_t2_b2_c368 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 695 klMinTree880_t2_b2_c368 = true := rfl

private theorem chk_klMinTree880_t2_b2_c369 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1424 klMinTree880_t2_b2_c369 = true := rfl

private theorem chk_klMinTree880_t2_b2_c370 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2153 klMinTree880_t2_b2_c370 = true := rfl

private theorem chk_klMinTree880_t2_b2_n371 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 695 klMinTree880_t2_b2_n371 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c368 chk_klMinTree880_t2_b2_c369 chk_klMinTree880_t2_b2_c370

private theorem chk_klMinTree880_t2_b2_n372 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 209 klMinTree880_t2_b2_n372 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n360 chk_klMinTree880_t2_b2_n367 chk_klMinTree880_t2_b2_n371

private theorem chk_klMinTree880_t2_b2_n373 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 47 klMinTree880_t2_b2_n373 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n343 chk_klMinTree880_t2_b2_n356 chk_klMinTree880_t2_b2_n372

private theorem chk_klMinTree880_t2_b2_c374 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 74 klMinTree880_t2_b2_c374 = true := rfl

private theorem chk_klMinTree880_t2_b2_c375 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 803 klMinTree880_t2_b2_c375 = true := rfl

private theorem chk_klMinTree880_t2_b2_c376 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1532 klMinTree880_t2_b2_c376 = true := rfl

private theorem chk_klMinTree880_t2_b2_n377 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 74 klMinTree880_t2_b2_n377 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c374 chk_klMinTree880_t2_b2_c375 chk_klMinTree880_t2_b2_c376

private theorem chk_klMinTree880_t2_b2_c378 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 317 klMinTree880_t2_b2_c378 = true := rfl

private theorem chk_klMinTree880_t2_b2_c379 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1046 klMinTree880_t2_b2_c379 = true := rfl

private theorem chk_klMinTree880_t2_b2_c380 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1775 klMinTree880_t2_b2_c380 = true := rfl

private theorem chk_klMinTree880_t2_b2_n381 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 317 klMinTree880_t2_b2_n381 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c378 chk_klMinTree880_t2_b2_c379 chk_klMinTree880_t2_b2_c380

private theorem chk_klMinTree880_t2_b2_c382 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 560 klMinTree880_t2_b2_c382 = true := rfl

private theorem chk_klMinTree880_t2_b2_c383 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1289 klMinTree880_t2_b2_c383 = true := rfl

private theorem chk_klMinTree880_t2_b2_c384 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3476 klMinTree880_t2_b2_c384 = true := rfl

private theorem chk_klMinTree880_t2_b2_c385 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5663 klMinTree880_t2_b2_c385 = true := rfl

private theorem chk_klMinTree880_t2_b2_n386 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1289 klMinTree880_t2_b2_n386 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c383 chk_klMinTree880_t2_b2_c384 chk_klMinTree880_t2_b2_c385

private theorem chk_klMinTree880_t2_b2_c387 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 2018 klMinTree880_t2_b2_c387 = true := rfl

private theorem chk_klMinTree880_t2_b2_c388 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4205 klMinTree880_t2_b2_c388 = true := rfl

private theorem chk_klMinTree880_t2_b2_c389 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 6392 klMinTree880_t2_b2_c389 = true := rfl

private theorem chk_klMinTree880_t2_b2_n390 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2018 klMinTree880_t2_b2_n390 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c387 chk_klMinTree880_t2_b2_c388 chk_klMinTree880_t2_b2_c389

private theorem chk_klMinTree880_t2_b2_n391 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 560 klMinTree880_t2_b2_n391 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c382 chk_klMinTree880_t2_b2_n386 chk_klMinTree880_t2_b2_n390

private theorem chk_klMinTree880_t2_b2_n392 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 74 klMinTree880_t2_b2_n392 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n377 chk_klMinTree880_t2_b2_n381 chk_klMinTree880_t2_b2_n391

private theorem chk_klMinTree880_t2_b2_c393 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 155 klMinTree880_t2_b2_c393 = true := rfl

private theorem chk_klMinTree880_t2_b2_c394 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 884 klMinTree880_t2_b2_c394 = true := rfl

private theorem chk_klMinTree880_t2_b2_c395 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1613 klMinTree880_t2_b2_c395 = true := rfl

private theorem chk_klMinTree880_t2_b2_n396 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 155 klMinTree880_t2_b2_n396 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c393 chk_klMinTree880_t2_b2_c394 chk_klMinTree880_t2_b2_c395

private theorem chk_klMinTree880_t2_b2_c397 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 398 klMinTree880_t2_b2_c397 = true := rfl

private theorem chk_klMinTree880_t2_b2_c398 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1127 klMinTree880_t2_b2_c398 = true := rfl

private theorem chk_klMinTree880_t2_b2_c399 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1856 klMinTree880_t2_b2_c399 = true := rfl

private theorem chk_klMinTree880_t2_b2_c400 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 4043 klMinTree880_t2_b2_c400 = true := rfl

private theorem chk_klMinTree880_t2_b2_c401 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 6230 klMinTree880_t2_b2_c401 = true := rfl

private theorem chk_klMinTree880_t2_b2_n402 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1856 klMinTree880_t2_b2_n402 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c399 chk_klMinTree880_t2_b2_c400 chk_klMinTree880_t2_b2_c401

private theorem chk_klMinTree880_t2_b2_n403 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 398 klMinTree880_t2_b2_n403 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c397 chk_klMinTree880_t2_b2_c398 chk_klMinTree880_t2_b2_n402

private theorem chk_klMinTree880_t2_b2_c404 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 641 klMinTree880_t2_b2_c404 = true := rfl

private theorem chk_klMinTree880_t2_b2_c405 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1370 klMinTree880_t2_b2_c405 = true := rfl

private theorem chk_klMinTree880_t2_b2_c406 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2099 klMinTree880_t2_b2_c406 = true := rfl

private theorem chk_klMinTree880_t2_b2_n407 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 641 klMinTree880_t2_b2_n407 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c404 chk_klMinTree880_t2_b2_c405 chk_klMinTree880_t2_b2_c406

private theorem chk_klMinTree880_t2_b2_n408 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 155 klMinTree880_t2_b2_n408 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n396 chk_klMinTree880_t2_b2_n403 chk_klMinTree880_t2_b2_n407

private theorem chk_klMinTree880_t2_b2_c409 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 236 klMinTree880_t2_b2_c409 = true := rfl

private theorem chk_klMinTree880_t2_b2_c410 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 965 klMinTree880_t2_b2_c410 = true := rfl

private theorem chk_klMinTree880_t2_b2_c411 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1694 klMinTree880_t2_b2_c411 = true := rfl

private theorem chk_klMinTree880_t2_b2_c412 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3881 klMinTree880_t2_b2_c412 = true := rfl

private theorem chk_klMinTree880_t2_b2_c413 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 6068 klMinTree880_t2_b2_c413 = true := rfl

private theorem chk_klMinTree880_t2_b2_n414 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1694 klMinTree880_t2_b2_n414 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c411 chk_klMinTree880_t2_b2_c412 chk_klMinTree880_t2_b2_c413

private theorem chk_klMinTree880_t2_b2_n415 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 236 klMinTree880_t2_b2_n415 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c409 chk_klMinTree880_t2_b2_c410 chk_klMinTree880_t2_b2_n414

private theorem chk_klMinTree880_t2_b2_c416 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 479 klMinTree880_t2_b2_c416 = true := rfl

private theorem chk_klMinTree880_t2_b2_c417 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 1208 klMinTree880_t2_b2_c417 = true := rfl

private theorem chk_klMinTree880_t2_b2_c418 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 3395 klMinTree880_t2_b2_c418 = true := rfl

private theorem chk_klMinTree880_t2_b2_c419 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 8 6561 5582 klMinTree880_t2_b2_c419 = true := rfl

private theorem chk_klMinTree880_t2_b2_n420 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1208 klMinTree880_t2_b2_n420 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c417 chk_klMinTree880_t2_b2_c418 chk_klMinTree880_t2_b2_c419

private theorem chk_klMinTree880_t2_b2_c421 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1937 klMinTree880_t2_b2_c421 = true := rfl

private theorem chk_klMinTree880_t2_b2_n422 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 479 klMinTree880_t2_b2_n422 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c416 chk_klMinTree880_t2_b2_n420 chk_klMinTree880_t2_b2_c421

private theorem chk_klMinTree880_t2_b2_c423 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 722 klMinTree880_t2_b2_c423 = true := rfl

private theorem chk_klMinTree880_t2_b2_c424 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 1451 klMinTree880_t2_b2_c424 = true := rfl

private theorem chk_klMinTree880_t2_b2_c425 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 7 2187 2180 klMinTree880_t2_b2_c425 = true := rfl

private theorem chk_klMinTree880_t2_b2_n426 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 6 729 722 klMinTree880_t2_b2_n426 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_c423 chk_klMinTree880_t2_b2_c424 chk_klMinTree880_t2_b2_c425

private theorem chk_klMinTree880_t2_b2_n427 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 5 243 236 klMinTree880_t2_b2_n427 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n415 chk_klMinTree880_t2_b2_n422 chk_klMinTree880_t2_b2_n426

private theorem chk_klMinTree880_t2_b2_n428 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 4 81 74 klMinTree880_t2_b2_n428 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n392 chk_klMinTree880_t2_b2_n408 chk_klMinTree880_t2_b2_n427

private theorem chk_klMinTree880_t2_p202 :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 20 klMinTree880_t2_p202 = true :=
  klMinCheckSub2_node chk_klMinTree880_t2_b2_n330 chk_klMinTree880_t2_b2_n373 chk_klMinTree880_t2_b2_n428

/-- Verified `klMinCheckSub2` certificate shard `TwoJ` (`69,284` leaves). -/
theorem klMinTree880_checkTwoJ :
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 11 klMinTree880_t2_p201 = true ∧
    klMinCheckSub2 klMinTree880_t0 klMinTree880_t2 100000 29510 142891 3 27 20 klMinTree880_t2_p202 = true :=
  ⟨chk_klMinTree880_t2_p201, chk_klMinTree880_t2_p202⟩

end
