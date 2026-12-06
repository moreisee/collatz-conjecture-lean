module

public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeZero
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeTwo

/-!
# Krasikov–Lagarias `γ = 22/25 = 0.880` Check Shard `ZeroF`

Kernel-verified `klMinCheckSub0` leaf-inequality shard covering `2` depth-3 subtrees
(`p101`, `p102`; `54,536` leaves) of `klMinTree880_t0`.
-/

@[expose] public section

private theorem chk_klMinTree880_t0_b1_c120 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 10 klMinTree880_t0_b1_c120 = true := rfl

private theorem chk_klMinTree880_t0_b1_c121 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 739 klMinTree880_t0_b1_c121 = true := rfl

private theorem chk_klMinTree880_t0_b1_c122 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1468 klMinTree880_t0_b1_c122 = true := rfl

private theorem chk_klMinTree880_t0_b1_n123 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 10 klMinTree880_t0_b1_n123 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c120 chk_klMinTree880_t0_b1_c121 chk_klMinTree880_t0_b1_c122

private theorem chk_klMinTree880_t0_b1_c124 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 253 klMinTree880_t0_b1_c124 = true := rfl

private theorem chk_klMinTree880_t0_b1_c125 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 982 klMinTree880_t0_b1_c125 = true := rfl

private theorem chk_klMinTree880_t0_b1_c126 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1711 klMinTree880_t0_b1_c126 = true := rfl

private theorem chk_klMinTree880_t0_b1_n127 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 253 klMinTree880_t0_b1_n127 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c124 chk_klMinTree880_t0_b1_c125 chk_klMinTree880_t0_b1_c126

private theorem chk_klMinTree880_t0_b1_c128 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 496 klMinTree880_t0_b1_c128 = true := rfl

private theorem chk_klMinTree880_t0_b1_c129 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1225 klMinTree880_t0_b1_c129 = true := rfl

private theorem chk_klMinTree880_t0_b1_c130 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1954 klMinTree880_t0_b1_c130 = true := rfl

private theorem chk_klMinTree880_t0_b1_n131 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 496 klMinTree880_t0_b1_n131 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c128 chk_klMinTree880_t0_b1_c129 chk_klMinTree880_t0_b1_c130

private theorem chk_klMinTree880_t0_b1_n132 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 10 klMinTree880_t0_b1_n132 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n123 chk_klMinTree880_t0_b1_n127 chk_klMinTree880_t0_b1_n131

private theorem chk_klMinTree880_t0_b1_c133 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 91 klMinTree880_t0_b1_c133 = true := rfl

private theorem chk_klMinTree880_t0_b1_c134 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 820 klMinTree880_t0_b1_c134 = true := rfl

private theorem chk_klMinTree880_t0_b1_c135 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1549 klMinTree880_t0_b1_c135 = true := rfl

private theorem chk_klMinTree880_t0_b1_n136 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 91 klMinTree880_t0_b1_n136 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c133 chk_klMinTree880_t0_b1_c134 chk_klMinTree880_t0_b1_c135

private theorem chk_klMinTree880_t0_b1_c137 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 334 klMinTree880_t0_b1_c137 = true := rfl

private theorem chk_klMinTree880_t0_b1_c138 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1063 klMinTree880_t0_b1_c138 = true := rfl

private theorem chk_klMinTree880_t0_b1_c139 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1792 klMinTree880_t0_b1_c139 = true := rfl

private theorem chk_klMinTree880_t0_b1_n140 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 334 klMinTree880_t0_b1_n140 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c137 chk_klMinTree880_t0_b1_c138 chk_klMinTree880_t0_b1_c139

private theorem chk_klMinTree880_t0_b1_c141 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 577 klMinTree880_t0_b1_c141 = true := rfl

private theorem chk_klMinTree880_t0_b1_c142 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1306 klMinTree880_t0_b1_c142 = true := rfl

private theorem chk_klMinTree880_t0_b1_c143 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2035 klMinTree880_t0_b1_c143 = true := rfl

private theorem chk_klMinTree880_t0_b1_n144 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 577 klMinTree880_t0_b1_n144 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c141 chk_klMinTree880_t0_b1_c142 chk_klMinTree880_t0_b1_c143

private theorem chk_klMinTree880_t0_b1_n145 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 91 klMinTree880_t0_b1_n145 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n136 chk_klMinTree880_t0_b1_n140 chk_klMinTree880_t0_b1_n144

private theorem chk_klMinTree880_t0_b1_c146 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 172 klMinTree880_t0_b1_c146 = true := rfl

private theorem chk_klMinTree880_t0_b1_c147 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 901 klMinTree880_t0_b1_c147 = true := rfl

private theorem chk_klMinTree880_t0_b1_c148 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1630 klMinTree880_t0_b1_c148 = true := rfl

private theorem chk_klMinTree880_t0_b1_n149 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 172 klMinTree880_t0_b1_n149 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c146 chk_klMinTree880_t0_b1_c147 chk_klMinTree880_t0_b1_c148

private theorem chk_klMinTree880_t0_b1_c150 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 415 klMinTree880_t0_b1_c150 = true := rfl

private theorem chk_klMinTree880_t0_b1_c151 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1144 klMinTree880_t0_b1_c151 = true := rfl

private theorem chk_klMinTree880_t0_b1_c152 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1873 klMinTree880_t0_b1_c152 = true := rfl

private theorem chk_klMinTree880_t0_b1_n153 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 415 klMinTree880_t0_b1_n153 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c150 chk_klMinTree880_t0_b1_c151 chk_klMinTree880_t0_b1_c152

private theorem chk_klMinTree880_t0_b1_c154 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 658 klMinTree880_t0_b1_c154 = true := rfl

private theorem chk_klMinTree880_t0_b1_c155 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1387 klMinTree880_t0_b1_c155 = true := rfl

private theorem chk_klMinTree880_t0_b1_c156 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2116 klMinTree880_t0_b1_c156 = true := rfl

private theorem chk_klMinTree880_t0_b1_n157 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 658 klMinTree880_t0_b1_n157 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c154 chk_klMinTree880_t0_b1_c155 chk_klMinTree880_t0_b1_c156

private theorem chk_klMinTree880_t0_b1_n158 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 172 klMinTree880_t0_b1_n158 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n149 chk_klMinTree880_t0_b1_n153 chk_klMinTree880_t0_b1_n157

private theorem chk_klMinTree880_t0_b1_n159 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 10 klMinTree880_t0_b1_n159 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n132 chk_klMinTree880_t0_b1_n145 chk_klMinTree880_t0_b1_n158

private theorem chk_klMinTree880_t0_b1_c160 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 37 klMinTree880_t0_b1_c160 = true := rfl

private theorem chk_klMinTree880_t0_b1_c161 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 766 klMinTree880_t0_b1_c161 = true := rfl

private theorem chk_klMinTree880_t0_b1_c162 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1495 klMinTree880_t0_b1_c162 = true := rfl

private theorem chk_klMinTree880_t0_b1_n163 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 37 klMinTree880_t0_b1_n163 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c160 chk_klMinTree880_t0_b1_c161 chk_klMinTree880_t0_b1_c162

private theorem chk_klMinTree880_t0_b1_c164 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 280 klMinTree880_t0_b1_c164 = true := rfl

private theorem chk_klMinTree880_t0_b1_c165 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1009 klMinTree880_t0_b1_c165 = true := rfl

private theorem chk_klMinTree880_t0_b1_c166 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1738 klMinTree880_t0_b1_c166 = true := rfl

private theorem chk_klMinTree880_t0_b1_n167 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 280 klMinTree880_t0_b1_n167 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c164 chk_klMinTree880_t0_b1_c165 chk_klMinTree880_t0_b1_c166

private theorem chk_klMinTree880_t0_b1_c168 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 523 klMinTree880_t0_b1_c168 = true := rfl

private theorem chk_klMinTree880_t0_b1_c169 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1252 klMinTree880_t0_b1_c169 = true := rfl

private theorem chk_klMinTree880_t0_b1_c170 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1981 klMinTree880_t0_b1_c170 = true := rfl

private theorem chk_klMinTree880_t0_b1_n171 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 523 klMinTree880_t0_b1_n171 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c168 chk_klMinTree880_t0_b1_c169 chk_klMinTree880_t0_b1_c170

private theorem chk_klMinTree880_t0_b1_n172 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 37 klMinTree880_t0_b1_n172 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n163 chk_klMinTree880_t0_b1_n167 chk_klMinTree880_t0_b1_n171

private theorem chk_klMinTree880_t0_b1_c173 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 118 klMinTree880_t0_b1_c173 = true := rfl

private theorem chk_klMinTree880_t0_b1_c174 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 847 klMinTree880_t0_b1_c174 = true := rfl

private theorem chk_klMinTree880_t0_b1_c175 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1576 klMinTree880_t0_b1_c175 = true := rfl

private theorem chk_klMinTree880_t0_b1_n176 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 118 klMinTree880_t0_b1_n176 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c173 chk_klMinTree880_t0_b1_c174 chk_klMinTree880_t0_b1_c175

private theorem chk_klMinTree880_t0_b1_c177 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 361 klMinTree880_t0_b1_c177 = true := rfl

private theorem chk_klMinTree880_t0_b1_c178 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1090 klMinTree880_t0_b1_c178 = true := rfl

private theorem chk_klMinTree880_t0_b1_c179 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1819 klMinTree880_t0_b1_c179 = true := rfl

private theorem chk_klMinTree880_t0_b1_n180 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 361 klMinTree880_t0_b1_n180 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c177 chk_klMinTree880_t0_b1_c178 chk_klMinTree880_t0_b1_c179

private theorem chk_klMinTree880_t0_b1_c181 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 604 klMinTree880_t0_b1_c181 = true := rfl

private theorem chk_klMinTree880_t0_b1_c182 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 2791 klMinTree880_t0_b1_c182 = true := rfl

private theorem chk_klMinTree880_t0_b1_c183 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 4978 klMinTree880_t0_b1_c183 = true := rfl

private theorem chk_klMinTree880_t0_b1_n184 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 604 klMinTree880_t0_b1_n184 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c181 chk_klMinTree880_t0_b1_c182 chk_klMinTree880_t0_b1_c183

private theorem chk_klMinTree880_t0_b1_c185 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1333 klMinTree880_t0_b1_c185 = true := rfl

private theorem chk_klMinTree880_t0_b1_c186 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2062 klMinTree880_t0_b1_c186 = true := rfl

private theorem chk_klMinTree880_t0_b1_n187 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 604 klMinTree880_t0_b1_n187 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n184 chk_klMinTree880_t0_b1_c185 chk_klMinTree880_t0_b1_c186

private theorem chk_klMinTree880_t0_b1_n188 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 118 klMinTree880_t0_b1_n188 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n176 chk_klMinTree880_t0_b1_n180 chk_klMinTree880_t0_b1_n187

private theorem chk_klMinTree880_t0_b1_c189 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 199 klMinTree880_t0_b1_c189 = true := rfl

private theorem chk_klMinTree880_t0_b1_c190 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 928 klMinTree880_t0_b1_c190 = true := rfl

private theorem chk_klMinTree880_t0_b1_c191 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1657 klMinTree880_t0_b1_c191 = true := rfl

private theorem chk_klMinTree880_t0_b1_n192 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 199 klMinTree880_t0_b1_n192 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c189 chk_klMinTree880_t0_b1_c190 chk_klMinTree880_t0_b1_c191

private theorem chk_klMinTree880_t0_b1_c193 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 442 klMinTree880_t0_b1_c193 = true := rfl

private theorem chk_klMinTree880_t0_b1_c194 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1171 klMinTree880_t0_b1_c194 = true := rfl

private theorem chk_klMinTree880_t0_b1_c195 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1900 klMinTree880_t0_b1_c195 = true := rfl

private theorem chk_klMinTree880_t0_b1_n196 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 442 klMinTree880_t0_b1_n196 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c193 chk_klMinTree880_t0_b1_c194 chk_klMinTree880_t0_b1_c195

private theorem chk_klMinTree880_t0_b1_c197 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 685 klMinTree880_t0_b1_c197 = true := rfl

private theorem chk_klMinTree880_t0_b1_c198 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1414 klMinTree880_t0_b1_c198 = true := rfl

private theorem chk_klMinTree880_t0_b1_c199 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2143 klMinTree880_t0_b1_c199 = true := rfl

private theorem chk_klMinTree880_t0_b1_n200 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 685 klMinTree880_t0_b1_n200 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c197 chk_klMinTree880_t0_b1_c198 chk_klMinTree880_t0_b1_c199

private theorem chk_klMinTree880_t0_b1_n201 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 199 klMinTree880_t0_b1_n201 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n192 chk_klMinTree880_t0_b1_n196 chk_klMinTree880_t0_b1_n200

private theorem chk_klMinTree880_t0_b1_n202 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 37 klMinTree880_t0_b1_n202 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n172 chk_klMinTree880_t0_b1_n188 chk_klMinTree880_t0_b1_n201

private theorem chk_klMinTree880_t0_b1_c203 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 64 klMinTree880_t0_b1_c203 = true := rfl

private theorem chk_klMinTree880_t0_b1_c204 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 793 klMinTree880_t0_b1_c204 = true := rfl

private theorem chk_klMinTree880_t0_b1_c205 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1522 klMinTree880_t0_b1_c205 = true := rfl

private theorem chk_klMinTree880_t0_b1_n206 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 64 klMinTree880_t0_b1_n206 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c203 chk_klMinTree880_t0_b1_c204 chk_klMinTree880_t0_b1_c205

private theorem chk_klMinTree880_t0_b1_c207 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 307 klMinTree880_t0_b1_c207 = true := rfl

private theorem chk_klMinTree880_t0_b1_c208 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1036 klMinTree880_t0_b1_c208 = true := rfl

private theorem chk_klMinTree880_t0_b1_c209 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1765 klMinTree880_t0_b1_c209 = true := rfl

private theorem chk_klMinTree880_t0_b1_n210 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 307 klMinTree880_t0_b1_n210 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c207 chk_klMinTree880_t0_b1_c208 chk_klMinTree880_t0_b1_c209

private theorem chk_klMinTree880_t0_b1_c211 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 550 klMinTree880_t0_b1_c211 = true := rfl

private theorem chk_klMinTree880_t0_b1_c212 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1279 klMinTree880_t0_b1_c212 = true := rfl

private theorem chk_klMinTree880_t0_b1_c213 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2008 klMinTree880_t0_b1_c213 = true := rfl

private theorem chk_klMinTree880_t0_b1_n214 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 550 klMinTree880_t0_b1_n214 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c211 chk_klMinTree880_t0_b1_c212 chk_klMinTree880_t0_b1_c213

private theorem chk_klMinTree880_t0_b1_n215 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 64 klMinTree880_t0_b1_n215 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n206 chk_klMinTree880_t0_b1_n210 chk_klMinTree880_t0_b1_n214

private theorem chk_klMinTree880_t0_b1_c216 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 145 klMinTree880_t0_b1_c216 = true := rfl

private theorem chk_klMinTree880_t0_b1_c217 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 874 klMinTree880_t0_b1_c217 = true := rfl

private theorem chk_klMinTree880_t0_b1_c218 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1603 klMinTree880_t0_b1_c218 = true := rfl

private theorem chk_klMinTree880_t0_b1_n219 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 145 klMinTree880_t0_b1_n219 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c216 chk_klMinTree880_t0_b1_c217 chk_klMinTree880_t0_b1_c218

private theorem chk_klMinTree880_t0_b1_c220 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 388 klMinTree880_t0_b1_c220 = true := rfl

private theorem chk_klMinTree880_t0_b1_c221 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1117 klMinTree880_t0_b1_c221 = true := rfl

private theorem chk_klMinTree880_t0_b1_c222 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1846 klMinTree880_t0_b1_c222 = true := rfl

private theorem chk_klMinTree880_t0_b1_n223 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 388 klMinTree880_t0_b1_n223 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c220 chk_klMinTree880_t0_b1_c221 chk_klMinTree880_t0_b1_c222

private theorem chk_klMinTree880_t0_b1_c224 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 631 klMinTree880_t0_b1_c224 = true := rfl

private theorem chk_klMinTree880_t0_b1_c225 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1360 klMinTree880_t0_b1_c225 = true := rfl

private theorem chk_klMinTree880_t0_b1_c226 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2089 klMinTree880_t0_b1_c226 = true := rfl

private theorem chk_klMinTree880_t0_b1_n227 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 631 klMinTree880_t0_b1_n227 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c224 chk_klMinTree880_t0_b1_c225 chk_klMinTree880_t0_b1_c226

private theorem chk_klMinTree880_t0_b1_n228 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 145 klMinTree880_t0_b1_n228 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n219 chk_klMinTree880_t0_b1_n223 chk_klMinTree880_t0_b1_n227

private theorem chk_klMinTree880_t0_b1_c229 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 226 klMinTree880_t0_b1_c229 = true := rfl

private theorem chk_klMinTree880_t0_b1_c230 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 955 klMinTree880_t0_b1_c230 = true := rfl

private theorem chk_klMinTree880_t0_b1_c231 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1684 klMinTree880_t0_b1_c231 = true := rfl

private theorem chk_klMinTree880_t0_b1_n232 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 226 klMinTree880_t0_b1_n232 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c229 chk_klMinTree880_t0_b1_c230 chk_klMinTree880_t0_b1_c231

private theorem chk_klMinTree880_t0_b1_c233 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 469 klMinTree880_t0_b1_c233 = true := rfl

private theorem chk_klMinTree880_t0_b1_c234 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1198 klMinTree880_t0_b1_c234 = true := rfl

private theorem chk_klMinTree880_t0_b1_c235 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1927 klMinTree880_t0_b1_c235 = true := rfl

private theorem chk_klMinTree880_t0_b1_n236 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 469 klMinTree880_t0_b1_n236 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c233 chk_klMinTree880_t0_b1_c234 chk_klMinTree880_t0_b1_c235

private theorem chk_klMinTree880_t0_b1_c237 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 712 klMinTree880_t0_b1_c237 = true := rfl

private theorem chk_klMinTree880_t0_b1_c238 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1441 klMinTree880_t0_b1_c238 = true := rfl

private theorem chk_klMinTree880_t0_b1_c239 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2170 klMinTree880_t0_b1_c239 = true := rfl

private theorem chk_klMinTree880_t0_b1_n240 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 712 klMinTree880_t0_b1_n240 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c237 chk_klMinTree880_t0_b1_c238 chk_klMinTree880_t0_b1_c239

private theorem chk_klMinTree880_t0_b1_n241 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 226 klMinTree880_t0_b1_n241 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n232 chk_klMinTree880_t0_b1_n236 chk_klMinTree880_t0_b1_n240

private theorem chk_klMinTree880_t0_b1_n242 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 64 klMinTree880_t0_b1_n242 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n215 chk_klMinTree880_t0_b1_n228 chk_klMinTree880_t0_b1_n241

private theorem chk_klMinTree880_t0_p101 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 10 klMinTree880_t0_p101 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n159 chk_klMinTree880_t0_b1_n202 chk_klMinTree880_t0_b1_n242

private theorem chk_klMinTree880_t0_b1_c243 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 19 klMinTree880_t0_b1_c243 = true := rfl

private theorem chk_klMinTree880_t0_b1_c244 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 748 klMinTree880_t0_b1_c244 = true := rfl

private theorem chk_klMinTree880_t0_b1_c245 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1477 klMinTree880_t0_b1_c245 = true := rfl

private theorem chk_klMinTree880_t0_b1_n246 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 19 klMinTree880_t0_b1_n246 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c243 chk_klMinTree880_t0_b1_c244 chk_klMinTree880_t0_b1_c245

private theorem chk_klMinTree880_t0_b1_c247 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 262 klMinTree880_t0_b1_c247 = true := rfl

private theorem chk_klMinTree880_t0_b1_c248 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 991 klMinTree880_t0_b1_c248 = true := rfl

private theorem chk_klMinTree880_t0_b1_c249 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1720 klMinTree880_t0_b1_c249 = true := rfl

private theorem chk_klMinTree880_t0_b1_n250 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 262 klMinTree880_t0_b1_n250 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c247 chk_klMinTree880_t0_b1_c248 chk_klMinTree880_t0_b1_c249

private theorem chk_klMinTree880_t0_b1_c251 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 505 klMinTree880_t0_b1_c251 = true := rfl

private theorem chk_klMinTree880_t0_b1_c252 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1234 klMinTree880_t0_b1_c252 = true := rfl

private theorem chk_klMinTree880_t0_b1_c253 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1963 klMinTree880_t0_b1_c253 = true := rfl

private theorem chk_klMinTree880_t0_b1_n254 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 505 klMinTree880_t0_b1_n254 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c251 chk_klMinTree880_t0_b1_c252 chk_klMinTree880_t0_b1_c253

private theorem chk_klMinTree880_t0_b1_n255 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 19 klMinTree880_t0_b1_n255 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n246 chk_klMinTree880_t0_b1_n250 chk_klMinTree880_t0_b1_n254

private theorem chk_klMinTree880_t0_b1_c256 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 100 klMinTree880_t0_b1_c256 = true := rfl

private theorem chk_klMinTree880_t0_b1_c257 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 829 klMinTree880_t0_b1_c257 = true := rfl

private theorem chk_klMinTree880_t0_b1_c258 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1558 klMinTree880_t0_b1_c258 = true := rfl

private theorem chk_klMinTree880_t0_b1_n259 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 100 klMinTree880_t0_b1_n259 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c256 chk_klMinTree880_t0_b1_c257 chk_klMinTree880_t0_b1_c258

private theorem chk_klMinTree880_t0_b1_c260 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 343 klMinTree880_t0_b1_c260 = true := rfl

private theorem chk_klMinTree880_t0_b1_c261 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1072 klMinTree880_t0_b1_c261 = true := rfl

private theorem chk_klMinTree880_t0_b1_c262 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1801 klMinTree880_t0_b1_c262 = true := rfl

private theorem chk_klMinTree880_t0_b1_n263 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 343 klMinTree880_t0_b1_n263 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c260 chk_klMinTree880_t0_b1_c261 chk_klMinTree880_t0_b1_c262

private theorem chk_klMinTree880_t0_b1_c264 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 586 klMinTree880_t0_b1_c264 = true := rfl

private theorem chk_klMinTree880_t0_b1_c265 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1315 klMinTree880_t0_b1_c265 = true := rfl

private theorem chk_klMinTree880_t0_b1_c266 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2044 klMinTree880_t0_b1_c266 = true := rfl

private theorem chk_klMinTree880_t0_b1_n267 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 586 klMinTree880_t0_b1_n267 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c264 chk_klMinTree880_t0_b1_c265 chk_klMinTree880_t0_b1_c266

private theorem chk_klMinTree880_t0_b1_n268 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 100 klMinTree880_t0_b1_n268 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n259 chk_klMinTree880_t0_b1_n263 chk_klMinTree880_t0_b1_n267

private theorem chk_klMinTree880_t0_b1_c269 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 181 klMinTree880_t0_b1_c269 = true := rfl

private theorem chk_klMinTree880_t0_b1_c270 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 910 klMinTree880_t0_b1_c270 = true := rfl

private theorem chk_klMinTree880_t0_b1_c271 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1639 klMinTree880_t0_b1_c271 = true := rfl

private theorem chk_klMinTree880_t0_b1_n272 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 181 klMinTree880_t0_b1_n272 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c269 chk_klMinTree880_t0_b1_c270 chk_klMinTree880_t0_b1_c271

private theorem chk_klMinTree880_t0_b1_c273 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 424 klMinTree880_t0_b1_c273 = true := rfl

private theorem chk_klMinTree880_t0_b1_c274 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1153 klMinTree880_t0_b1_c274 = true := rfl

private theorem chk_klMinTree880_t0_b1_c275 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1882 klMinTree880_t0_b1_c275 = true := rfl

private theorem chk_klMinTree880_t0_b1_n276 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 424 klMinTree880_t0_b1_n276 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c273 chk_klMinTree880_t0_b1_c274 chk_klMinTree880_t0_b1_c275

private theorem chk_klMinTree880_t0_b1_c277 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 667 klMinTree880_t0_b1_c277 = true := rfl

private theorem chk_klMinTree880_t0_b1_c278 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1396 klMinTree880_t0_b1_c278 = true := rfl

private theorem chk_klMinTree880_t0_b1_c279 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2125 klMinTree880_t0_b1_c279 = true := rfl

private theorem chk_klMinTree880_t0_b1_n280 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 667 klMinTree880_t0_b1_n280 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c277 chk_klMinTree880_t0_b1_c278 chk_klMinTree880_t0_b1_c279

private theorem chk_klMinTree880_t0_b1_n281 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 181 klMinTree880_t0_b1_n281 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n272 chk_klMinTree880_t0_b1_n276 chk_klMinTree880_t0_b1_n280

private theorem chk_klMinTree880_t0_b1_n282 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 19 klMinTree880_t0_b1_n282 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n255 chk_klMinTree880_t0_b1_n268 chk_klMinTree880_t0_b1_n281

private theorem chk_klMinTree880_t0_b1_c283 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 46 klMinTree880_t0_b1_c283 = true := rfl

private theorem chk_klMinTree880_t0_b1_c284 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 775 klMinTree880_t0_b1_c284 = true := rfl

private theorem chk_klMinTree880_t0_b1_c285 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1504 klMinTree880_t0_b1_c285 = true := rfl

private theorem chk_klMinTree880_t0_b1_n286 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 46 klMinTree880_t0_b1_n286 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c283 chk_klMinTree880_t0_b1_c284 chk_klMinTree880_t0_b1_c285

private theorem chk_klMinTree880_t0_b1_c287 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 289 klMinTree880_t0_b1_c287 = true := rfl

private theorem chk_klMinTree880_t0_b1_c288 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1018 klMinTree880_t0_b1_c288 = true := rfl

private theorem chk_klMinTree880_t0_b1_c289 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1747 klMinTree880_t0_b1_c289 = true := rfl

private theorem chk_klMinTree880_t0_b1_n290 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 289 klMinTree880_t0_b1_n290 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c287 chk_klMinTree880_t0_b1_c288 chk_klMinTree880_t0_b1_c289

private theorem chk_klMinTree880_t0_b1_c291 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 532 klMinTree880_t0_b1_c291 = true := rfl

private theorem chk_klMinTree880_t0_b1_c292 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1261 klMinTree880_t0_b1_c292 = true := rfl

private theorem chk_klMinTree880_t0_b1_c293 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1990 klMinTree880_t0_b1_c293 = true := rfl

private theorem chk_klMinTree880_t0_b1_n294 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 532 klMinTree880_t0_b1_n294 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c291 chk_klMinTree880_t0_b1_c292 chk_klMinTree880_t0_b1_c293

private theorem chk_klMinTree880_t0_b1_n295 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 46 klMinTree880_t0_b1_n295 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n286 chk_klMinTree880_t0_b1_n290 chk_klMinTree880_t0_b1_n294

private theorem chk_klMinTree880_t0_b1_c296 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 127 klMinTree880_t0_b1_c296 = true := rfl

private theorem chk_klMinTree880_t0_b1_c297 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 856 klMinTree880_t0_b1_c297 = true := rfl

private theorem chk_klMinTree880_t0_b1_c298 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1585 klMinTree880_t0_b1_c298 = true := rfl

private theorem chk_klMinTree880_t0_b1_n299 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 127 klMinTree880_t0_b1_n299 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c296 chk_klMinTree880_t0_b1_c297 chk_klMinTree880_t0_b1_c298

private theorem chk_klMinTree880_t0_b1_c300 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 370 klMinTree880_t0_b1_c300 = true := rfl

private theorem chk_klMinTree880_t0_b1_c301 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1099 klMinTree880_t0_b1_c301 = true := rfl

private theorem chk_klMinTree880_t0_b1_c302 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1828 klMinTree880_t0_b1_c302 = true := rfl

private theorem chk_klMinTree880_t0_b1_n303 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 370 klMinTree880_t0_b1_n303 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c300 chk_klMinTree880_t0_b1_c301 chk_klMinTree880_t0_b1_c302

private theorem chk_klMinTree880_t0_b1_c304 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 613 klMinTree880_t0_b1_c304 = true := rfl

private theorem chk_klMinTree880_t0_b1_c305 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1342 klMinTree880_t0_b1_c305 = true := rfl

private theorem chk_klMinTree880_t0_b1_c306 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2071 klMinTree880_t0_b1_c306 = true := rfl

private theorem chk_klMinTree880_t0_b1_n307 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 613 klMinTree880_t0_b1_n307 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c304 chk_klMinTree880_t0_b1_c305 chk_klMinTree880_t0_b1_c306

private theorem chk_klMinTree880_t0_b1_n308 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 127 klMinTree880_t0_b1_n308 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n299 chk_klMinTree880_t0_b1_n303 chk_klMinTree880_t0_b1_n307

private theorem chk_klMinTree880_t0_b1_c309 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 208 klMinTree880_t0_b1_c309 = true := rfl

private theorem chk_klMinTree880_t0_b1_c310 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 937 klMinTree880_t0_b1_c310 = true := rfl

private theorem chk_klMinTree880_t0_b1_c311 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1666 klMinTree880_t0_b1_c311 = true := rfl

private theorem chk_klMinTree880_t0_b1_n312 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 208 klMinTree880_t0_b1_n312 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c309 chk_klMinTree880_t0_b1_c310 chk_klMinTree880_t0_b1_c311

private theorem chk_klMinTree880_t0_b1_c313 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 451 klMinTree880_t0_b1_c313 = true := rfl

private theorem chk_klMinTree880_t0_b1_c314 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 1180 klMinTree880_t0_b1_c314 = true := rfl

private theorem chk_klMinTree880_t0_b1_c315 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 3367 klMinTree880_t0_b1_c315 = true := rfl

private theorem chk_klMinTree880_t0_b1_c316 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 8 6561 5554 klMinTree880_t0_b1_c316 = true := rfl

private theorem chk_klMinTree880_t0_b1_n317 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1180 klMinTree880_t0_b1_n317 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c314 chk_klMinTree880_t0_b1_c315 chk_klMinTree880_t0_b1_c316

private theorem chk_klMinTree880_t0_b1_c318 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1909 klMinTree880_t0_b1_c318 = true := rfl

private theorem chk_klMinTree880_t0_b1_n319 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 451 klMinTree880_t0_b1_n319 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c313 chk_klMinTree880_t0_b1_n317 chk_klMinTree880_t0_b1_c318

private theorem chk_klMinTree880_t0_b1_c320 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 694 klMinTree880_t0_b1_c320 = true := rfl

private theorem chk_klMinTree880_t0_b1_c321 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1423 klMinTree880_t0_b1_c321 = true := rfl

private theorem chk_klMinTree880_t0_b1_c322 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2152 klMinTree880_t0_b1_c322 = true := rfl

private theorem chk_klMinTree880_t0_b1_n323 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 694 klMinTree880_t0_b1_n323 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c320 chk_klMinTree880_t0_b1_c321 chk_klMinTree880_t0_b1_c322

private theorem chk_klMinTree880_t0_b1_n324 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 208 klMinTree880_t0_b1_n324 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n312 chk_klMinTree880_t0_b1_n319 chk_klMinTree880_t0_b1_n323

private theorem chk_klMinTree880_t0_b1_n325 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 46 klMinTree880_t0_b1_n325 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n295 chk_klMinTree880_t0_b1_n308 chk_klMinTree880_t0_b1_n324

private theorem chk_klMinTree880_t0_b1_c326 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 73 klMinTree880_t0_b1_c326 = true := rfl

private theorem chk_klMinTree880_t0_b1_c327 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 802 klMinTree880_t0_b1_c327 = true := rfl

private theorem chk_klMinTree880_t0_b1_c328 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1531 klMinTree880_t0_b1_c328 = true := rfl

private theorem chk_klMinTree880_t0_b1_n329 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 73 klMinTree880_t0_b1_n329 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c326 chk_klMinTree880_t0_b1_c327 chk_klMinTree880_t0_b1_c328

private theorem chk_klMinTree880_t0_b1_c330 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 316 klMinTree880_t0_b1_c330 = true := rfl

private theorem chk_klMinTree880_t0_b1_c331 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1045 klMinTree880_t0_b1_c331 = true := rfl

private theorem chk_klMinTree880_t0_b1_c332 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1774 klMinTree880_t0_b1_c332 = true := rfl

private theorem chk_klMinTree880_t0_b1_n333 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 316 klMinTree880_t0_b1_n333 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c330 chk_klMinTree880_t0_b1_c331 chk_klMinTree880_t0_b1_c332

private theorem chk_klMinTree880_t0_b1_c334 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 559 klMinTree880_t0_b1_c334 = true := rfl

private theorem chk_klMinTree880_t0_b1_c335 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1288 klMinTree880_t0_b1_c335 = true := rfl

private theorem chk_klMinTree880_t0_b1_c336 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2017 klMinTree880_t0_b1_c336 = true := rfl

private theorem chk_klMinTree880_t0_b1_n337 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 559 klMinTree880_t0_b1_n337 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c334 chk_klMinTree880_t0_b1_c335 chk_klMinTree880_t0_b1_c336

private theorem chk_klMinTree880_t0_b1_n338 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 73 klMinTree880_t0_b1_n338 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n329 chk_klMinTree880_t0_b1_n333 chk_klMinTree880_t0_b1_n337

private theorem chk_klMinTree880_t0_b1_c339 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 154 klMinTree880_t0_b1_c339 = true := rfl

private theorem chk_klMinTree880_t0_b1_c340 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 883 klMinTree880_t0_b1_c340 = true := rfl

private theorem chk_klMinTree880_t0_b1_c341 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1612 klMinTree880_t0_b1_c341 = true := rfl

private theorem chk_klMinTree880_t0_b1_n342 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 154 klMinTree880_t0_b1_n342 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c339 chk_klMinTree880_t0_b1_c340 chk_klMinTree880_t0_b1_c341

private theorem chk_klMinTree880_t0_b1_c343 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 397 klMinTree880_t0_b1_c343 = true := rfl

private theorem chk_klMinTree880_t0_b1_c344 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1126 klMinTree880_t0_b1_c344 = true := rfl

private theorem chk_klMinTree880_t0_b1_c345 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1855 klMinTree880_t0_b1_c345 = true := rfl

private theorem chk_klMinTree880_t0_b1_n346 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 397 klMinTree880_t0_b1_n346 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c343 chk_klMinTree880_t0_b1_c344 chk_klMinTree880_t0_b1_c345

private theorem chk_klMinTree880_t0_b1_c347 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 640 klMinTree880_t0_b1_c347 = true := rfl

private theorem chk_klMinTree880_t0_b1_c348 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1369 klMinTree880_t0_b1_c348 = true := rfl

private theorem chk_klMinTree880_t0_b1_c349 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2098 klMinTree880_t0_b1_c349 = true := rfl

private theorem chk_klMinTree880_t0_b1_n350 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 640 klMinTree880_t0_b1_n350 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c347 chk_klMinTree880_t0_b1_c348 chk_klMinTree880_t0_b1_c349

private theorem chk_klMinTree880_t0_b1_n351 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 154 klMinTree880_t0_b1_n351 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n342 chk_klMinTree880_t0_b1_n346 chk_klMinTree880_t0_b1_n350

private theorem chk_klMinTree880_t0_b1_c352 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 235 klMinTree880_t0_b1_c352 = true := rfl

private theorem chk_klMinTree880_t0_b1_c353 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 964 klMinTree880_t0_b1_c353 = true := rfl

private theorem chk_klMinTree880_t0_b1_c354 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1693 klMinTree880_t0_b1_c354 = true := rfl

private theorem chk_klMinTree880_t0_b1_n355 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 235 klMinTree880_t0_b1_n355 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c352 chk_klMinTree880_t0_b1_c353 chk_klMinTree880_t0_b1_c354

private theorem chk_klMinTree880_t0_b1_c356 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 478 klMinTree880_t0_b1_c356 = true := rfl

private theorem chk_klMinTree880_t0_b1_c357 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1207 klMinTree880_t0_b1_c357 = true := rfl

private theorem chk_klMinTree880_t0_b1_c358 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1936 klMinTree880_t0_b1_c358 = true := rfl

private theorem chk_klMinTree880_t0_b1_n359 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 478 klMinTree880_t0_b1_n359 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c356 chk_klMinTree880_t0_b1_c357 chk_klMinTree880_t0_b1_c358

private theorem chk_klMinTree880_t0_b1_c360 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 721 klMinTree880_t0_b1_c360 = true := rfl

private theorem chk_klMinTree880_t0_b1_c361 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 1450 klMinTree880_t0_b1_c361 = true := rfl

private theorem chk_klMinTree880_t0_b1_c362 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 7 2187 2179 klMinTree880_t0_b1_c362 = true := rfl

private theorem chk_klMinTree880_t0_b1_n363 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 6 729 721 klMinTree880_t0_b1_n363 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_c360 chk_klMinTree880_t0_b1_c361 chk_klMinTree880_t0_b1_c362

private theorem chk_klMinTree880_t0_b1_n364 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 5 243 235 klMinTree880_t0_b1_n364 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n355 chk_klMinTree880_t0_b1_n359 chk_klMinTree880_t0_b1_n363

private theorem chk_klMinTree880_t0_b1_n365 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 4 81 73 klMinTree880_t0_b1_n365 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n338 chk_klMinTree880_t0_b1_n351 chk_klMinTree880_t0_b1_n364

private theorem chk_klMinTree880_t0_p102 :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 19 klMinTree880_t0_p102 = true :=
  klMinCheckSub0_node chk_klMinTree880_t0_b1_n282 chk_klMinTree880_t0_b1_n325 chk_klMinTree880_t0_b1_n365

/-- Verified `klMinCheckSub0` certificate shard `ZeroF` (`54,536` leaves). -/
theorem klMinTree880_checkZeroF :
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 10 klMinTree880_t0_p101 = true ∧
    klMinCheckSub0 klMinTree880_t0 klMinTree880_t2 100000 29510 77623 3 27 19 klMinTree880_t0_p102 = true :=
  ⟨chk_klMinTree880_t0_p101, chk_klMinTree880_t0_p102⟩

end
