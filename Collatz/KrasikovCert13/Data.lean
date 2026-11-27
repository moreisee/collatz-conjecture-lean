module

public import Collatz.KrasikovLagarias
public import Collatz.KrasikovCert13.Tree0
public import Collatz.KrasikovCert13.Tree1
public import Collatz.KrasikovCert13.Tree2
public import Collatz.KrasikovCert13.Tree3
public import Collatz.KrasikovCert13.Tree4
public import Collatz.KrasikovCert13.Tree5
public import Collatz.KrasikovCert13.Tree6
public import Collatz.KrasikovCert13.Tree7
public import Collatz.KrasikovCert13.Tree8
public import Collatz.KrasikovCert13.WTree0
public import Collatz.KrasikovCert13.WTree1
public import Collatz.KrasikovCert13.WTree2

/-! Top-level `k = 13` (`γ = 43/50 = 0.86`) certificate data, precomputed `min3` tree,
scalar parameter check, and structural `checkZipMin3` proof. -/

@[expose] public section

/-- Depth-11 subtree `0` (`177,147` compressed weights `[0, 177147)`). -/
def t13_0 : TriTree := .node c13_10_0 c13_10_1 c13_10_2

/-- Depth-11 subtree `1` (`177,147` compressed weights `[177147, 354294)`). -/
def t13_1 : TriTree := .node c13_10_3 c13_10_4 c13_10_5

/-- Depth-11 subtree `2` (`177,147` compressed weights `[354294, 531441)`). -/
def t13_2 : TriTree := .node c13_10_6 c13_10_7 c13_10_8

/-- Top-level depth-12 ternary weight tree (`531,441` compressed residue weights). -/
def cTree13 : TriTree := TriTree.node t13_0 t13_1 t13_2

/-- Precomputed depth-11 `min3` tree (`177,147` fiber minima). -/
def wTree13 : TriTree := .node wt13_0 wt13_1 wt13_2

/-- Exact pure-integer `k = 13` Krasikov–Lagarias certificate achieving `γ = 43/50 = 0.86`. -/
def cert13 : KrasikovCert :=
  { k := 13
    p_lam := 265
    q_lam := 146
    p_a := 84
    q_a := 53
    g_num := 43
    g_den := 50
    W_lhs := 100000
    W_4 := 30353
    W_34 := 78079
    W_32 := 141718
    c_min := 1000
    c_max := 217621
    cTree := cTree13 }

/-- Pure-kernel verification of all scalar parameter and rational-power inequalities for `cert13`. -/
theorem cert13_checkParams : cert13.checkParams = true := rfl

/-- Pure-kernel proof that `wTree13` equals the exact pointwise `min3` of `t13_0, t13_1, t13_2`. -/
theorem cert13_checkZip : TriTree.checkZipMin3 11 t13_0 t13_1 t13_2 wTree13 = true :=
  TriTree.checkZipMin3_node zip13_10_0 zip13_10_1 zip13_10_2

end
