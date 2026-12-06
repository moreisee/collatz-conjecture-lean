module

public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightyEightHundredthsParams
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeTwo0
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeTwo1
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeTwo2

/-!
# Krasikov–Lagarias `γ = 22/25 = 0.880` Adaptive `KLMinTree` — Root `t2` Assembly

Combines branches `p0`, `p1`, `p2` into `klMinTree880_t2` (`826,881` stored leaves,
`minVal = 40000`, verified `treeOk 6413457 16 = true`).
-/

@[expose] public section

open KLMinTree

/-- Full `t2` adaptive `KLMinTree` for `γ = 22/25 = 0.880` (`826,881` stored leaves). -/
def klMinTree880_t2 : KLMinTree :=
  n 40000 klMinTree880_t2_p0 klMinTree880_t2_p1 klMinTree880_t2_p2

/-- Complete kernel-verified `treeOk` certificate for `klMinTree880_t2`. -/
theorem klMinTree880_t2_ok : klMinTree880_t2.treeOk 6413457 16 = true :=
  KLMinTree.treeOk_node rfl rfl rfl ok_klMinTree880_t2_p0 ok_klMinTree880_t2_p1 ok_klMinTree880_t2_p2

end
