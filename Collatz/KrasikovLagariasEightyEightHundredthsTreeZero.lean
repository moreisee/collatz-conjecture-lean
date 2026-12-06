module

public import Collatz.KrasikovLagariasAdaptiveMinTreeEngine
public import Collatz.KrasikovLagariasEightyEightHundredthsParams
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeZero0
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeZero1
public import Collatz.KrasikovLagariasEightyEightHundredthsTreeZero2

/-!
# Krasikov–Lagarias `γ = 22/25 = 0.880` Adaptive `KLMinTree` — Root `t0` Assembly

Combines branches `p0`, `p1`, `p2` into `klMinTree880_t0` (`788,417` stored leaves,
`minVal = 59534`, verified `treeOk 6413457 16 = true`).
-/

@[expose] public section

open KLMinTree

/-- Full `t0` adaptive `KLMinTree` for `γ = 22/25 = 0.880` (`788,417` stored leaves). -/
def klMinTree880_t0 : KLMinTree :=
  n 59534 klMinTree880_t0_p0 klMinTree880_t0_p1 klMinTree880_t0_p2

/-- Complete kernel-verified `treeOk` certificate for `klMinTree880_t0`. -/
theorem klMinTree880_t0_ok : klMinTree880_t0.treeOk 6413457 16 = true :=
  KLMinTree.treeOk_node rfl rfl rfl ok_klMinTree880_t0_p0 ok_klMinTree880_t0_p1 ok_klMinTree880_t0_p2

end
