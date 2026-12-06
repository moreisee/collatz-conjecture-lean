module

public import Collatz.KrasikovLagariasDifferenceInequalitiesAndPiOneLowerBound

/-!
# Krasikov–Lagarias `γ = 22/25 = 0.880` (`+0.040` Above KL 2003) — Pure-Integer `KLParams`

Ultra-tight pure-integer parameters for the virtual `K = 18` (`3^18 = 387,420,489`,
`129,140,163` virtual states compressed to `1,615,298` stored leaves across `t0` and `t2`)
biorthogonal `π*`-AMR adaptive `KLMinTree` certificate for **`π₁(x) ≥ c · x^{22/25}`**.
-/

@[expose] public section

/-- Certified `γ = 22 / 25 = 0.880` (`K_virtual = 18`) pure-integer `KLParams`. -/
def klParams880 : KLParams where
  k := 18
  a := 22
  b := 25
  d4 := 212
  d34 := 44
  d32 := 62
  t0 := 106
  rhoN := 1841
  rhoD := 1829
  muN := 3310
  muD := 3291
  wl := 100000
  w4 := 29510
  w34 := 77623
  w32 := 142891
  cmx := 6413457

/-- Kernel verification of `klParams880.ok = true`. -/
theorem klParams880_valid : klParams880.ok = true := rfl

end
