module

public import Collatz.SevenXAdaptiveMinTreeEngine

/-!
# `7x + 1` `γ = 29 / 100 = 0.290` `KLMinTree7` Parameters

Verified pure-`ℕ` discrete-Mellin parameter bundle `kl7Params290` certifying exponent
`29 / 100 = 0.290` (`> γ_8 = 0.2853`, `+0.090` above committed `1/5 = 0.200`) at virtual
`7`-adic depth `k = 11` (`dMax = 9`) using ONLY `744,069` stored `4/7`-DAG-eliminated
leaves across `(t0, t4, t5)`.
-/

@[expose] public section

/-- Verified `KL7Params` bundle for `7x + 1` at exponent `γ = 29 / 100 = 0.290`. -/
def kl7Params290 : KL7Params where
  k := 11
  a := 29
  b := 100
  d8 := 636
  d7_8 := 41
  d7_4 := 171
  d7_2 := 383
  rhoN := 919
  rhoD := 916
  muN := 1055
  muD := 1054
  wl := 100000
  w8 := 54709
  w7_8 := 96186
  w7_4 := 117605
  w7_2 := 143793
  cmx := 1273111

private theorem pow_636_kl7 (x : ℕ) : x ^ 636 = (x ^ 159 * x ^ 159) * (x ^ 159 * x ^ 159) := by
  rw [← pow_add, ← pow_add]

private theorem pow_383_kl7 (x : ℕ) : x ^ 383 = x ^ 191 * x ^ 192 := by
  rw [← pow_add]

/-- Kernel-decided validity of `kl7Params290`. -/
theorem kl7Params290_ok : kl7Params290.ok = true := by
  simp only [KL7Params.ok, kl7Params290, pow_636_kl7, pow_383_kl7]
  decide

end
