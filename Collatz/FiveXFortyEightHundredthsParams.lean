module

public import Collatz.FiveXAdaptiveMinTreeEngine

/-!
# `5x + 1` `γ = 12 / 25 = 0.480` `KLMinTree5` Parameters

Verified pure-`ℕ` discrete-Mellin parameter bundle `kl5Params480` certifying exponent
`12 / 25 = 0.480` at virtual `5`-adic depth `k = 14` (`dMax = 12`) using `1,377,488`
stored `r % 5 ≠ 2` leaves (`8.51×` compression vs uniform `K = 11`).
-/

@[expose] public section

/-- Verified `KL5Params` bundle for `5x + 1` at exponent `γ = 12 / 25 = 0.480`. -/
def kl5Params480 : KL5Params where
  k := 14
  a := 12
  b := 25
  d16 := 460
  d5_16 := 193
  d5_8 := 78
  d5_4 := 37
  d5_2 := 152
  rhoN := 832
  rhoD := 827
  muN := 3113
  muD := 3104
  wl := 100000
  w16 := 26399
  w5_16 := 57190
  w5_8 := 79785
  w5_4 := 111307
  w5_2 := 155283
  cmx := 3025105

private theorem pow_460_kl5 (x : ℕ) : x ^ 460 = x ^ 230 * x ^ 230 := by
  rw [← pow_add]

/-- Kernel-decided validity of `kl5Params480`. -/
theorem kl5Params480_ok : kl5Params480.ok = true := by
  simp only [KL5Params.ok, kl5Params480, pow_460_kl5]
  decide

end
