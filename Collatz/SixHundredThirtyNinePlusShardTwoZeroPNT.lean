module

public import Collatz.DirectReturnSixHundredOneToSixHundredFortyNineEngineZeroPNT

/-! # `639x + 1` (`k ∈ {122, 244}`) 2-Adic Truncated Macro Drift `shard2`: `i ∈ [28672..57343]` -/

@[expose] public section

namespace SixHundredThirtyNinePlusShardTwoZeroPNT

open DirectReturnSixHundredOneToSixHundredFortyNineEngineZeroPNT

private lemma shard2_b0 : allTree chkCand639 11 28672 = true := by decide
private lemma shard2_b1 : allTree chkCand639 11 30720 = true := by decide
private lemma shard2_b2 : allTree chkCand639 11 32768 = true := by decide
private lemma shard2_b3 : allTree chkCand639 11 34816 = true := by decide
private lemma shard2_b4 : allTree chkCand639 11 36864 = true := by decide
private lemma shard2_b5 : allTree chkCand639 11 38912 = true := by decide
private lemma shard2_b6 : allTree chkCand639 11 40960 = true := by decide
private lemma shard2_b7 : allTree chkCand639 11 43008 = true := by decide
private lemma shard2_b8 : allTree chkCand639 11 45056 = true := by decide
private lemma shard2_b9 : allTree chkCand639 11 47104 = true := by decide
private lemma shard2_b10 : allTree chkCand639 11 49152 = true := by decide
private lemma shard2_b11 : allTree chkCand639 11 51200 = true := by decide
private lemma shard2_b12 : allTree chkCand639 11 53248 = true := by decide
private lemma shard2_b13 : allTree chkCand639 11 55296 = true := by decide

theorem shard2_all_ok : ∀ i : ℕ, 28672 ≤ i → i < 57344 → chkCand639 i = true := by
  intro i hi_lo hi_hi
  by_cases h0 : i < 30720
  · have := allTree_sound chkCand639 11 28672 shard2_b0 (i - 28672) (by omega)
    rwa [show 28672 + (i - 28672) = i by omega] at this
  by_cases h1 : i < 32768
  · have := allTree_sound chkCand639 11 30720 shard2_b1 (i - 30720) (by omega)
    rwa [show 30720 + (i - 30720) = i by omega] at this
  by_cases h2 : i < 34816
  · have := allTree_sound chkCand639 11 32768 shard2_b2 (i - 32768) (by omega)
    rwa [show 32768 + (i - 32768) = i by omega] at this
  by_cases h3 : i < 36864
  · have := allTree_sound chkCand639 11 34816 shard2_b3 (i - 34816) (by omega)
    rwa [show 34816 + (i - 34816) = i by omega] at this
  by_cases h4 : i < 38912
  · have := allTree_sound chkCand639 11 36864 shard2_b4 (i - 36864) (by omega)
    rwa [show 36864 + (i - 36864) = i by omega] at this
  by_cases h5 : i < 40960
  · have := allTree_sound chkCand639 11 38912 shard2_b5 (i - 38912) (by omega)
    rwa [show 38912 + (i - 38912) = i by omega] at this
  by_cases h6 : i < 43008
  · have := allTree_sound chkCand639 11 40960 shard2_b6 (i - 40960) (by omega)
    rwa [show 40960 + (i - 40960) = i by omega] at this
  by_cases h7 : i < 45056
  · have := allTree_sound chkCand639 11 43008 shard2_b7 (i - 43008) (by omega)
    rwa [show 43008 + (i - 43008) = i by omega] at this
  by_cases h8 : i < 47104
  · have := allTree_sound chkCand639 11 45056 shard2_b8 (i - 45056) (by omega)
    rwa [show 45056 + (i - 45056) = i by omega] at this
  by_cases h9 : i < 49152
  · have := allTree_sound chkCand639 11 47104 shard2_b9 (i - 47104) (by omega)
    rwa [show 47104 + (i - 47104) = i by omega] at this
  by_cases h10 : i < 51200
  · have := allTree_sound chkCand639 11 49152 shard2_b10 (i - 49152) (by omega)
    rwa [show 49152 + (i - 49152) = i by omega] at this
  by_cases h11 : i < 53248
  · have := allTree_sound chkCand639 11 51200 shard2_b11 (i - 51200) (by omega)
    rwa [show 51200 + (i - 51200) = i by omega] at this
  by_cases h12 : i < 55296
  · have := allTree_sound chkCand639 11 53248 shard2_b12 (i - 53248) (by omega)
    rwa [show 53248 + (i - 53248) = i by omega] at this
  by_cases h13 : i < 57344
  · have := allTree_sound chkCand639 11 55296 shard2_b13 (i - 55296) (by omega)
    rwa [show 55296 + (i - 55296) = i by omega] at this
  omega

end SixHundredThirtyNinePlusShardTwoZeroPNT

end
