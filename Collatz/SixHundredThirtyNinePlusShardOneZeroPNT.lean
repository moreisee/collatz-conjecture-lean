module

public import Collatz.DirectReturnSixHundredOneToSixHundredFortyNineEngineZeroPNT

/-! # `639x + 1` (`k ∈ {122, 244}`) 2-Adic Truncated Macro Drift `shard1`: `i ∈ [0..28671]` -/

@[expose] public section

namespace SixHundredThirtyNinePlusShardOneZeroPNT

open DirectReturnSixHundredOneToSixHundredFortyNineEngineZeroPNT

private lemma shard1_b0 : allTree chkCand639 11 0 = true := by decide
private lemma shard1_b1 : allTree chkCand639 11 2048 = true := by decide
private lemma shard1_b2 : allTree chkCand639 11 4096 = true := by decide
private lemma shard1_b3 : allTree chkCand639 11 6144 = true := by decide
private lemma shard1_b4 : allTree chkCand639 11 8192 = true := by decide
private lemma shard1_b5 : allTree chkCand639 11 10240 = true := by decide
private lemma shard1_b6 : allTree chkCand639 11 12288 = true := by decide
private lemma shard1_b7 : allTree chkCand639 11 14336 = true := by decide
private lemma shard1_b8 : allTree chkCand639 11 16384 = true := by decide
private lemma shard1_b9 : allTree chkCand639 11 18432 = true := by decide
private lemma shard1_b10 : allTree chkCand639 11 20480 = true := by decide
private lemma shard1_b11 : allTree chkCand639 11 22528 = true := by decide
private lemma shard1_b12 : allTree chkCand639 11 24576 = true := by decide
private lemma shard1_b13 : allTree chkCand639 11 26624 = true := by decide

theorem shard1_all_ok : ∀ i : ℕ, 0 ≤ i → i < 28672 → chkCand639 i = true := by
  intro i hi_lo hi_hi
  by_cases h0 : i < 2048
  · have := allTree_sound chkCand639 11 0 shard1_b0 (i - 0) (by omega)
    rwa [show 0 + (i - 0) = i by omega] at this
  by_cases h1 : i < 4096
  · have := allTree_sound chkCand639 11 2048 shard1_b1 (i - 2048) (by omega)
    rwa [show 2048 + (i - 2048) = i by omega] at this
  by_cases h2 : i < 6144
  · have := allTree_sound chkCand639 11 4096 shard1_b2 (i - 4096) (by omega)
    rwa [show 4096 + (i - 4096) = i by omega] at this
  by_cases h3 : i < 8192
  · have := allTree_sound chkCand639 11 6144 shard1_b3 (i - 6144) (by omega)
    rwa [show 6144 + (i - 6144) = i by omega] at this
  by_cases h4 : i < 10240
  · have := allTree_sound chkCand639 11 8192 shard1_b4 (i - 8192) (by omega)
    rwa [show 8192 + (i - 8192) = i by omega] at this
  by_cases h5 : i < 12288
  · have := allTree_sound chkCand639 11 10240 shard1_b5 (i - 10240) (by omega)
    rwa [show 10240 + (i - 10240) = i by omega] at this
  by_cases h6 : i < 14336
  · have := allTree_sound chkCand639 11 12288 shard1_b6 (i - 12288) (by omega)
    rwa [show 12288 + (i - 12288) = i by omega] at this
  by_cases h7 : i < 16384
  · have := allTree_sound chkCand639 11 14336 shard1_b7 (i - 14336) (by omega)
    rwa [show 14336 + (i - 14336) = i by omega] at this
  by_cases h8 : i < 18432
  · have := allTree_sound chkCand639 11 16384 shard1_b8 (i - 16384) (by omega)
    rwa [show 16384 + (i - 16384) = i by omega] at this
  by_cases h9 : i < 20480
  · have := allTree_sound chkCand639 11 18432 shard1_b9 (i - 18432) (by omega)
    rwa [show 18432 + (i - 18432) = i by omega] at this
  by_cases h10 : i < 22528
  · have := allTree_sound chkCand639 11 20480 shard1_b10 (i - 20480) (by omega)
    rwa [show 20480 + (i - 20480) = i by omega] at this
  by_cases h11 : i < 24576
  · have := allTree_sound chkCand639 11 22528 shard1_b11 (i - 22528) (by omega)
    rwa [show 22528 + (i - 22528) = i by omega] at this
  by_cases h12 : i < 26624
  · have := allTree_sound chkCand639 11 24576 shard1_b12 (i - 24576) (by omega)
    rwa [show 24576 + (i - 24576) = i by omega] at this
  by_cases h13 : i < 28672
  · have := allTree_sound chkCand639 11 26624 shard1_b13 (i - 26624) (by omega)
    rwa [show 26624 + (i - 26624) = i by omega] at this
  omega

end SixHundredThirtyNinePlusShardOneZeroPNT

end
