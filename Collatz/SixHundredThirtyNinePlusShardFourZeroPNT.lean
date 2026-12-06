module

public import Collatz.DirectReturnSixHundredOneToSixHundredFortyNineEngineZeroPNT

/-! # `639x + 1` (`k ∈ {122, 244}`) 2-Adic Truncated Macro Drift `shard4`: `i ∈ [86016..110719]` -/

@[expose] public section

namespace SixHundredThirtyNinePlusShardFourZeroPNT

open DirectReturnSixHundredOneToSixHundredFortyNineEngineZeroPNT

private lemma shard4_b0 : allTree chkCand639 11 86016 = true := by decide
private lemma shard4_b1 : allTree chkCand639 11 88064 = true := by decide
private lemma shard4_b2 : allTree chkCand639 11 90112 = true := by decide
private lemma shard4_b3 : allTree chkCand639 11 92160 = true := by decide
private lemma shard4_b4 : allTree chkCand639 11 94208 = true := by decide
private lemma shard4_b5 : allTree chkCand639 11 96256 = true := by decide
private lemma shard4_b6 : allTree chkCand639 11 98304 = true := by decide
private lemma shard4_b7 : allTree chkCand639 11 100352 = true := by decide
private lemma shard4_b8 : allTree chkCand639 11 102400 = true := by decide
private lemma shard4_b9 : allTree chkCand639 11 104448 = true := by decide
private lemma shard4_b10 : allTree chkCand639 11 106496 = true := by decide
private lemma shard4_b11 : allTree chkCand639 11 108544 = true := by decide
private lemma shard4_tail : allTree chkCand639 7 110592 = true := by decide

theorem shard4_all_ok : ∀ i : ℕ, 86016 ≤ i → i < 110720 → chkCand639 i = true := by
  intro i hi_lo hi_hi
  by_cases h0 : i < 88064
  · have := allTree_sound chkCand639 11 86016 shard4_b0 (i - 86016) (by omega)
    rwa [show 86016 + (i - 86016) = i by omega] at this
  by_cases h1 : i < 90112
  · have := allTree_sound chkCand639 11 88064 shard4_b1 (i - 88064) (by omega)
    rwa [show 88064 + (i - 88064) = i by omega] at this
  by_cases h2 : i < 92160
  · have := allTree_sound chkCand639 11 90112 shard4_b2 (i - 90112) (by omega)
    rwa [show 90112 + (i - 90112) = i by omega] at this
  by_cases h3 : i < 94208
  · have := allTree_sound chkCand639 11 92160 shard4_b3 (i - 92160) (by omega)
    rwa [show 92160 + (i - 92160) = i by omega] at this
  by_cases h4 : i < 96256
  · have := allTree_sound chkCand639 11 94208 shard4_b4 (i - 94208) (by omega)
    rwa [show 94208 + (i - 94208) = i by omega] at this
  by_cases h5 : i < 98304
  · have := allTree_sound chkCand639 11 96256 shard4_b5 (i - 96256) (by omega)
    rwa [show 96256 + (i - 96256) = i by omega] at this
  by_cases h6 : i < 100352
  · have := allTree_sound chkCand639 11 98304 shard4_b6 (i - 98304) (by omega)
    rwa [show 98304 + (i - 98304) = i by omega] at this
  by_cases h7 : i < 102400
  · have := allTree_sound chkCand639 11 100352 shard4_b7 (i - 100352) (by omega)
    rwa [show 100352 + (i - 100352) = i by omega] at this
  by_cases h8 : i < 104448
  · have := allTree_sound chkCand639 11 102400 shard4_b8 (i - 102400) (by omega)
    rwa [show 102400 + (i - 102400) = i by omega] at this
  by_cases h9 : i < 106496
  · have := allTree_sound chkCand639 11 104448 shard4_b9 (i - 104448) (by omega)
    rwa [show 104448 + (i - 104448) = i by omega] at this
  by_cases h10 : i < 108544
  · have := allTree_sound chkCand639 11 106496 shard4_b10 (i - 106496) (by omega)
    rwa [show 106496 + (i - 106496) = i by omega] at this
  by_cases h11 : i < 110592
  · have := allTree_sound chkCand639 11 108544 shard4_b11 (i - 108544) (by omega)
    rwa [show 108544 + (i - 108544) = i by omega] at this
  have := allTree_sound chkCand639 7 110592 shard4_tail (i - 110592) (by omega)
  rwa [show 110592 + (i - 110592) = i by omega] at this

end SixHundredThirtyNinePlusShardFourZeroPNT

end
