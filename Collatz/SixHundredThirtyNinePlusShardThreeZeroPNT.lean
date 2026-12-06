module

public import Collatz.DirectReturnSixHundredOneToSixHundredFortyNineEngineZeroPNT

/-! # `639x + 1` (`k ∈ {122, 244}`) 2-Adic Truncated Macro Drift `shard3`: `i ∈ [57344..86015]` -/

@[expose] public section

namespace SixHundredThirtyNinePlusShardThreeZeroPNT

open DirectReturnSixHundredOneToSixHundredFortyNineEngineZeroPNT

private lemma shard3_b0 : allTree chkCand639 11 57344 = true := by decide
private lemma shard3_b1 : allTree chkCand639 11 59392 = true := by decide
private lemma shard3_b2 : allTree chkCand639 11 61440 = true := by decide
private lemma shard3_b3 : allTree chkCand639 11 63488 = true := by decide
private lemma shard3_b4 : allTree chkCand639 11 65536 = true := by decide
private lemma shard3_b5 : allTree chkCand639 11 67584 = true := by decide
private lemma shard3_b6 : allTree chkCand639 11 69632 = true := by decide
private lemma shard3_b7 : allTree chkCand639 11 71680 = true := by decide
private lemma shard3_b8 : allTree chkCand639 11 73728 = true := by decide
private lemma shard3_b9 : allTree chkCand639 11 75776 = true := by decide
private lemma shard3_b10 : allTree chkCand639 11 77824 = true := by decide
private lemma shard3_b11 : allTree chkCand639 11 79872 = true := by decide
private lemma shard3_b12 : allTree chkCand639 11 81920 = true := by decide
private lemma shard3_b13 : allTree chkCand639 11 83968 = true := by decide

theorem shard3_all_ok : ∀ i : ℕ, 57344 ≤ i → i < 86016 → chkCand639 i = true := by
  intro i hi_lo hi_hi
  by_cases h0 : i < 59392
  · have := allTree_sound chkCand639 11 57344 shard3_b0 (i - 57344) (by omega)
    rwa [show 57344 + (i - 57344) = i by omega] at this
  by_cases h1 : i < 61440
  · have := allTree_sound chkCand639 11 59392 shard3_b1 (i - 59392) (by omega)
    rwa [show 59392 + (i - 59392) = i by omega] at this
  by_cases h2 : i < 63488
  · have := allTree_sound chkCand639 11 61440 shard3_b2 (i - 61440) (by omega)
    rwa [show 61440 + (i - 61440) = i by omega] at this
  by_cases h3 : i < 65536
  · have := allTree_sound chkCand639 11 63488 shard3_b3 (i - 63488) (by omega)
    rwa [show 63488 + (i - 63488) = i by omega] at this
  by_cases h4 : i < 67584
  · have := allTree_sound chkCand639 11 65536 shard3_b4 (i - 65536) (by omega)
    rwa [show 65536 + (i - 65536) = i by omega] at this
  by_cases h5 : i < 69632
  · have := allTree_sound chkCand639 11 67584 shard3_b5 (i - 67584) (by omega)
    rwa [show 67584 + (i - 67584) = i by omega] at this
  by_cases h6 : i < 71680
  · have := allTree_sound chkCand639 11 69632 shard3_b6 (i - 69632) (by omega)
    rwa [show 69632 + (i - 69632) = i by omega] at this
  by_cases h7 : i < 73728
  · have := allTree_sound chkCand639 11 71680 shard3_b7 (i - 71680) (by omega)
    rwa [show 71680 + (i - 71680) = i by omega] at this
  by_cases h8 : i < 75776
  · have := allTree_sound chkCand639 11 73728 shard3_b8 (i - 73728) (by omega)
    rwa [show 73728 + (i - 73728) = i by omega] at this
  by_cases h9 : i < 77824
  · have := allTree_sound chkCand639 11 75776 shard3_b9 (i - 75776) (by omega)
    rwa [show 75776 + (i - 75776) = i by omega] at this
  by_cases h10 : i < 79872
  · have := allTree_sound chkCand639 11 77824 shard3_b10 (i - 77824) (by omega)
    rwa [show 77824 + (i - 77824) = i by omega] at this
  by_cases h11 : i < 81920
  · have := allTree_sound chkCand639 11 79872 shard3_b11 (i - 79872) (by omega)
    rwa [show 79872 + (i - 79872) = i by omega] at this
  by_cases h12 : i < 83968
  · have := allTree_sound chkCand639 11 81920 shard3_b12 (i - 81920) (by omega)
    rwa [show 81920 + (i - 81920) = i by omega] at this
  by_cases h13 : i < 86016
  · have := allTree_sound chkCand639 11 83968 shard3_b13 (i - 83968) (by omega)
    rwa [show 83968 + (i - 83968) = i by omega] at this
  omega

end SixHundredThirtyNinePlusShardThreeZeroPNT

end
