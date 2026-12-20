import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats190_59_59_23 : triStatsFast 190 59 59 23 = (143412, 15667576, 5364660) := by decide +kernel

private theorem shapeRank140_190_59_59_23_0 : triRankChunk 140 59 59 23 70 121 0 = 473544 := by decide +kernel
private theorem shapeRank140_190_59_59_23_1 : triRankChunk 140 59 59 23 70 51 473544 = 3890875 := by decide +kernel
private theorem shapeRank140_190_59_59_23_2 : triRankChunk 140 59 59 23 51 0 3890875 = 5887209 := by decide +kernel
theorem shapeRank140_190_59_59_23 : triRankFastB 140 190 59 59 23 = 5887209 := by
  apply triRankFastB_of_chunk
  rw [show 190 + 1 = 70 + 121 by decide, triRankChunk_add, Nat.zero_add, shapeRank140_190_59_59_23_0]
  rw [show 121 = 70 + 51 by decide, triRankChunk_add, Nat.zero_add, shapeRank140_190_59_59_23_1]
  exact shapeRank140_190_59_59_23_2

private def cML_shapeUG190_59_59_23_15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 564, 588, 612, 635, 657, 678, 698, 717, 735, 752, 768, 783, 797, 810, 822, 833, 843, 852, 860, 867, 873, 878, 882, 885, 887]
private def rIL_shapeUG190_59_59_23_15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696, 729, 762, 796, 830, 865]
private theorem cMF_shapeUG190_59_59_23_15 : cFastB 59 59 23 249 59 59 = 888 := by decide +kernel
private theorem root_shapeUG190_59_59_23_15 : Nat.sqrt 888 = 29 := by decide +kernel
private theorem cm_shapeUG190_59_59_23_15 : buildCMid 59 59 23 249 (nmin (190 + 1) 59) 0 = cML_shapeUG190_59_59_23_15 := by decide +kernel
private theorem rl_shapeUG190_59_59_23_15 : buildRInf 15 888 200 1 = rIL_shapeUG190_59_59_23_15 := by decide +kernel
private theorem shapeUG190_59_59_23_15_0 : pluckerChunk 190 59 59 23 249 15 29 cML_shapeUG190_59_59_23_15 rIL_shapeUG190_59_59_23_15 888 26 282 0 0 = (283332, 5052060) := by decide +kernel
private theorem shapeUG190_59_59_23_15_1 : pluckerChunk 190 59 59 23 249 15 29 cML_shapeUG190_59_59_23_15 rIL_shapeUG190_59_59_23_15 888 26 256 283332 5052060 = (1935968, 38825987) := by decide +kernel
private theorem shapeUG190_59_59_23_15_2 : pluckerChunk 190 59 59 23 249 15 29 cML_shapeUG190_59_59_23_15 rIL_shapeUG190_59_59_23_15 888 26 230 1935968 38825987 = (4922553, 124751145) := by decide +kernel
private theorem shapeUG190_59_59_23_15_3 : pluckerChunk 190 59 59 23 249 15 29 cML_shapeUG190_59_59_23_15 rIL_shapeUG190_59_59_23_15 888 26 204 4922553 124751145 = (7433026, 256701131) := by decide +kernel
private theorem shapeUG190_59_59_23_15_4 : pluckerChunk 190 59 59 23 249 15 29 cML_shapeUG190_59_59_23_15 rIL_shapeUG190_59_59_23_15 888 26 178 7433026 256701131 = (9343246, 406640271) := by decide +kernel
private theorem shapeUG190_59_59_23_15_5 : pluckerChunk 190 59 59 23 249 15 29 cML_shapeUG190_59_59_23_15 rIL_shapeUG190_59_59_23_15 888 26 152 9343246 406640271 = (10653178, 543356851) := by decide +kernel
private theorem shapeUG190_59_59_23_15_6 : pluckerChunk 190 59 59 23 249 15 29 cML_shapeUG190_59_59_23_15 rIL_shapeUG190_59_59_23_15 888 26 126 10653178 543356851 = (11362972, 635654492) := by decide +kernel
private theorem shapeUG190_59_59_23_15_7 : pluckerChunk 190 59 59 23 249 15 29 cML_shapeUG190_59_59_23_15 rIL_shapeUG190_59_59_23_15 888 26 100 11362972 635654492 = (11542422, 663441834) := by decide +kernel
private theorem shapeUG190_59_59_23_15_8 : pluckerChunk 190 59 59 23 249 15 29 cML_shapeUG190_59_59_23_15 rIL_shapeUG190_59_59_23_15 888 26 74 11542422 663441834 = (11544106, 663745159) := by decide +kernel
private theorem shapeUG190_59_59_23_15_9 : pluckerChunk 190 59 59 23 249 15 29 cML_shapeUG190_59_59_23_15 rIL_shapeUG190_59_59_23_15 888 26 48 11544106 663745159 = (11544106, 663745159) := by decide +kernel
private theorem shapeUG190_59_59_23_15_10 : pluckerChunk 190 59 59 23 249 15 29 cML_shapeUG190_59_59_23_15 rIL_shapeUG190_59_59_23_15 888 26 22 11544106 663745159 = (11544106, 663745159) := by decide +kernel
private theorem shapeUG190_59_59_23_15_11 : pluckerChunk 190 59 59 23 249 15 29 cML_shapeUG190_59_59_23_15 rIL_shapeUG190_59_59_23_15 888 22 0 11544106 663745159 = (11544106, 663745159) := by decide +kernel
theorem shapeUG190_59_59_23_15 : pluckerUGFast 190 59 59 23 249 15 = (11544106, 663745159) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG190_59_59_23_15 root_shapeUG190_59_59_23_15 cm_shapeUG190_59_59_23_15 rl_shapeUG190_59_59_23_15
  rw [show 59 + 249 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, shapeUG190_59_59_23_15_0]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, shapeUG190_59_59_23_15_1]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, shapeUG190_59_59_23_15_2]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, shapeUG190_59_59_23_15_3]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, shapeUG190_59_59_23_15_4]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, shapeUG190_59_59_23_15_5]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, shapeUG190_59_59_23_15_6]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, shapeUG190_59_59_23_15_7]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, shapeUG190_59_59_23_15_8]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, shapeUG190_59_59_23_15_9]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, shapeUG190_59_59_23_15_10]
  exact shapeUG190_59_59_23_15_11

private def cML_shapeUG190_59_59_23_38 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 564, 588, 612, 635, 657, 678, 698, 717, 735, 752, 768, 783, 797, 810, 822, 833, 843, 852, 860, 867, 873, 878, 882, 885, 887]
private def rIL_shapeUG190_59_59_23_38 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867]
private theorem cMF_shapeUG190_59_59_23_38 : cFastB 59 59 23 249 59 59 = 888 := by decide +kernel
private theorem root_shapeUG190_59_59_23_38 : Nat.sqrt 888 = 29 := by decide +kernel
private theorem cm_shapeUG190_59_59_23_38 : buildCMid 59 59 23 249 (nmin (190 + 1) 59) 0 = cML_shapeUG190_59_59_23_38 := by decide +kernel
private theorem rl_shapeUG190_59_59_23_38 : buildRInf 38 888 200 1 = rIL_shapeUG190_59_59_23_38 := by decide +kernel
private theorem shapeUG190_59_59_23_38_0 : pluckerChunk 190 59 59 23 249 38 29 cML_shapeUG190_59_59_23_38 rIL_shapeUG190_59_59_23_38 888 26 282 0 0 = (243565, 9945655) := by decide +kernel
private theorem shapeUG190_59_59_23_38_1 : pluckerChunk 190 59 59 23 249 38 29 cML_shapeUG190_59_59_23_38 rIL_shapeUG190_59_59_23_38 888 26 256 243565 9945655 = (1642948, 70758635) := by decide +kernel
private theorem shapeUG190_59_59_23_38_2 : pluckerChunk 190 59 59 23 249 38 29 cML_shapeUG190_59_59_23_38 rIL_shapeUG190_59_59_23_38 888 26 230 1642948 70758635 = (4094357, 199777424) := by decide +kernel
private theorem shapeUG190_59_59_23_38_3 : pluckerChunk 190 59 59 23 249 38 29 cML_shapeUG190_59_59_23_38 rIL_shapeUG190_59_59_23_38 888 26 204 4094357 199777424 = (6032293, 349897914) := by decide +kernel
private theorem shapeUG190_59_59_23_38_4 : pluckerChunk 190 59 59 23 249 38 29 cML_shapeUG190_59_59_23_38 rIL_shapeUG190_59_59_23_38 888 26 178 6032293 349897914 = (7369941, 488237076) := by decide +kernel
private theorem shapeUG190_59_59_23_38_5 : pluckerChunk 190 59 59 23 249 38 29 cML_shapeUG190_59_59_23_38 rIL_shapeUG190_59_59_23_38 888 26 152 7369941 488237076 = (8107317, 583580220) := by decide +kernel
private theorem shapeUG190_59_59_23_38_6 : pluckerChunk 190 59 59 23 249 38 29 cML_shapeUG190_59_59_23_38 rIL_shapeUG190_59_59_23_38 888 26 126 8107317 583580220 = (8294998, 612571680) := by decide +kernel
private theorem shapeUG190_59_59_23_38_7 : pluckerChunk 190 59 59 23 249 38 29 cML_shapeUG190_59_59_23_38 rIL_shapeUG190_59_59_23_38 888 26 100 8294998 612571680 = (8295702, 612699902) := by decide +kernel
private theorem shapeUG190_59_59_23_38_8 : pluckerChunk 190 59 59 23 249 38 29 cML_shapeUG190_59_59_23_38 rIL_shapeUG190_59_59_23_38 888 26 74 8295702 612699902 = (8295702, 612699902) := by decide +kernel
private theorem shapeUG190_59_59_23_38_9 : pluckerChunk 190 59 59 23 249 38 29 cML_shapeUG190_59_59_23_38 rIL_shapeUG190_59_59_23_38 888 26 48 8295702 612699902 = (8295702, 612699902) := by decide +kernel
private theorem shapeUG190_59_59_23_38_10 : pluckerChunk 190 59 59 23 249 38 29 cML_shapeUG190_59_59_23_38 rIL_shapeUG190_59_59_23_38 888 26 22 8295702 612699902 = (8295702, 612699902) := by decide +kernel
private theorem shapeUG190_59_59_23_38_11 : pluckerChunk 190 59 59 23 249 38 29 cML_shapeUG190_59_59_23_38 rIL_shapeUG190_59_59_23_38 888 22 0 8295702 612699902 = (8295702, 612699902) := by decide +kernel
theorem shapeUG190_59_59_23_38 : pluckerUGFast 190 59 59 23 249 38 = (8295702, 612699902) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG190_59_59_23_38 root_shapeUG190_59_59_23_38 cm_shapeUG190_59_59_23_38 rl_shapeUG190_59_59_23_38
  rw [show 59 + 249 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, shapeUG190_59_59_23_38_0]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, shapeUG190_59_59_23_38_1]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, shapeUG190_59_59_23_38_2]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, shapeUG190_59_59_23_38_3]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, shapeUG190_59_59_23_38_4]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, shapeUG190_59_59_23_38_5]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, shapeUG190_59_59_23_38_6]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, shapeUG190_59_59_23_38_7]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, shapeUG190_59_59_23_38_8]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, shapeUG190_59_59_23_38_9]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, shapeUG190_59_59_23_38_10]
  exact shapeUG190_59_59_23_38_11

end Koala7000.MiddleBanks
