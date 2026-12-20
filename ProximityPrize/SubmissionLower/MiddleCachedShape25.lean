import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats195_61_61_28 : triStatsFast 195 61 61 28 = (163183, 18316922, 6425791) := by decide +kernel

private theorem shapeRank143_195_61_61_28_0 : triRankChunk 143 61 61 28 70 126 0 = 499135 := by decide +kernel
private theorem shapeRank143_195_61_61_28_1 : triRankChunk 143 61 61 28 70 56 499135 = 4178254 := by decide +kernel
private theorem shapeRank143_195_61_61_28_2 : triRankChunk 143 61 61 28 56 0 4178254 = 6783811 := by decide +kernel
theorem shapeRank143_195_61_61_28 : triRankFastB 143 195 61 61 28 = 6783811 := by
  apply triRankFastB_of_chunk
  rw [show 195 + 1 = 70 + 126 by decide, triRankChunk_add, Nat.zero_add, shapeRank143_195_61_61_28_0]
  rw [show 126 = 70 + 56 by decide, triRankChunk_add, Nat.zero_add, shapeRank143_195_61_61_28_1]
  exact shapeRank143_195_61_61_28_2

private def cML_shapeUG195_61_61_28_15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 608, 635, 661, 686, 710, 733, 755, 776, 796, 815, 833, 850, 866, 881, 895, 908, 920, 931, 941, 950, 958, 965, 971, 976, 980, 983, 985]
private def rIL_shapeUG195_61_61_28_15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696, 729, 762, 796, 830, 865, 900, 936, 972]
private theorem cMF_shapeUG195_61_61_28_15 : cFastB 61 61 28 256 61 61 = 986 := by decide +kernel
private theorem root_shapeUG195_61_61_28_15 : Nat.sqrt 986 = 31 := by decide +kernel
private theorem cm_shapeUG195_61_61_28_15 : buildCMid 61 61 28 256 (nmin (195 + 1) 61) 0 = cML_shapeUG195_61_61_28_15 := by decide +kernel
private theorem rl_shapeUG195_61_61_28_15 : buildRInf 15 986 200 1 = rIL_shapeUG195_61_61_28_15 := by decide +kernel
private theorem shapeUG195_61_61_28_15_0 : pluckerChunk 195 61 61 28 256 15 31 cML_shapeUG195_61_61_28_15 rIL_shapeUG195_61_61_28_15 986 26 291 0 0 = (291977, 5206060) := by decide +kernel
private theorem shapeUG195_61_61_28_15_1 : pluckerChunk 195 61 61 28 256 15 31 cML_shapeUG195_61_61_28_15 rIL_shapeUG195_61_61_28_15 986 26 265 291977 5206060 = (2001789, 40116552) := by decide +kernel
private theorem shapeUG195_61_61_28_15_2 : pluckerChunk 195 61 61 28 256 15 31 cML_shapeUG195_61_61_28_15 rIL_shapeUG195_61_61_28_15 986 26 239 2001789 40116552 = (5386312, 132291527) := by decide +kernel
private theorem shapeUG195_61_61_28_15_3 : pluckerChunk 195 61 61 28 256 15 31 cML_shapeUG195_61_61_28_15 rIL_shapeUG195_61_61_28_15 986 26 213 5386312 132291527 = (8343162, 279918282) := by decide +kernel
private theorem shapeUG195_61_61_28_15_4 : pluckerChunk 195 61 61 28 256 15 31 cML_shapeUG195_61_61_28_15 rIL_shapeUG195_61_61_28_15 986 26 187 8343162 279918282 = (10633892, 453639349) := by decide +kernel
private theorem shapeUG195_61_61_28_15_5 : pluckerChunk 195 61 61 28 256 15 31 cML_shapeUG195_61_61_28_15 rIL_shapeUG195_61_61_28_15 986 26 161 10633892 453639349 = (12258086, 618836732) := by decide +kernel
private theorem shapeUG195_61_61_28_15_6 : pluckerChunk 195 61 61 28 256 15 31 cML_shapeUG195_61_61_28_15 rIL_shapeUG195_61_61_28_15 986 26 135 12258086 618836732 = (13215745, 740850574) := by decide +kernel
private theorem shapeUG195_61_61_28_15_7 : pluckerChunk 195 61 61 28 256 15 31 cML_shapeUG195_61_61_28_15 rIL_shapeUG195_61_61_28_15 986 26 109 13215745 740850574 = (13544281, 790937107) := by decide +kernel
private theorem shapeUG195_61_61_28_15_8 : pluckerChunk 195 61 61 28 256 15 31 cML_shapeUG195_61_61_28_15 rIL_shapeUG195_61_61_28_15 986 26 83 13544281 790937107 = (13561550, 793981613) := by decide +kernel
private theorem shapeUG195_61_61_28_15_9 : pluckerChunk 195 61 61 28 256 15 31 cML_shapeUG195_61_61_28_15 rIL_shapeUG195_61_61_28_15 986 26 57 13561550 793981613 = (13561550, 793981613) := by decide +kernel
private theorem shapeUG195_61_61_28_15_10 : pluckerChunk 195 61 61 28 256 15 31 cML_shapeUG195_61_61_28_15 rIL_shapeUG195_61_61_28_15 986 26 31 13561550 793981613 = (13561550, 793981613) := by decide +kernel
private theorem shapeUG195_61_61_28_15_11 : pluckerChunk 195 61 61 28 256 15 31 cML_shapeUG195_61_61_28_15 rIL_shapeUG195_61_61_28_15 986 26 5 13561550 793981613 = (13561550, 793981613) := by decide +kernel
private theorem shapeUG195_61_61_28_15_12 : pluckerChunk 195 61 61 28 256 15 31 cML_shapeUG195_61_61_28_15 rIL_shapeUG195_61_61_28_15 986 5 0 13561550 793981613 = (13561550, 793981613) := by decide +kernel
theorem shapeUG195_61_61_28_15 : pluckerUGFast 195 61 61 28 256 15 = (13561550, 793981613) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG195_61_61_28_15 root_shapeUG195_61_61_28_15 cm_shapeUG195_61_61_28_15 rl_shapeUG195_61_61_28_15
  rw [show 61 + 256 = 26 + 291 by decide, pluckerChunk_add, Nat.zero_add, shapeUG195_61_61_28_15_0]
  rw [show 291 = 26 + 265 by decide, pluckerChunk_add, Nat.zero_add, shapeUG195_61_61_28_15_1]
  rw [show 265 = 26 + 239 by decide, pluckerChunk_add, Nat.zero_add, shapeUG195_61_61_28_15_2]
  rw [show 239 = 26 + 213 by decide, pluckerChunk_add, Nat.zero_add, shapeUG195_61_61_28_15_3]
  rw [show 213 = 26 + 187 by decide, pluckerChunk_add, Nat.zero_add, shapeUG195_61_61_28_15_4]
  rw [show 187 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, shapeUG195_61_61_28_15_5]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, shapeUG195_61_61_28_15_6]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, shapeUG195_61_61_28_15_7]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, shapeUG195_61_61_28_15_8]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, shapeUG195_61_61_28_15_9]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, shapeUG195_61_61_28_15_10]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, shapeUG195_61_61_28_15_11]
  exact shapeUG195_61_61_28_15_12

private def cML_shapeUG195_61_61_28_45 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 608, 635, 661, 686, 710, 733, 755, 776, 796, 815, 833, 850, 866, 881, 895, 908, 920, 931, 941, 950, 958, 965, 971, 976, 980, 983, 985]
private def rIL_shapeUG195_61_61_28_45 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972]
private theorem cMF_shapeUG195_61_61_28_45 : cFastB 61 61 28 256 61 61 = 986 := by decide +kernel
private theorem root_shapeUG195_61_61_28_45 : Nat.sqrt 986 = 31 := by decide +kernel
private theorem cm_shapeUG195_61_61_28_45 : buildCMid 61 61 28 256 (nmin (195 + 1) 61) 0 = cML_shapeUG195_61_61_28_45 := by decide +kernel
private theorem rl_shapeUG195_61_61_28_45 : buildRInf 45 986 200 1 = rIL_shapeUG195_61_61_28_45 := by decide +kernel
private theorem shapeUG195_61_61_28_45_0 : pluckerChunk 195 61 61 28 256 45 31 cML_shapeUG195_61_61_28_45 rIL_shapeUG195_61_61_28_45 986 26 291 0 0 = (240107, 11485270) := by decide +kernel
private theorem shapeUG195_61_61_28_45_1 : pluckerChunk 195 61 61 28 256 45 31 cML_shapeUG195_61_61_28_45 rIL_shapeUG195_61_61_28_45 986 26 265 240107 11485270 = (1619199, 81052332) := by decide +kernel
private theorem shapeUG195_61_61_28_45_2 : pluckerChunk 195 61 61 28 256 45 31 cML_shapeUG195_61_61_28_45 rIL_shapeUG195_61_61_28_45 986 26 239 1619199 81052332 = (4252218, 234040607) := by decide +kernel
private theorem shapeUG195_61_61_28_45_3 : pluckerChunk 195 61 61 28 256 45 31 cML_shapeUG195_61_61_28_45 rIL_shapeUG195_61_61_28_45 986 26 213 4252218 234040607 = (6384322, 409329188) := by decide +kernel
private theorem shapeUG195_61_61_28_45_4 : pluckerChunk 195 61 61 28 256 45 31 cML_shapeUG195_61_61_28_45 rIL_shapeUG195_61_61_28_45 986 26 187 6384322 409329188 = (7849890, 567845533) := by decide +kernel
private theorem shapeUG195_61_61_28_45_5 : pluckerChunk 195 61 61 28 256 45 31 cML_shapeUG195_61_61_28_45 rIL_shapeUG195_61_61_28_45 986 26 161 7849890 567845533 = (8649003, 674938378) := by decide +kernel
private theorem shapeUG195_61_61_28_45_6 : pluckerChunk 195 61 61 28 256 45 31 cML_shapeUG195_61_61_28_45 rIL_shapeUG195_61_61_28_45 986 26 135 8649003 674938378 = (8846954, 706442924) := by decide +kernel
private theorem shapeUG195_61_61_28_45_7 : pluckerChunk 195 61 61 28 256 45 31 cML_shapeUG195_61_61_28_45 rIL_shapeUG195_61_61_28_45 986 26 109 8846954 706442924 = (8847618, 706567245) := by decide +kernel
private theorem shapeUG195_61_61_28_45_8 : pluckerChunk 195 61 61 28 256 45 31 cML_shapeUG195_61_61_28_45 rIL_shapeUG195_61_61_28_45 986 26 83 8847618 706567245 = (8847618, 706567245) := by decide +kernel
private theorem shapeUG195_61_61_28_45_9 : pluckerChunk 195 61 61 28 256 45 31 cML_shapeUG195_61_61_28_45 rIL_shapeUG195_61_61_28_45 986 26 57 8847618 706567245 = (8847618, 706567245) := by decide +kernel
private theorem shapeUG195_61_61_28_45_10 : pluckerChunk 195 61 61 28 256 45 31 cML_shapeUG195_61_61_28_45 rIL_shapeUG195_61_61_28_45 986 26 31 8847618 706567245 = (8847618, 706567245) := by decide +kernel
private theorem shapeUG195_61_61_28_45_11 : pluckerChunk 195 61 61 28 256 45 31 cML_shapeUG195_61_61_28_45 rIL_shapeUG195_61_61_28_45 986 26 5 8847618 706567245 = (8847618, 706567245) := by decide +kernel
private theorem shapeUG195_61_61_28_45_12 : pluckerChunk 195 61 61 28 256 45 31 cML_shapeUG195_61_61_28_45 rIL_shapeUG195_61_61_28_45 986 5 0 8847618 706567245 = (8847618, 706567245) := by decide +kernel
theorem shapeUG195_61_61_28_45 : pluckerUGFast 195 61 61 28 256 45 = (8847618, 706567245) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG195_61_61_28_45 root_shapeUG195_61_61_28_45 cm_shapeUG195_61_61_28_45 rl_shapeUG195_61_61_28_45
  rw [show 61 + 256 = 26 + 291 by decide, pluckerChunk_add, Nat.zero_add, shapeUG195_61_61_28_45_0]
  rw [show 291 = 26 + 265 by decide, pluckerChunk_add, Nat.zero_add, shapeUG195_61_61_28_45_1]
  rw [show 265 = 26 + 239 by decide, pluckerChunk_add, Nat.zero_add, shapeUG195_61_61_28_45_2]
  rw [show 239 = 26 + 213 by decide, pluckerChunk_add, Nat.zero_add, shapeUG195_61_61_28_45_3]
  rw [show 213 = 26 + 187 by decide, pluckerChunk_add, Nat.zero_add, shapeUG195_61_61_28_45_4]
  rw [show 187 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, shapeUG195_61_61_28_45_5]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, shapeUG195_61_61_28_45_6]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, shapeUG195_61_61_28_45_7]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, shapeUG195_61_61_28_45_8]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, shapeUG195_61_61_28_45_9]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, shapeUG195_61_61_28_45_10]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, shapeUG195_61_61_28_45_11]
  exact shapeUG195_61_61_28_45_12

end Koala7000.MiddleBanks
