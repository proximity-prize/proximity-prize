import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

theorem shapeStats123_37_37_14 : triStatsFast 123 37 37 14 = (37980, 2675100, 885440) := by decide +kernel

private theorem shapeRank90_123_37_37_14_0 : triRankChunk 90 37 37 14 70 54 0 = 296930 := by decide +kernel
private theorem shapeRank90_123_37_37_14_1 : triRankChunk 90 37 37 14 54 0 296930 = 1002230 := by decide +kernel
theorem shapeRank90_123_37_37_14 : triRankFastB 90 123 37 37 14 = 1002230 := by
  apply triRankFastB_of_chunk
  rw [show 123 + 1 = 70 + 54 by decide, triRankChunk_add, Nat.zero_add, shapeRank90_123_37_37_14_0]
  exact shapeRank90_123_37_37_14_1

private def cML_shapeUG123_37_37_14_13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 269, 282, 294, 305, 315, 324, 332, 339, 345, 350, 354, 357, 359]
private def rIL_shapeUG123_37_37_14_13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352]
private theorem cMF_shapeUG123_37_37_14_13 : cFastB 37 37 14 160 37 37 = 360 := by decide +kernel
private theorem root_shapeUG123_37_37_14_13 : Nat.sqrt 360 = 18 := by decide +kernel
private theorem cm_shapeUG123_37_37_14_13 : buildCMid 37 37 14 160 (nmin (123 + 1) 37) 0 = cML_shapeUG123_37_37_14_13 := by decide +kernel
private theorem rl_shapeUG123_37_37_14_13 : buildRInf 13 360 200 1 = rIL_shapeUG123_37_37_14_13 := by decide +kernel
private theorem shapeUG123_37_37_14_13_0 : pluckerChunk 123 37 37 14 160 13 18 cML_shapeUG123_37_37_14_13 rIL_shapeUG123_37_37_14_13 360 26 171 0 0 = (170947, 2708166) := by decide +kernel
private theorem shapeUG123_37_37_14_13_1 : pluckerChunk 123 37 37 14 160 13 18 cML_shapeUG123_37_37_14_13 rIL_shapeUG123_37_37_14_13 360 26 145 170947 2708166 = (874878, 18340420) := by decide +kernel
private theorem shapeUG123_37_37_14_13_2 : pluckerChunk 123 37 37 14 160 13 18 cML_shapeUG123_37_37_14_13 rIL_shapeUG123_37_37_14_13 360 26 119 874878 18340420 = (1435932, 43542532) := by decide +kernel
private theorem shapeUG123_37_37_14_13_3 : pluckerChunk 123 37 37 14 160 13 18 cML_shapeUG123_37_37_14_13 rIL_shapeUG123_37_37_14_13 360 26 93 1435932 43542532 = (1753626, 65917612) := by decide +kernel
private theorem shapeUG123_37_37_14_13_4 : pluckerChunk 123 37 37 14 160 13 18 cML_shapeUG123_37_37_14_13 rIL_shapeUG123_37_37_14_13 360 26 67 1753626 65917612 = (1837890, 73830212) := by decide +kernel
private theorem shapeUG123_37_37_14_13_5 : pluckerChunk 123 37 37 14 160 13 18 cML_shapeUG123_37_37_14_13 rIL_shapeUG123_37_37_14_13 360 26 41 1837890 73830212 = (1838037, 73847614) := by decide +kernel
private theorem shapeUG123_37_37_14_13_6 : pluckerChunk 123 37 37 14 160 13 18 cML_shapeUG123_37_37_14_13 rIL_shapeUG123_37_37_14_13 360 26 15 1838037 73847614 = (1838037, 73847614) := by decide +kernel
private theorem shapeUG123_37_37_14_13_7 : pluckerChunk 123 37 37 14 160 13 18 cML_shapeUG123_37_37_14_13 rIL_shapeUG123_37_37_14_13 360 15 0 1838037 73847614 = (1838037, 73847614) := by decide +kernel
theorem shapeUG123_37_37_14_13 : pluckerUGFast 123 37 37 14 160 13 = (1838037, 73847614) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG123_37_37_14_13 root_shapeUG123_37_37_14_13 cm_shapeUG123_37_37_14_13 rl_shapeUG123_37_37_14_13
  rw [show 37 + 160 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, shapeUG123_37_37_14_13_0]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, shapeUG123_37_37_14_13_1]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, shapeUG123_37_37_14_13_2]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, shapeUG123_37_37_14_13_3]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, shapeUG123_37_37_14_13_4]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, shapeUG123_37_37_14_13_5]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, shapeUG123_37_37_14_13_6]
  exact shapeUG123_37_37_14_13_7

private def cML_shapeUG123_37_37_14_14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 269, 282, 294, 305, 315, 324, 332, 339, 345, 350, 354, 357, 359]
private def rIL_shapeUG123_37_37_14_14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335]
private theorem cMF_shapeUG123_37_37_14_14 : cFastB 37 37 14 160 37 37 = 360 := by decide +kernel
private theorem root_shapeUG123_37_37_14_14 : Nat.sqrt 360 = 18 := by decide +kernel
private theorem cm_shapeUG123_37_37_14_14 : buildCMid 37 37 14 160 (nmin (123 + 1) 37) 0 = cML_shapeUG123_37_37_14_14 := by decide +kernel
private theorem rl_shapeUG123_37_37_14_14 : buildRInf 14 360 200 1 = rIL_shapeUG123_37_37_14_14 := by decide +kernel
private theorem shapeUG123_37_37_14_14_0 : pluckerChunk 123 37 37 14 160 14 18 cML_shapeUG123_37_37_14_14 rIL_shapeUG123_37_37_14_14 360 26 171 0 0 = (169218, 2850042) := by decide +kernel
private theorem shapeUG123_37_37_14_14_1 : pluckerChunk 123 37 37 14 160 14 18 cML_shapeUG123_37_37_14_14 rIL_shapeUG123_37_37_14_14 360 26 145 169218 2850042 = (864294, 19016914) := by decide +kernel
private theorem shapeUG123_37_37_14_14_2 : pluckerChunk 123 37 37 14 160 14 18 cML_shapeUG123_37_37_14_14 rIL_shapeUG123_37_37_14_14 360 26 119 864294 19016914 = (1414844, 44364054) := by decide +kernel
private theorem shapeUG123_37_37_14_14_3 : pluckerChunk 123 37 37 14 160 14 18 cML_shapeUG123_37_37_14_14 rIL_shapeUG123_37_37_14_14 360 26 93 1414844 44364054 = (1722034, 66337954) := by decide +kernel
private theorem shapeUG123_37_37_14_14_4 : pluckerChunk 123 37 37 14 160 14 18 cML_shapeUG123_37_37_14_14 rIL_shapeUG123_37_37_14_14 360 26 67 1722034 66337954 = (1797949, 73535669) := by decide +kernel
private theorem shapeUG123_37_37_14_14_5 : pluckerChunk 123 37 37 14 160 14 18 cML_shapeUG123_37_37_14_14 rIL_shapeUG123_37_37_14_14 360 26 41 1797949 73535669 = (1797974, 73538679) := by decide +kernel
private theorem shapeUG123_37_37_14_14_6 : pluckerChunk 123 37 37 14 160 14 18 cML_shapeUG123_37_37_14_14 rIL_shapeUG123_37_37_14_14 360 26 15 1797974 73538679 = (1797974, 73538679) := by decide +kernel
private theorem shapeUG123_37_37_14_14_7 : pluckerChunk 123 37 37 14 160 14 18 cML_shapeUG123_37_37_14_14 rIL_shapeUG123_37_37_14_14 360 15 0 1797974 73538679 = (1797974, 73538679) := by decide +kernel
theorem shapeUG123_37_37_14_14 : pluckerUGFast 123 37 37 14 160 14 = (1797974, 73538679) := by
  apply pluckerUGFast_of_chunk cMF_shapeUG123_37_37_14_14 root_shapeUG123_37_37_14_14 cm_shapeUG123_37_37_14_14 rl_shapeUG123_37_37_14_14
  rw [show 37 + 160 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, shapeUG123_37_37_14_14_0]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, shapeUG123_37_37_14_14_1]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, shapeUG123_37_37_14_14_2]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, shapeUG123_37_37_14_14_3]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, shapeUG123_37_37_14_14_4]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, shapeUG123_37_37_14_14_5]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, shapeUG123_37_37_14_14_6]
  exact shapeUG123_37_37_14_14_7

end Koala7000.MiddleBanks
