import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

def win6 : WindowCert :=
  { lo := 2951, hi := 3100
    ones := ![
    ⟨98, 133, 42, 41, 18, 0, 75642⟩,
    ⟨109, 148, 47, 46, 21, 1, 66090⟩,
    ⟨124, 168, 54, 53, 24, 2, 4250⟩,
    ⟨147, 200, 64, 63, 29, 3, 1381⟩,
    ⟨142, 193, 62, 61, 28, 4, 15688⟩,
    ⟨154, 209, 67, 66, 29, 5, 15491⟩,
    ⟨162, 220, 71, 70, 32, 6, 20234⟩,
    ⟨177, 241, 76, 76, 31, 7, 247087⟩,
    ⟨219, 298, 96, 95, 42, 12, 43589⟩
    ]
    h0 := ⟨36, 49, 14, 14, 6, 1, 75⟩
    h1 := ⟨108, 147, 46, 46, 20, 14, 149⟩ }

-- Window 6, o0
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 322, 339, 355, 370, 384, 397, 409, 420, 430, 439, 447, 454, 460, 465, 469, 472]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441, 462]
private theorem hMF_o0 : cFastB 42 41 18 175 41 42 = 474 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 474 = 21 := by decide +kernel
private theorem hML_o0 : buildCMid 42 41 18 175 (nmin (133 + 1) 41) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 474 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 133 42 41 18 = (53583, 4105450, 1438616) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 98 42 41 18 80 54 0 = 564302 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 98 42 41 18 54 0 564302 = 1539346 := by decide +kernel
private theorem hTR_o0 : triRankFastB 98 133 42 41 18 = 1539346 := by
  apply triRankFastB_of_chunk
  rw [show 133 + 1 = 80 + 54 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 133 42 41 18 175 0 21 cML_o0 rIL_o0 474 40 177 0 0 = (686657, 2768731) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 133 42 41 18 175 0 21 cML_o0 rIL_o0 474 40 137 686657 2768731 = (2522558, 30961701) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 133 42 41 18 175 0 21 cML_o0 rIL_o0 474 40 97 2522558 30961701 = (3679913, 88390227) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 133 42 41 18 175 0 21 cML_o0 rIL_o0 474 40 57 3679913 88390227 = (4091613, 123731411) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 133 42 41 18 175 0 21 cML_o0 rIL_o0 474 40 17 4091613 123731411 = (4104029, 125173759) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 133 42 41 18 175 0 21 cML_o0 rIL_o0 474 17 0 4104029 125173759 = (4104029, 125173759) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 133 42 41 18 175 0 = (4104029, 125173759) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 42 + 175 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  exact hPK_o0_5
private theorem row_o0_ok : rowCheck win6.lo win6.hi 1 (win6.ones 0) = true := by
  change rowCheck 2951 3100 1 ⟨98, 133, 42, 41, 18, 0, 75642⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Window 6, o1
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 384, 404, 423, 441, 458, 474, 489, 503, 516, 528, 539, 549, 558, 566, 573, 579, 584, 588, 591]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573]
private theorem hMF_o1 : cFastB 47 46 21 195 46 47 = 593 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 593 = 24 := by decide +kernel
private theorem hML_o1 : buildCMid 47 46 21 195 (nmin (148 + 1) 46) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 593 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 148 47 46 21 = (74445, 6352488, 2247599) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 109 47 46 21 80 69 0 = 633744 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 109 47 46 21 69 0 633744 = 2372107 := by decide +kernel
private theorem hTR_o1 : triRankFastB 109 148 47 46 21 = 2372107 := by
  apply triRankFastB_of_chunk
  rw [show 148 + 1 = 80 + 69 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 148 47 46 21 195 1 24 cML_o1 rIL_o1 593 40 202 0 0 = (770301, 3870018) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 148 47 46 21 195 1 24 cML_o1 rIL_o1 593 40 162 770301 3870018 = (3334923, 41063892) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 148 47 46 21 195 1 24 cML_o1 rIL_o1 593 40 122 3334923 41063892 = (5154117, 126444706) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 148 47 46 21 195 1 24 cML_o1 rIL_o1 593 40 82 5154117 126444706 = (6026007, 200415155) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 148 47 46 21 195 1 24 cML_o1 rIL_o1 593 40 42 6026007 200415155 = (6145751, 214398700) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 148 47 46 21 195 1 24 cML_o1 rIL_o1 593 40 2 6145751 214398700 = (6145751, 214398700) := by decide +kernel
private theorem hPK_o1_6 : pluckerChunk 148 47 46 21 195 1 24 cML_o1 rIL_o1 593 2 0 6145751 214398700 = (6145751, 214398700) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 148 47 46 21 195 1 = (6145751, 214398700) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 47 + 195 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_5]
  exact hPK_o1_6
private theorem row_o1_ok : rowCheck win6.lo win6.hi 1 (win6.ones 1) = true := by
  change rowCheck 2951 3100 1 ⟨109, 148, 47, 46, 21, 1, 66090⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Window 6, o2
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 499, 522, 544, 565, 585, 604, 622, 639, 655, 670, 684, 697, 709, 720, 730, 739, 747, 754, 760, 765, 769, 772]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747]
private theorem hMF_o2 : cFastB 54 53 24 222 53 54 = 774 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 774 = 27 := by decide +kernel
private theorem hML_o2 : buildCMid 54 53 24 222 (nmin (168 + 1) 53) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 774 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 168 54 53 24 = (109935, 10665960, 3814240) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 124 54 53 24 80 89 0 = 736927 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 124 54 53 24 80 9 736927 = 3964492 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 124 54 53 24 9 0 3964492 = 3983962 := by decide +kernel
private theorem hTR_o2 : triRankFastB 124 168 54 53 24 = 3983962 := by
  apply triRankFastB_of_chunk
  rw [show 168 + 1 = 80 + 89 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 89 = 80 + 9 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 168 54 53 24 222 2 27 cML_o2 rIL_o2 774 40 236 0 0 = (883351, 5315560) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 168 54 53 24 222 2 27 cML_o2 rIL_o2 774 40 196 883351 5315560 = (4561383, 54643092) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 168 54 53 24 222 2 27 cML_o2 rIL_o2 774 40 156 4561383 54643092 = (7610843, 183060680) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 168 54 53 24 222 2 27 cML_o2 rIL_o2 774 40 116 7610843 183060680 = (9428243, 329892860) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 168 54 53 24 222 2 27 cML_o2 rIL_o2 774 40 76 9428243 329892860 = (10049844, 402608573) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 168 54 53 24 222 2 27 cML_o2 rIL_o2 774 40 36 10049844 402608573 = (10070840, 405726010) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 168 54 53 24 222 2 27 cML_o2 rIL_o2 774 36 0 10070840 405726010 = (10070840, 405726010) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 168 54 53 24 222 2 = (10070840, 405726010) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 54 + 222 = 40 + 236 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 236 = 40 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 196 = 40 + 156 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 156 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win6.lo win6.hi 1 (win6.ones 2) = true := by
  change rowCheck 2951 3100 1 ⟨124, 168, 54, 53, 24, 2, 4250⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Window 6, o3
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 674, 702, 729, 755, 780, 804, 827, 849, 870, 890, 909, 927, 944, 960, 975, 989, 1002, 1014, 1025, 1035, 1044, 1052, 1059, 1065, 1070, 1074, 1077]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071]
private theorem hMF_o3 : cFastB 64 63 29 264 63 64 = 1079 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 1079 = 32 := by decide +kernel
private theorem hML_o3 : buildCMid 64 63 29 264 (nmin (200 + 1) 63) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 1079 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 200 64 63 29 = (182383, 21055506, 7521297) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 147 64 63 29 80 121 0 = 833106 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 147 64 63 29 80 41 833106 = 6377991 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 147 64 63 29 41 0 6377991 = 7786791 := by decide +kernel
private theorem hTR_o3 : triRankFastB 147 200 64 63 29 = 7786791 := by
  apply triRankFastB_of_chunk
  rw [show 200 + 1 = 80 + 121 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 121 = 80 + 41 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 200 64 63 29 264 3 32 cML_o3 rIL_o3 1079 40 288 0 0 = (1067801, 7485070) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 200 64 63 29 264 3 32 cML_o3 rIL_o3 1079 40 248 1067801 7485070 = (6604854, 75583969) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 200 64 63 29 264 3 32 cML_o3 rIL_o3 1079 40 208 6604854 75583969 = (12365432, 275695670) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 200 64 63 29 264 3 32 cML_o3 rIL_o3 1079 40 168 12365432 275695670 = (16457372, 572769630) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 200 64 63 29 264 3 32 cML_o3 rIL_o3 1079 40 128 16457372 572769630 = (18822917, 836330660) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 200 64 63 29 264 3 32 cML_o3 rIL_o3 1079 40 88 18822917 836330660 = (19574457, 947166059) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 200 64 63 29 264 3 32 cML_o3 rIL_o3 1079 40 48 19574457 947166059 = (19596641, 951161113) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 200 64 63 29 264 3 32 cML_o3 rIL_o3 1079 40 8 19596641 951161113 = (19596641, 951161113) := by decide +kernel
private theorem hPK_o3_8 : pluckerChunk 200 64 63 29 264 3 32 cML_o3 rIL_o3 1079 8 0 19596641 951161113 = (19596641, 951161113) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 200 64 63 29 264 3 = (19596641, 951161113) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 64 + 264 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_7]
  exact hPK_o3_8
private theorem row_o3_ok : rowCheck win6.lo win6.hi 1 (win6.ones 3) = true := by
  change rowCheck 2951 3100 1 ⟨147, 200, 64, 63, 29, 3, 1381⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Window 6, o4
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 637, 664, 690, 715, 739, 762, 784, 805, 825, 844, 862, 879, 895, 910, 924, 937, 949, 960, 970, 979, 987, 994, 1000, 1005, 1009, 1012]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994]
private theorem hMF_o4 : cFastB 62 61 28 255 61 62 = 1014 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1014 = 31 := by decide +kernel
private theorem hML_o4 : buildCMid 62 61 28 255 (nmin (193 + 1) 61) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 1014 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 193 62 61 28 = (165313, 18425720, 6600481) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 142 62 61 28 80 114 0 = 820850 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 142 62 61 28 80 34 820850 = 5991061 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 142 62 61 28 34 0 5991061 = 6824376 := by decide +kernel
private theorem hTR_o4 : triRankFastB 142 193 62 61 28 = 6824376 := by
  apply triRankFastB_of_chunk
  rw [show 193 + 1 = 80 + 114 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 114 = 80 + 34 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 193 62 61 28 255 4 31 cML_o4 rIL_o4 1014 40 277 0 0 = (1020201, 8173359) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 193 62 61 28 255 4 31 cML_o4 rIL_o4 1014 40 237 1020201 8173359 = (6114991, 78547197) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 193 62 61 28 255 4 31 cML_o4 rIL_o4 1014 40 197 6114991 78547197 = (11120466, 271969608) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 193 62 61 28 255 4 31 cML_o4 rIL_o4 1014 40 157 11120466 271969608 = (14533306, 535206988) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 193 62 61 28 255 4 31 cML_o4 rIL_o4 1014 40 117 14533306 535206988 = (16324591, 742192027) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 193 62 61 28 255 4 31 cML_o4 rIL_o4 1014 40 77 16324591 742192027 = (16720031, 801548284) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 193 62 61 28 255 4 31 cML_o4 rIL_o4 1014 40 37 16720031 801548284 = (16720547, 801644277) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 193 62 61 28 255 4 31 cML_o4 rIL_o4 1014 37 0 16720547 801644277 = (16720547, 801644277) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 193 62 61 28 255 4 = (16720547, 801644277) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 62 + 255 = 40 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 277 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  exact hPK_o4_7
private theorem row_o4_ok : rowCheck win6.lo win6.hi 1 (win6.ones 4) = true := by
  change rowCheck 2951 3100 1 ⟨142, 193, 62, 61, 28, 4, 15688⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Window 6, o5
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 735, 764, 792, 819, 845, 870, 894, 917, 939, 960, 980, 999, 1017, 1034, 1050, 1065, 1079, 1092, 1104, 1115, 1125, 1134, 1142, 1149, 1155, 1160, 1164, 1167]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145]
private theorem hMF_o5 : cFastB 67 66 29 276 66 67 = 1169 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1169 = 34 := by decide +kernel
private theorem hML_o5 : buildCMid 67 66 29 276 (nmin (209 + 1) 66) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1169 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 209 67 66 29 = (206362, 24901071, 8873439) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 154 67 66 29 80 130 0 = 874902 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 154 67 66 29 80 50 874902 = 6865462 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 154 67 66 29 50 0 6865462 = 9256927 := by decide +kernel
private theorem hTR_o5 : triRankFastB 154 209 67 66 29 = 9256927 := by
  apply triRankFastB_of_chunk
  rw [show 209 + 1 = 80 + 130 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 130 = 80 + 50 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 209 67 66 29 276 5 34 cML_o5 rIL_o5 1169 40 303 0 0 = (1109451, 9994395) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 209 67 66 29 276 5 34 cML_o5 rIL_o5 1169 40 263 1109451 9994395 = (7080853, 94030611) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 209 67 66 29 276 5 34 cML_o5 rIL_o5 1169 40 223 7080853 94030611 = (13605326, 330753994) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 209 67 66 29 276 5 34 cML_o5 rIL_o5 1169 40 183 13605326 330753994 = (18323426, 680798774) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 209 67 66 29 276 5 34 cML_o5 rIL_o5 1169 40 143 18323426 680798774 = (21171126, 1003296354) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 209 67 66 29 276 5 34 cML_o5 rIL_o5 1169 40 103 21171126 1003296354 = (22217442, 1160377759) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 209 67 66 29 276 5 34 cML_o5 rIL_o5 1169 40 63 22217442 1160377759 = (22279713, 1171761598) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 209 67 66 29 276 5 34 cML_o5 rIL_o5 1169 40 23 22279713 1171761598 = (22279713, 1171761598) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 209 67 66 29 276 5 34 cML_o5 rIL_o5 1169 23 0 22279713 1171761598 = (22279713, 1171761598) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 209 67 66 29 276 5 = (22279713, 1171761598) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 67 + 276 = 40 + 303 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 303 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  exact hPK_o5_8
private theorem row_o5_ok : rowCheck win6.lo win6.hi 1 (win6.ones 5) = true := by
  change rowCheck 2951 3100 1 ⟨154, 209, 67, 66, 29, 5, 15491⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Window 6, o6
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 824, 855, 885, 914, 942, 969, 995, 1020, 1044, 1067, 1089, 1110, 1130, 1149, 1167, 1184, 1200, 1215, 1229, 1242, 1254, 1265, 1275, 1284, 1292, 1299, 1305, 1310, 1314, 1317]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306]
private theorem hMF_o6 : cFastB 71 70 32 291 70 71 = 1319 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1319 = 36 := by decide +kernel
private theorem hML_o6 : buildCMid 71 70 32 291 (nmin (220 + 1) 70) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1319 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 220 71 70 32 = (244710, 31111255, 11194038) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 162 71 70 32 80 141 0 = 938402 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 162 71 70 32 80 61 938402 = 7503300 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 162 71 70 32 61 0 7503300 = 11518465 := by decide +kernel
private theorem hTR_o6 : triRankFastB 162 220 71 70 32 = 11518465 := by
  apply triRankFastB_of_chunk
  rw [show 220 + 1 = 80 + 141 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 141 = 80 + 61 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 220 71 70 32 291 6 36 cML_o6 rIL_o6 1319 40 322 0 0 = (1168951, 11697236) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 220 71 70 32 291 6 36 cML_o6 rIL_o6 1319 40 282 1168951 11697236 = (7782973, 107812042) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 220 71 70 32 291 6 36 cML_o6 rIL_o6 1319 40 242 7782973 107812042 = (15718973, 382011233) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 220 71 70 32 291 6 36 cML_o6 rIL_o6 1319 40 202 15718973 382011233 = (21650459, 807987959) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 220 71 70 32 291 6 36 cML_o6 rIL_o6 1319 40 162 21650459 807987959 = (25471599, 1232530539) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 220 71 70 32 291 6 36 cML_o6 rIL_o6 1319 40 122 25471599 1232530539 = (27204915, 1490653645) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 220 71 70 32 291 6 36 cML_o6 rIL_o6 1319 40 82 27204915 1490653645 = (27446124, 1534701367) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 220 71 70 32 291 6 36 cML_o6 rIL_o6 1319 40 42 27446124 1534701367 = (27446124, 1534701367) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 220 71 70 32 291 6 36 cML_o6 rIL_o6 1319 40 2 27446124 1534701367 = (27446124, 1534701367) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 220 71 70 32 291 6 36 cML_o6 rIL_o6 1319 2 0 27446124 1534701367 = (27446124, 1534701367) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 220 71 70 32 291 6 = (27446124, 1534701367) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 71 + 291 = 40 + 322 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 322 = 40 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 282 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  exact hPK_o6_9
private theorem row_o6_ok : rowCheck win6.lo win6.hi 1 (win6.ones 6) = true := by
  change rowCheck 2951 3100 1 ⟨162, 220, 71, 70, 32, 6, 20234⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Window 6, o7
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 656, 688, 720, 752, 784, 816, 848, 880, 912, 944, 976, 1007, 1037, 1066, 1094, 1121, 1147, 1172, 1196, 1219, 1241, 1262, 1282, 1301, 1319, 1336, 1352, 1367, 1381, 1394, 1406, 1417, 1427, 1436, 1444, 1451, 1457, 1462, 1466, 1469, 1471]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437]
private theorem hMF_o7 : cFastB 76 76 31 317 76 76 = 1472 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1472 = 38 := by decide +kernel
private theorem hML_o7 : buildCMid 76 76 31 317 (nmin (241 + 1) 76) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1472 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 241 76 76 31 = (300288, 41697712, 14567456) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 177 76 76 31 80 162 0 = 907116 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 177 76 76 31 80 82 907116 = 7645411 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 177 76 76 31 80 2 7645411 = 15447410 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 177 76 76 31 2 0 15447410 = 15448115 := by decide +kernel
private theorem hTR_o7 : triRankFastB 177 241 76 76 31 = 15448115 := by
  apply triRankFastB_of_chunk
  rw [show 241 + 1 = 80 + 162 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 162 = 80 + 82 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 82 = 80 + 2 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  exact hTR_o7_3
private theorem hPK_o7_0 : pluckerChunk 241 76 76 31 317 7 38 cML_o7 rIL_o7 1472 40 353 0 0 = (1287951, 14171967) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 241 76 76 31 317 7 38 cML_o7 rIL_o7 1472 40 313 1287951 14171967 = (8810716, 128854937) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 241 76 76 31 317 7 38 cML_o7 rIL_o7 1472 40 273 8810716 128854937 = (18867983, 459541547) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 241 76 76 31 317 7 38 cML_o7 rIL_o7 1472 40 233 18867983 459541547 = (26750408, 1004348403) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 241 76 76 31 317 7 38 cML_o7 rIL_o7 1472 40 193 26750408 1004348403 = (32278568, 1605043363) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 241 76 76 31 317 7 38 cML_o7 rIL_o7 1472 40 153 32278568 1605043363 = (35451609, 2073336072) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 241 76 76 31 317 7 38 cML_o7 rIL_o7 1472 40 113 35451609 2073336072 = (36457739, 2258812062) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 241 76 76 31 317 7 38 cML_o7 rIL_o7 1472 40 73 36457739 2258812062 = (36493202, 2266554355) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 241 76 76 31 317 7 38 cML_o7 rIL_o7 1472 40 33 36493202 2266554355 = (36493202, 2266554355) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 241 76 76 31 317 7 38 cML_o7 rIL_o7 1472 33 0 36493202 2266554355 = (36493202, 2266554355) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 241 76 76 31 317 7 = (36493202, 2266554355) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 76 + 317 = 40 + 353 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 353 = 40 + 313 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 313 = 40 + 273 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 273 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  exact hPK_o7_9
private theorem row_o7_ok : rowCheck win6.lo win6.hi 1 (win6.ones 7) = true := by
  change rowCheck 2951 3100 1 ⟨177, 241, 76, 76, 31, 7, 247087⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Window 6, o8
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1118, 1161, 1204, 1247, 1290, 1333, 1376, 1419, 1462, 1504, 1545, 1585, 1624, 1662, 1699, 1735, 1770, 1804, 1837, 1869, 1900, 1930, 1959, 1987, 2014, 2040, 2065, 2089, 2112, 2134, 2155, 2175, 2194, 2212, 2229, 2245, 2260, 2274, 2287, 2299, 2310, 2320, 2329, 2337, 2344, 2350, 2355, 2359, 2362]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855, 888, 922, 956, 991, 1026, 1062, 1098, 1135, 1172, 1210, 1248, 1287, 1326, 1366, 1406, 1447, 1488, 1530, 1572, 1615, 1658, 1702, 1746, 1791, 1836, 1882, 1928, 1975, 2022, 2070, 2118, 2167, 2216, 2266, 2316]
private theorem hMF_o8 : cFastB 96 95 42 394 95 96 = 2364 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2364 = 48 := by decide +kernel
private theorem hML_o8 : buildCMid 96 95 42 394 (nmin (298 + 1) 95) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 12 2364 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 298 96 95 42 = (593412, 102175309, 36655513) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 219 96 95 42 80 219 0 = 1201364 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 219 96 95 42 80 139 1201364 = 10018206 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 219 96 95 42 80 59 10018206 = 31433706 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 219 96 95 42 59 0 31433706 = 37612280 := by decide +kernel
private theorem hTR_o8 : triRankFastB 219 298 96 95 42 = 37612280 := by
  apply triRankFastB_of_chunk
  rw [show 298 + 1 = 80 + 219 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 219 = 80 + 139 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 139 = 80 + 59 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 298 96 95 42 394 12 48 cML_o8 rIL_o8 2364 40 450 0 0 = (1597351, 25553750) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 298 96 95 42 394 12 48 cML_o8 rIL_o8 2364 40 410 1597351 25553750 = (11281191, 218887980) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 298 96 95 42 394 12 48 cML_o8 rIL_o8 2364 40 370 11281191 218887980 = (31176508, 784908964) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 298 96 95 42 394 12 48 cML_o8 rIL_o8 2364 40 330 31176508 784908964 = (49409792, 1837458776) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 298 96 95 42 394 12 48 cML_o8 rIL_o8 2364 40 290 49409792 1837458776 = (63937032, 3240544376) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 298 96 95 42 394 12 48 cML_o8 rIL_o8 2364 40 250 63937032 3240544376 = (74681872, 4705053976) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 298 96 95 42 394 12 48 cML_o8 rIL_o8 2364 40 210 74681872 4705053976 = (81644312, 5928395576) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 298 96 95 42 394 12 48 cML_o8 rIL_o8 2364 40 170 81644312 5928395576 = (84899018, 6625243666) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 298 96 95 42 394 12 48 cML_o8 rIL_o8 2364 40 130 84899018 6625243666 = (85500488, 6775884106) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 298 96 95 42 394 12 48 cML_o8 rIL_o8 2364 40 90 85500488 6775884106 = (85500682, 6775940862) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 298 96 95 42 394 12 48 cML_o8 rIL_o8 2364 40 50 85500682 6775940862 = (85500682, 6775940862) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 298 96 95 42 394 12 48 cML_o8 rIL_o8 2364 40 10 85500682 6775940862 = (85500682, 6775940862) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 298 96 95 42 394 12 48 cML_o8 rIL_o8 2364 10 0 85500682 6775940862 = (85500682, 6775940862) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 298 96 95 42 394 12 = (85500682, 6775940862) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 96 + 394 = 40 + 450 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 450 = 40 + 410 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 410 = 40 + 370 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 370 = 40 + 330 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 330 = 40 + 290 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 290 = 40 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 250 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  exact hPK_o8_12
private theorem row_o8_ok : rowCheck win6.lo win6.hi 1 (win6.ones 8) = true := by
  change rowCheck 2951 3100 1 ⟨219, 298, 96, 95, 42, 12, 43589⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Window 6, h0
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 48, 53, 57, 60, 62]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61]
private theorem hMF_h0 : cFastB 14 14 6 63 14 14 = 63 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 63 = 7 := by decide +kernel
private theorem hML_h0 : buildCMid 14 14 6 63 (nmin (49 + 1) 14) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 63 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 49 14 14 6 = (2709, 75516, 24010) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 36 14 14 6 50 0 0 = 29393 := by decide +kernel
private theorem hTR_h0 : triRankFastB 36 49 14 14 6 = 29393 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 49 14 14 6 63 1 7 cML_h0 rIL_h0 63 40 37 0 0 = (60484, 620645) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 49 14 14 6 63 1 7 cML_h0 rIL_h0 63 37 0 60484 620645 = (69177, 903569) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 49 14 14 6 63 1 = (69177, 903569) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 14 + 63 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  exact hPK_h0_1
private theorem row_h0_ok : rowCheck win6.lo win6.hi 2 (win6.h0) = true := by
  change rowCheck 2951 3100 2 ⟨36, 49, 14, 14, 6, 1, 75⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Window 6, h1
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 377, 396, 414, 431, 447, 462, 476, 489, 501, 512, 522, 531, 539, 546, 552, 557, 561, 564, 566]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555]
private theorem hMF_h1 : cFastB 46 46 20 193 46 46 = 567 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 567 = 23 := by decide +kernel
private theorem hML_h1 : buildCMid 46 46 20 193 (nmin (147 + 1) 46) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 14 567 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 147 46 46 20 = (70875, 5996781, 2091187) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 108 46 46 20 80 68 0 = 600621 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 108 46 46 20 68 0 600621 = 2235699 := by decide +kernel
private theorem hTR_h1 : triRankFastB 108 147 46 46 20 = 2235699 := by
  apply triRankFastB_of_chunk
  rw [show 147 + 1 = 80 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 147 46 46 20 193 14 23 cML_h1 rIL_h1 567 40 199 0 0 = (687001, 12386785) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 147 46 46 20 193 14 23 cML_h1 rIL_h1 567 40 159 687001 12386785 = (2721666, 78958548) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 147 46 46 20 193 14 23 cML_h1 rIL_h1 567 40 119 2721666 78958548 = (3905246, 162612348) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 147 46 46 20 193 14 23 cML_h1 rIL_h1 567 40 79 3905246 162612348 = (4213840, 195263672) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 147 46 46 20 193 14 23 cML_h1 rIL_h1 567 40 39 4213840 195263672 = (4214028, 195290361) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 147 46 46 20 193 14 23 cML_h1 rIL_h1 567 39 0 4214028 195290361 = (4214028, 195290361) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 147 46 46 20 193 14 = (4214028, 195290361) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 46 + 193 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  exact hPK_h1_5
private theorem row_h1_ok : rowCheck win6.lo win6.hi 2 (win6.h1) = true := by
  change rowCheck 2951 3100 2 ⟨108, 147, 46, 46, 20, 14, 149⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win6_ok : windowCheck win6 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
