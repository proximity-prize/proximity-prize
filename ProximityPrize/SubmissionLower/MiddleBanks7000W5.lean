import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win5.o0: S=96, D=131, w=41, t=40, u=18, g=0, A=604223
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 303, 320, 336, 351, 365, 378, 390, 401, 411, 420, 428, 435, 441, 446, 450, 453]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361, 380, 400, 420, 441]
private theorem hMF_o0 : cFastB 41 40 18 172 40 41 = 455 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 455 = 21 := by decide +kernel
private theorem hML_o0 : buildCMid 41 40 18 172 (nmin (131 + 1) 40) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 455 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 131 41 40 18 = (50753, 3825842, 1333527) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 96 41 40 18 80 52 0 = 537561 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 96 41 40 18 52 0 537561 = 1420207 := by decide +kernel
private theorem hTR_o0 : triRankFastB 96 131 41 40 18 = 1420207 := by
  apply triRankFastB_of_chunk
  rw [show 131 + 1 = 80 + 52 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 131 41 40 18 172 0 21 cML_o0 rIL_o0 455 40 173 0 0 = (674763, 2721453) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 131 41 40 18 172 0 21 cML_o0 rIL_o0 455 40 133 674763 2721453 = (2401884, 30139784) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 131 41 40 18 172 0 21 cML_o0 rIL_o0 455 40 93 2401884 30139784 = (3465744, 83976584) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 131 41 40 18 172 0 21 cML_o0 rIL_o0 455 40 53 3465744 83976584 = (3818404, 114442940) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 131 41 40 18 172 0 21 cML_o0 rIL_o0 455 40 13 3818404 114442940 = (3825082, 115223018) := by decide +kernel
private theorem hPK_o0_5 : pluckerChunk 131 41 40 18 172 0 21 cML_o0 rIL_o0 455 13 0 3825082 115223018 = (3825082, 115223018) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 131 41 40 18 172 0 = (3825082, 115223018) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 41 + 172 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_4]
  exact hPK_o0_5
private theorem row_o0_ok : rowCheck win5.lo win5.hi 1 (win5.ones 0) = true := by
  change rowCheck 2751 2950 1 ⟨96, 131, 41, 40, 18, 0, 604223⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win5.o1: S=108, D=147, w=46, t=45, u=20, g=1, A=58416
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 377, 396, 414, 431, 447, 462, 476, 489, 501, 512, 522, 531, 539, 546, 552, 557, 561, 564]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549]
private theorem hMF_o1 : cFastB 46 45 20 193 45 46 = 566 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 566 = 23 := by decide +kernel
private theorem hML_o1 : buildCMid 46 45 20 193 (nmin (147 + 1) 45) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 566 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 147 46 45 20 = (70773, 5986938, 2086495) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 108 46 45 20 80 68 0 = 599249 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 108 46 45 20 68 0 599249 = 2233194 := by decide +kernel
private theorem hTR_o1 : triRankFastB 108 147 46 45 20 = 2233194 := by
  apply triRankFastB_of_chunk
  rw [show 147 + 1 = 80 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 147 46 45 20 193 1 23 cML_o1 rIL_o1 566 40 199 0 0 = (764351, 3840429) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 147 46 45 20 193 1 23 cML_o1 rIL_o1 566 40 159 764351 3840429 = (3203107, 40467407) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 147 46 45 20 193 1 23 cML_o1 rIL_o1 566 40 119 3203107 40467407 = (4900266, 122154517) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 147 46 45 20 193 1 23 cML_o1 rIL_o1 566 40 79 4900266 122154517 = (5693426, 190308279) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 147 46 45 20 193 1 23 cML_o1 rIL_o1 566 40 39 5693426 190308279 = (5790051, 201665086) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 147 46 45 20 193 1 23 cML_o1 rIL_o1 566 39 0 5790051 201665086 = (5790051, 201665086) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 147 46 45 20 193 1 = (5790051, 201665086) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 46 + 193 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  exact hPK_o1_5
private theorem row_o1_ok : rowCheck win5.lo win5.hi 1 (win5.ones 1) = true := by
  change rowCheck 2751 2950 1 ⟨108, 147, 46, 45, 20, 1, 58416⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win5.o2: S=122, D=166, w=52, t=51, u=23, g=2, A=4013
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 467, 489, 510, 530, 549, 567, 584, 600, 615, 629, 642, 654, 665, 675, 684, 692, 699, 705, 710, 714, 717]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693]
private theorem hMF_o2 : cFastB 52 51 23 218 51 52 = 719 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 719 = 26 := by decide +kernel
private theorem hML_o2 : buildCMid 52 51 23 218 (nmin (166 + 1) 51) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 719 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 166 52 51 23 = (101405, 9689165, 3388280) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 122 52 51 23 80 87 0 = 668850 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 122 52 51 23 80 7 668850 = 3601661 := by decide +kernel
private theorem hTR_o2_2 : triRankChunk 122 52 51 23 7 0 3601661 = 3611531 := by decide +kernel
private theorem hTR_o2 : triRankFastB 122 166 52 51 23 = 3611531 := by
  apply triRankFastB_of_chunk
  rw [show 166 + 1 = 80 + 87 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  rw [show 87 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_1]
  exact hTR_o2_2
private theorem hPK_o2_0 : pluckerChunk 166 52 51 23 218 2 26 cML_o2 rIL_o2 719 40 230 0 0 = (871451, 5244482) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 166 52 51 23 218 2 26 cML_o2 rIL_o2 719 40 190 871451 5244482 = (4305226, 53562488) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 166 52 51 23 218 2 26 cML_o2 rIL_o2 719 40 150 4305226 53562488 = (7045346, 174839537) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 166 52 51 23 218 2 26 cML_o2 rIL_o2 719 40 110 7045346 174839537 = (8638086, 307019897) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 166 52 51 23 218 2 26 cML_o2 rIL_o2 719 40 70 8638086 307019897 = (9133042, 365755255) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 166 52 51 23 218 2 26 cML_o2 rIL_o2 719 40 30 9133042 365755255 = (9142211, 367134292) := by decide +kernel
private theorem hPK_o2_6 : pluckerChunk 166 52 51 23 218 2 26 cML_o2 rIL_o2 719 30 0 9142211 367134292 = (9142211, 367134292) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 166 52 51 23 218 2 = (9142211, 367134292) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 52 + 218 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_5]
  exact hPK_o2_6
private theorem row_o2_ok : rowCheck win5.lo win5.hi 1 (win5.ones 2) = true := by
  change rowCheck 2751 2950 1 ⟨122, 166, 52, 51, 23, 2, 4013⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win5.o3: S=134, D=182, w=57, t=57, u=24, g=3, A=4748
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 525, 550, 574, 597, 619, 640, 660, 679, 697, 714, 730, 745, 759, 772, 784, 795, 805, 814, 822, 829, 835, 840, 844, 847, 849]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823]
private theorem hMF_o3 : cFastB 57 57 24 239 57 57 = 850 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 850 = 29 := by decide +kernel
private theorem hML_o3 : buildCMid 57 57 24 239 (nmin (182 + 1) 57) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 850 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 182 57 57 24 = (131325, 13758950, 4790950) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 134 57 57 24 80 103 0 = 721491 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 134 57 57 24 80 23 721491 = 4875716 := by decide +kernel
private theorem hTR_o3_2 : triRankChunk 134 57 57 24 23 0 4875716 = 5145966 := by decide +kernel
private theorem hTR_o3 : triRankFastB 134 182 57 57 24 = 5145966 := by
  apply triRankFastB_of_chunk
  rw [show 182 + 1 = 80 + 103 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  rw [show 103 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_1]
  exact hTR_o3_2
private theorem hPK_o3_0 : pluckerChunk 182 57 57 24 239 3 29 cML_o3 rIL_o3 850 40 256 0 0 = (960701, 6738268) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 182 57 57 24 239 3 29 cML_o3 rIL_o3 850 40 216 960701 6738268 = (5251015, 66591248) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 182 57 57 24 239 3 29 cML_o3 rIL_o3 850 40 176 5251015 66591248 = (9047728, 224722131) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 182 57 57 24 239 3 29 cML_o3 rIL_o3 850 40 136 9047728 224722131 = (11495648, 421738231) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 182 57 57 24 239 3 29 cML_o3 rIL_o3 850 40 96 11495648 421738231 = (12591847, 551231960) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 182 57 57 24 239 3 29 cML_o3 rIL_o3 850 40 56 12591847 551231960 = (12717957, 570207491) := by decide +kernel
private theorem hPK_o3_6 : pluckerChunk 182 57 57 24 239 3 29 cML_o3 rIL_o3 850 40 16 12717957 570207491 = (12717957, 570207491) := by decide +kernel
private theorem hPK_o3_7 : pluckerChunk 182 57 57 24 239 3 29 cML_o3 rIL_o3 850 16 0 12717957 570207491 = (12717957, 570207491) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 182 57 57 24 239 3 = (12717957, 570207491) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 57 + 239 = 40 + 256 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 256 = 40 + 216 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 216 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_5]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_6]
  exact hPK_o3_7
private theorem row_o3_ok : rowCheck win5.lo win5.hi 1 (win5.ones 3) = true := by
  change rowCheck 2751 2950 1 ⟨134, 182, 57, 57, 24, 3, 4748⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win5.o4: S=143, D=195, w=61, t=61, u=26, g=4, A=5624
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 594, 621, 647, 672, 696, 719, 741, 762, 782, 801, 819, 836, 852, 867, 881, 894, 906, 917, 927, 936, 944, 951, 957, 962, 966, 969, 971]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962]
private theorem hMF_o4 : cFastB 61 61 26 256 61 61 = 972 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 972 = 31 := by decide +kernel
private theorem hML_o4 : buildCMid 61 61 26 256 (nmin (195 + 1) 61) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 972 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 195 61 61 26 = (160866, 18055710, 6291630) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 143 61 61 26 80 116 0 = 746798 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 143 61 61 26 80 36 746798 = 5722068 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 143 61 61 26 36 0 5722068 = 6688821 := by decide +kernel
private theorem hTR_o4 : triRankFastB 143 195 61 61 26 = 6688821 := by
  apply triRankFastB_of_chunk
  rw [show 195 + 1 = 80 + 116 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 116 = 80 + 36 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  exact hTR_o4_2
private theorem hPK_o4_0 : pluckerChunk 195 61 61 26 256 4 31 cML_o4 rIL_o4 972 40 277 0 0 = (1032101, 8268237) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 195 61 61 26 256 4 31 cML_o4 rIL_o4 972 40 237 1032101 8268237 = (6068268, 79425212) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 195 61 61 26 256 4 31 cML_o4 rIL_o4 972 40 197 6068268 79425212 = (10915802, 272576841) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 195 61 61 26 256 4 31 cML_o4 rIL_o4 972 40 157 10915802 272576841 = (14231722, 532941241) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 195 61 61 26 256 4 31 cML_o4 rIL_o4 972 40 117 14231722 532941241 = (15992837, 739040885) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 195 61 61 26 256 4 31 cML_o4 rIL_o4 972 40 77 15992837 739040885 = (16395077, 800080006) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 195 61 61 26 256 4 31 cML_o4 rIL_o4 972 40 37 16395077 800080006 = (16395843, 800223397) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 195 61 61 26 256 4 31 cML_o4 rIL_o4 972 37 0 16395843 800223397 = (16395843, 800223397) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 195 61 61 26 256 4 = (16395843, 800223397) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 61 + 256 = 40 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 277 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  exact hPK_o4_7
private theorem row_o4_ok : rowCheck win5.lo win5.hi 1 (win5.ones 4) = true := by
  change rowCheck 2751 2950 1 ⟨143, 195, 61, 61, 26, 4, 5624⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win5.o5: S=154, D=209, w=66, t=64, u=28, g=5, A=6531
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 667, 696, 725, 753, 780, 806, 831, 855, 878, 900, 921, 941, 960, 978, 995, 1011, 1026, 1040, 1053, 1065, 1076, 1086, 1095, 1103, 1110, 1116, 1121, 1125]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111]
private theorem hMF_o5 : cFastB 66 64 28 275 64 66 = 1128 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 1128 = 33 := by decide +kernel
private theorem hML_o5 : buildCMid 66 64 28 275 (nmin (209 + 1) 64) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 1128 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 209 66 64 28 = (199753, 24051882, 8439240) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 154 66 64 28 80 130 0 = 830116 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 154 66 64 28 80 50 830116 = 6622217 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 154 66 64 28 50 0 6622217 = 8987887 := by decide +kernel
private theorem hTR_o5 : triRankFastB 154 209 66 64 28 = 8987887 := by
  apply triRankFastB_of_chunk
  rw [show 209 + 1 = 80 + 130 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 130 = 80 + 50 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 209 66 64 28 275 5 33 cML_o5 rIL_o5 1128 40 301 0 0 = (1109451, 9994395) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 209 66 64 28 275 5 33 cML_o5 rIL_o5 1128 40 261 1109451 9994395 = (6986389, 93938918) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 209 66 64 28 275 5 33 cML_o5 rIL_o5 1128 40 221 6986389 93938918 = (13257830, 328100136) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 209 66 64 28 275 5 33 cML_o5 rIL_o5 1128 40 181 13257830 328100136 = (17775710, 669287716) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 209 66 64 28 275 5 33 cML_o5 rIL_o5 1128 40 141 17775710 669287716 = (20488790, 980108896) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 209 66 64 28 275 5 33 cML_o5 rIL_o5 1128 40 101 20488790 980108896 = (21466086, 1128029940) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 209 66 64 28 275 5 33 cML_o5 rIL_o5 1128 40 61 21466086 1128029940 = (21518358, 1137647940) := by decide +kernel
private theorem hPK_o5_7 : pluckerChunk 209 66 64 28 275 5 33 cML_o5 rIL_o5 1128 40 21 21518358 1137647940 = (21518358, 1137647940) := by decide +kernel
private theorem hPK_o5_8 : pluckerChunk 209 66 64 28 275 5 33 cML_o5 rIL_o5 1128 21 0 21518358 1137647940 = (21518358, 1137647940) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 209 66 64 28 275 5 = (21518358, 1137647940) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 66 + 275 = 40 + 301 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 301 = 40 + 261 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 261 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_6]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_7]
  exact hPK_o5_8
private theorem row_o5_ok : rowCheck win5.lo win5.hi 1 (win5.ones 5) = true := by
  change rowCheck 2751 2950 1 ⟨154, 209, 66, 64, 28, 5, 6531⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win5.o6: S=162, D=220, w=70, t=68, u=30, g=6, A=7264
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 744, 775, 806, 836, 865, 893, 920, 946, 971, 995, 1018, 1040, 1061, 1081, 1100, 1118, 1135, 1151, 1166, 1180, 1193, 1205, 1216, 1226, 1235, 1243, 1250, 1256, 1261, 1265]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233]
private theorem hMF_o6 : cFastB 70 68 30 290 68 70 = 1268 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 1268 = 35 := by decide +kernel
private theorem hML_o6 : buildCMid 70 68 30 290 (nmin (220 + 1) 68) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 1268 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 220 70 68 30 = (235951, 29936132, 10586422) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 162 70 68 30 80 141 0 = 886114 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 162 70 68 30 80 61 886114 = 7199125 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 162 70 68 30 61 0 7199125 = 11139037 := by decide +kernel
private theorem hTR_o6 : triRankFastB 162 220 70 68 30 = 11139037 := by
  apply triRankFastB_of_chunk
  rw [show 220 + 1 = 80 + 141 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 141 = 80 + 61 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 220 70 68 30 290 6 35 cML_o6 rIL_o6 1268 40 320 0 0 = (1168951, 11697236) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 220 70 68 30 290 6 35 cML_o6 rIL_o6 1268 40 280 1168951 11697236 = (7689890, 107731486) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 220 70 68 30 290 6 35 cML_o6 rIL_o6 1268 40 240 7689890 107731486 = (15288998, 378781385) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 220 70 68 30 290 6 35 cML_o6 rIL_o6 1268 40 200 15288998 378781385 = (20945678, 793312045) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 220 70 68 30 290 6 35 cML_o6 rIL_o6 1268 40 160 20945678 793312045 = (24573558, 1201703505) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 220 70 68 30 290 6 35 cML_o6 rIL_o6 1268 40 120 24573558 1201703505 = (26195214, 1445521204) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 220 70 68 30 290 6 35 cML_o6 rIL_o6 1268 40 80 26195214 1445521204 = (26405657, 1484224617) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 220 70 68 30 290 6 35 cML_o6 rIL_o6 1268 40 40 26405657 1484224617 = (26405657, 1484224617) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 220 70 68 30 290 6 35 cML_o6 rIL_o6 1268 40 0 26405657 1484224617 = (26405657, 1484224617) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 220 70 68 30 290 6 = (26405657, 1484224617) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 70 + 290 = 40 + 320 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 320 = 40 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 280 = 40 + 240 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 240 = 40 + 200 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 200 = 40 + 160 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 160 = 40 + 120 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 120 = 40 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 80 = 40 + 40 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  exact hPK_o6_8
private theorem row_o6_ok : rowCheck win5.lo win5.hi 1 (win5.ones 6) = true := by
  change rowCheck 2751 2950 1 ⟨162, 220, 70, 68, 30, 6, 7264⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win5.o7: S=170, D=231, w=73, t=72, u=32, g=7, A=7933
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 825, 858, 890, 921, 951, 980, 1008, 1035, 1061, 1086, 1110, 1133, 1155, 1176, 1196, 1215, 1233, 1250, 1266, 1281, 1295, 1308, 1320, 1331, 1341, 1350, 1358, 1365, 1371, 1376, 1380, 1383]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360]
private theorem hMF_o7 : cFastB 73 72 32 304 72 73 = 1385 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 1385 = 37 := by decide +kernel
private theorem hML_o7 : buildCMid 73 72 32 304 (nmin (231 + 1) 72) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 1385 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 231 73 72 32 = (270804, 36052488, 12714788) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 170 73 72 32 80 152 0 = 908236 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 170 73 72 32 80 72 908236 = 7528000 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 170 73 72 32 72 0 7528000 = 13412592 := by decide +kernel
private theorem hTR_o7 : triRankFastB 170 231 73 72 32 = 13412592 := by
  apply triRankFastB_of_chunk
  rw [show 231 + 1 = 80 + 152 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 152 = 80 + 72 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 231 73 72 32 304 7 37 cML_o7 rIL_o7 1385 40 337 0 0 = (1228451, 13519077) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 231 73 72 32 304 7 37 cML_o7 rIL_o7 1385 40 297 1228451 13519077 = (8304646, 122348344) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 231 73 72 32 304 7 37 cML_o7 rIL_o7 1385 40 257 8304646 122348344 = (17184089, 431175305) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 231 73 72 32 304 7 37 cML_o7 rIL_o7 1385 40 217 17184089 431175305 = (23967844, 919184107) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 231 73 72 32 304 7 37 cML_o7 rIL_o7 1385 40 177 23967844 919184107 = (28535704, 1427963927) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 231 73 72 32 304 7 37 cML_o7 rIL_o7 1385 40 137 28535704 1427963927 = (30891450, 1780912692) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 231 73 72 32 304 7 37 cML_o7 rIL_o7 1385 40 97 30891450 1780912692 = (31407780, 1876494610) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 231 73 72 32 304 7 37 cML_o7 rIL_o7 1385 40 57 31407780 1876494610 = (31408904, 1876744293) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 231 73 72 32 304 7 37 cML_o7 rIL_o7 1385 40 17 31408904 1876744293 = (31408904, 1876744293) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 231 73 72 32 304 7 37 cML_o7 rIL_o7 1385 17 0 31408904 1876744293 = (31408904, 1876744293) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 231 73 72 32 304 7 = (31408904, 1876744293) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 73 + 304 = 40 + 337 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 337 = 40 + 297 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 297 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  exact hPK_o7_9
private theorem row_o7_ok : rowCheck win5.lo win5.hi 1 (win5.ones 7) = true := by
  change rowCheck 2751 2950 1 ⟨170, 231, 73, 72, 32, 7, 7933⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win5.o8: S=208, D=283, w=89, t=88, u=38, g=11, A=10070
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 936, 975, 1014, 1053, 1092, 1131, 1170, 1209, 1248, 1287, 1325, 1362, 1398, 1433, 1467, 1500, 1532, 1563, 1593, 1622, 1650, 1677, 1703, 1728, 1752, 1775, 1797, 1818, 1838, 1857, 1875, 1892, 1908, 1923, 1937, 1950, 1962, 1973, 1983, 1992, 2000, 2007, 2013, 2018, 2022, 2025]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763, 794, 826, 858, 891, 924, 958, 992, 1027, 1062, 1098, 1134, 1171, 1208, 1246, 1284, 1323, 1362, 1402, 1442, 1483, 1524, 1566, 1608, 1651, 1694, 1738, 1782, 1827, 1872, 1918, 1964, 2011]
private theorem hMF_o8 : cFastB 89 88 38 372 88 89 = 2027 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 2027 = 45 := by decide +kernel
private theorem hML_o8 : buildCMid 89 88 38 372 (nmin (283 + 1) 88) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 11 2027 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 283 89 88 38 = (485511, 79141244, 27745029) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 208 89 88 38 80 204 0 = 1043266 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 208 89 88 38 80 124 1043266 = 8982031 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 208 89 88 38 80 44 8982031 = 26705581 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 208 89 88 38 44 0 26705581 = 29367656 := by decide +kernel
private theorem hTR_o8 : triRankFastB 208 283 89 88 38 = 29367656 := by
  apply triRankFastB_of_chunk
  rw [show 283 + 1 = 80 + 204 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 204 = 80 + 124 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 124 = 80 + 44 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  exact hTR_o8_3
private theorem hPK_o8_0 : pluckerChunk 283 89 88 38 372 11 45 cML_o8 rIL_o8 2027 40 421 0 0 = (1514051, 22709153) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 283 89 88 38 372 11 45 cML_o8 rIL_o8 2027 40 381 1514051 22709153 = (10649057, 196052113) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 283 89 88 38 372 11 45 cML_o8 rIL_o8 2027 40 341 10649057 196052113 = (27297842, 698991248) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 283 89 88 38 372 11 45 cML_o8 rIL_o8 2027 40 301 27297842 698991248 = (41559983, 1597319351) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 283 89 88 38 372 11 45 cML_o8 rIL_o8 2027 40 261 41559983 1597319351 = (52600723, 2728331551) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 283 89 88 38 372 11 45 cML_o8 rIL_o8 2027 40 221 52600723 2728331551 = (60398263, 3836057351) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 283 89 88 38 372 11 45 cML_o8 rIL_o8 2027 40 181 60398263 3836057351 = (64952859, 4661092341) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 283 89 88 38 372 11 45 cML_o8 rIL_o8 2027 40 141 64952859 4661092341 = (66521704, 5004180371) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 283 89 88 38 372 11 45 cML_o8 rIL_o8 2027 40 101 66521704 5004180371 = (66615462, 5027958191) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 283 89 88 38 372 11 45 cML_o8 rIL_o8 2027 40 61 66615462 5027958191 = (66615462, 5027958191) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 283 89 88 38 372 11 45 cML_o8 rIL_o8 2027 40 21 66615462 5027958191 = (66615462, 5027958191) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 283 89 88 38 372 11 45 cML_o8 rIL_o8 2027 21 0 66615462 5027958191 = (66615462, 5027958191) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 283 89 88 38 372 11 = (66615462, 5027958191) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 89 + 372 = 40 + 421 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 421 = 40 + 381 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 381 = 40 + 341 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 341 = 40 + 301 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 301 = 40 + 261 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 261 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  exact hPK_o8_11
private theorem row_o8_ok : rowCheck win5.lo win5.hi 1 (win5.ones 8) = true := by
  change rowCheck 2751 2950 1 ⟨208, 283, 89, 88, 38, 11, 10070⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win5.h0: S=38, D=52, w=15, t=15, u=6, g=1, A=75
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem hMF_h0 : cFastB 15 15 6 67 15 15 = 70 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem hML_h0 : buildCMid 15 15 6 67 (nmin (52 + 1) 15) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 70 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 52 15 15 6 = (3185, 94325, 30037) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 38 15 15 6 53 0 0 = 36134 := by decide +kernel
private theorem hTR_h0 : triRankFastB 38 52 15 15 6 = 36134 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 52 15 15 6 67 1 8 cML_h0 rIL_h0 70 40 42 0 0 = (72541, 728160) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 52 15 15 6 67 1 8 cML_h0 rIL_h0 70 40 2 72541 728160 = (86716, 1191345) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 52 15 15 6 67 1 8 cML_h0 rIL_h0 70 2 0 86716 1191345 = (86716, 1191345) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 52 15 15 6 67 1 = (86716, 1191345) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 15 + 67 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win5.lo win5.hi 2 (win5.h0) = true := by
  change rowCheck 2751 2950 2 ⟨38, 52, 15, 15, 6, 1, 75⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win5.h1: S=108, D=147, w=46, t=45, u=20, g=13, A=139
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 377, 396, 414, 431, 447, 462, 476, 489, 501, 512, 522, 531, 539, 546, 552, 557, 561, 564]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539]
private theorem hMF_h1 : cFastB 46 45 20 193 45 46 = 566 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 566 = 23 := by decide +kernel
private theorem hML_h1 : buildCMid 46 45 20 193 (nmin (147 + 1) 45) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 13 566 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 147 46 45 20 = (70773, 5986938, 2086495) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 108 46 45 20 80 68 0 = 599249 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 108 46 45 20 68 0 599249 = 2233194 := by decide +kernel
private theorem hTR_h1 : triRankFastB 108 147 46 45 20 = 2233194 := by
  apply triRankFastB_of_chunk
  rw [show 147 + 1 = 80 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 147 46 45 20 193 13 23 cML_h1 rIL_h1 566 40 199 0 0 = (692951, 11800773) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 147 46 45 20 193 13 23 cML_h1 rIL_h1 566 40 159 692951 11800773 = (2750316, 76828070) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 147 46 45 20 193 13 23 cML_h1 rIL_h1 566 40 119 2750316 76828070 = (3959436, 160882530) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 147 46 45 20 193 13 23 cML_h1 rIL_h1 566 40 79 3959436 160882530 = (4290516, 195607158) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 147 46 45 20 193 13 23 cML_h1 rIL_h1 566 40 39 4290516 195607158 = (4291065, 195683987) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 147 46 45 20 193 13 23 cML_h1 rIL_h1 566 39 0 4291065 195683987 = (4291065, 195683987) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 147 46 45 20 193 13 = (4291065, 195683987) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 46 + 193 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  exact hPK_h1_5
private theorem row_h1_ok : rowCheck win5.lo win5.hi 2 (win5.h1) = true := by
  change rowCheck 2751 2950 2 ⟨108, 147, 46, 45, 20, 13, 139⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win5_ok : windowCheck win5 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
