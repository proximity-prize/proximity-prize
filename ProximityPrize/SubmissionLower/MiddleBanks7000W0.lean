import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 24000

namespace Koala7000.MiddleBanks

-- Row win0.o0: S=86, D=117, w=37, t=37, u=16, g=0, A=332780
private def cML_o0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 254, 269, 283, 296, 308, 319, 329, 338, 346, 353, 359, 364, 368, 371, 373]
private def rIL_o0 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324, 342, 361]
private theorem hMF_o0 : cFastB 37 37 16 154 37 37 = 374 := by decide +kernel
private theorem hsB_o0 : Nat.sqrt 374 = 19 := by decide +kernel
private theorem hML_o0 : buildCMid 37 37 16 154 (nmin (117 + 1) 37) 0 = cML_o0 := by decide +kernel
private theorem hRL_o0 : buildRInf 0 374 200 1 = rIL_o0 := by decide +kernel
private theorem hTS_o0 : triStatsFast 117 37 37 16 = (37213, 2509166, 880923) := by decide +kernel
private theorem hTR_o0_0 : triRankChunk 86 37 37 16 80 38 0 = 498860 := by decide +kernel
private theorem hTR_o0_1 : triRankChunk 86 37 37 16 38 0 498860 = 935692 := by decide +kernel
private theorem hTR_o0 : triRankFastB 86 117 37 37 16 = 935692 := by
  apply triRankFastB_of_chunk
  rw [show 117 + 1 = 80 + 38 by decide, triRankChunk_add, Nat.zero_add, hTR_o0_0]
  exact hTR_o0_1
private theorem hPK_o0_0 : pluckerChunk 117 37 37 16 154 0 19 cML_o0 rIL_o0 374 40 151 0 0 = (583958, 2389356) := by decide +kernel
private theorem hPK_o0_1 : pluckerChunk 117 37 37 16 154 0 19 cML_o0 rIL_o0 374 40 111 583958 2389356 = (1778820, 24496234) := by decide +kernel
private theorem hPK_o0_2 : pluckerChunk 117 37 37 16 154 0 19 cML_o0 rIL_o0 374 40 71 1778820 24496234 = (2404144, 58442566) := by decide +kernel
private theorem hPK_o0_3 : pluckerChunk 117 37 37 16 154 0 19 cML_o0 rIL_o0 374 40 31 2404144 58442566 = (2508490, 67455168) := by decide +kernel
private theorem hPK_o0_4 : pluckerChunk 117 37 37 16 154 0 19 cML_o0 rIL_o0 374 31 0 2508490 67455168 = (2508490, 67455168) := by decide +kernel
private theorem hPK_o0 : pluckerUGFast 117 37 37 16 154 0 = (2508490, 67455168) := by
  apply pluckerUGFast_of_chunk hMF_o0 hsB_o0 hML_o0 hRL_o0
  rw [show 37 + 154 = 40 + 151 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_0]
  rw [show 151 = 40 + 111 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_1]
  rw [show 111 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_2]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_o0_3]
  exact hPK_o0_4
private theorem row_o0_ok : rowCheck win0.lo win0.hi 1 (win0.ones 0) = true := by
  change rowCheck 1641 2040 1 ⟨86, 117, 37, 37, 16, 0, 332780⟩ = true
  exact rowCheck_of_vals hTS_o0 hTR_o0 hPK_o0 (by decide +kernel)

-- Row win0.o1: S=94, D=128, w=40, t=40, u=17, g=1, A=42201
private def cML_o1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 296, 312, 327, 341, 354, 366, 377, 387, 396, 404, 411, 417, 422, 426, 429, 431]
private def rIL_o1 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417]
private theorem hMF_o1 : cFastB 40 40 17 168 40 40 = 432 := by decide +kernel
private theorem hsB_o1 : Nat.sqrt 432 = 20 := by decide +kernel
private theorem hML_o1 : buildCMid 40 40 17 168 (nmin (128 + 1) 40) 0 = cML_o1 := by decide +kernel
private theorem hRL_o1 : buildRInf 1 432 200 1 = rIL_o1 := by decide +kernel
private theorem hTS_o1 : triStatsFast 128 40 40 17 = (47088, 3468348, 1204059) := by decide +kernel
private theorem hTR_o1_0 : triRankChunk 94 40 40 17 80 49 0 = 526272 := by decide +kernel
private theorem hTR_o1_1 : triRankChunk 94 40 40 17 49 0 526272 = 1294116 := by decide +kernel
private theorem hTR_o1 : triRankFastB 94 128 40 40 17 = 1294116 := by
  apply triRankFastB_of_chunk
  rw [show 128 + 1 = 80 + 49 by decide, triRankChunk_add, Nat.zero_add, hTR_o1_0]
  exact hTR_o1_1
private theorem hPK_o1_0 : pluckerChunk 128 40 40 17 168 1 20 cML_o1 rIL_o1 432 40 168 0 0 = (649872, 3278002) := by decide +kernel
private theorem hPK_o1_1 : pluckerChunk 128 40 40 17 168 1 20 cML_o1 rIL_o1 432 40 128 649872 3278002 = (2198923, 31857036) := by decide +kernel
private theorem hPK_o1_2 : pluckerChunk 128 40 40 17 168 1 20 cML_o1 rIL_o1 432 40 88 2198923 31857036 = (3097443, 80614876) := by decide +kernel
private theorem hPK_o1_3 : pluckerChunk 128 40 40 17 168 1 20 cML_o1 rIL_o1 432 40 48 3097443 80614876 = (3337963, 101980059) := by decide +kernel
private theorem hPK_o1_4 : pluckerChunk 128 40 40 17 168 1 20 cML_o1 rIL_o1 432 40 8 3337963 101980059 = (3338584, 102055092) := by decide +kernel
private theorem hPK_o1_5 : pluckerChunk 128 40 40 17 168 1 20 cML_o1 rIL_o1 432 8 0 3338584 102055092 = (3338584, 102055092) := by decide +kernel
private theorem hPK_o1 : pluckerUGFast 128 40 40 17 168 1 = (3338584, 102055092) := by
  apply pluckerUGFast_of_chunk hMF_o1 hsB_o1 hML_o1 hRL_o1
  rw [show 40 + 168 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_0]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_1]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_2]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_3]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o1_4]
  exact hPK_o1_5
private theorem row_o1_ok : rowCheck win0.lo win0.hi 1 (win0.ones 1) = true := by
  change rowCheck 1641 2040 1 ⟨94, 128, 40, 40, 17, 1, 42201⟩ = true
  exact rowCheck_of_vals hTS_o1 hTR_o1 hPK_o1 (by decide +kernel)

-- Row win0.o2: S=105, D=143, w=45, t=44, u=19, g=2, A=1739
private def cML_o2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 369, 387, 404, 420, 435, 449, 462, 474, 485, 495, 504, 512, 519, 525, 530, 534, 537]
private def rIL_o2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520]
private theorem hMF_o2 : cFastB 45 44 19 188 44 45 = 539 := by decide +kernel
private theorem hsB_o2 : Nat.sqrt 539 = 23 := by decide +kernel
private theorem hML_o2 : buildCMid 45 44 19 188 (nmin (143 + 1) 44) 0 = cML_o2 := by decide +kernel
private theorem hRL_o2 : buildRInf 2 539 200 1 = rIL_o2 := by decide +kernel
private theorem hTS_o2 : triStatsFast 143 45 44 19 = (65511, 5394564, 1882755) := by decide +kernel
private theorem hTR_o2_0 : triRankChunk 105 45 44 19 80 64 0 = 587511 := by decide +kernel
private theorem hTR_o2_1 : triRankChunk 105 45 44 19 64 0 587511 = 2006932 := by decide +kernel
private theorem hTR_o2 : triRankFastB 105 143 45 44 19 = 2006932 := by
  apply triRankFastB_of_chunk
  rw [show 143 + 1 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_o2_0]
  exact hTR_o2_1
private theorem hPK_o2_0 : pluckerChunk 143 45 44 19 188 2 23 cML_o2 rIL_o2 539 40 193 0 0 = (734601, 4427085) := by decide +kernel
private theorem hPK_o2_1 : pluckerChunk 143 45 44 19 188 2 23 cML_o2 rIL_o2 539 40 153 734601 4427085 = (2944286, 42480337) := by decide +kernel
private theorem hPK_o2_2 : pluckerChunk 143 45 44 19 188 2 23 cML_o2 rIL_o2 539 40 113 2944286 42480337 = (4403337, 118006214) := by decide +kernel
private theorem hPK_o2_3 : pluckerChunk 143 45 44 19 188 2 23 cML_o2 rIL_o2 539 40 73 4403337 118006214 = (5005082, 171513736) := by decide +kernel
private theorem hPK_o2_4 : pluckerChunk 143 45 44 19 188 2 23 cML_o2 rIL_o2 539 40 33 5005082 171513736 = (5045782, 176386567) := by decide +kernel
private theorem hPK_o2_5 : pluckerChunk 143 45 44 19 188 2 23 cML_o2 rIL_o2 539 33 0 5045782 176386567 = (5045782, 176386567) := by decide +kernel
private theorem hPK_o2 : pluckerUGFast 143 45 44 19 188 2 = (5045782, 176386567) := by
  apply pluckerUGFast_of_chunk hMF_o2 hsB_o2 hML_o2 hRL_o2
  rw [show 45 + 188 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_0]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_1]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_2]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_3]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o2_4]
  exact hPK_o2_5
private theorem row_o2_ok : rowCheck win0.lo win0.hi 1 (win0.ones 2) = true := by
  change rowCheck 1641 2040 1 ⟨105, 143, 45, 44, 19, 2, 1739⟩ = true
  exact rowCheck_of_vals hTS_o2 hTR_o2 hPK_o2 (by decide +kernel)

-- Row win0.o3: S=108, D=147, w=46, t=46, u=19, g=3, A=30448
private def cML_o3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 389, 407, 424, 440, 455, 469, 482, 494, 505, 515, 524, 532, 539, 545, 550, 554, 557, 559]
private def rIL_o3 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558]
private theorem hMF_o3 : cFastB 46 46 19 193 46 46 = 560 := by decide +kernel
private theorem hsB_o3 : Nat.sqrt 560 = 23 := by decide +kernel
private theorem hML_o3 : buildCMid 46 46 19 193 (nmin (147 + 1) 46) 0 = cML_o3 := by decide +kernel
private theorem hRL_o3 : buildRInf 3 560 200 1 = rIL_o3 := by decide +kernel
private theorem hTS_o3 : triStatsFast 147 46 46 19 = (70000, 5922420, 2053590) := by decide +kernel
private theorem hTR_o3_0 : triRankChunk 108 46 46 19 80 68 0 = 593355 := by decide +kernel
private theorem hTR_o3_1 : triRankChunk 108 46 46 19 68 0 593355 = 2208574 := by decide +kernel
private theorem hTR_o3 : triRankFastB 108 147 46 46 19 = 2208574 := by
  apply triRankFastB_of_chunk
  rw [show 147 + 1 = 80 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_o3_0]
  exact hTR_o3_1
private theorem hPK_o3_0 : pluckerChunk 147 46 46 19 193 3 23 cML_o3 rIL_o3 560 40 199 0 0 = (752451, 5286153) := by decide +kernel
private theorem hPK_o3_1 : pluckerChunk 147 46 46 19 193 3 23 cML_o3 rIL_o3 560 40 159 752451 5286153 = (3089888, 48121930) := by decide +kernel
private theorem hPK_o3_2 : pluckerChunk 147 46 46 19 193 3 23 cML_o3 rIL_o3 560 40 119 3089888 48121930 = (4655798, 131283444) := by decide +kernel
private theorem hPK_o3_3 : pluckerChunk 147 46 46 19 193 3 23 cML_o3 rIL_o3 560 40 79 4655798 131283444 = (5328813, 192229441) := by decide +kernel
private theorem hPK_o3_4 : pluckerChunk 147 46 46 19 193 3 23 cML_o3 rIL_o3 560 40 39 5328813 192229441 = (5383777, 198920631) := by decide +kernel
private theorem hPK_o3_5 : pluckerChunk 147 46 46 19 193 3 23 cML_o3 rIL_o3 560 39 0 5383777 198920631 = (5383777, 198920631) := by decide +kernel
private theorem hPK_o3 : pluckerUGFast 147 46 46 19 193 3 = (5383777, 198920631) := by
  apply pluckerUGFast_of_chunk hMF_o3 hsB_o3 hML_o3 hRL_o3
  rw [show 46 + 193 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_0]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_1]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_2]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_3]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_o3_4]
  exact hPK_o3_5
private theorem row_o3_ok : rowCheck win0.lo win0.hi 1 (win0.ones 3) = true := by
  change rowCheck 1641 2040 1 ⟨108, 147, 46, 46, 19, 3, 30448⟩ = true
  exact rowCheck_of_vals hTS_o3 hTR_o3 hPK_o3 (by decide +kernel)

-- Row win0.o4: S=112, D=152, w=48, t=48, u=21, g=4, A=26681
private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 406, 426, 445, 463, 480, 496, 511, 525, 538, 550, 561, 571, 580, 588, 595, 601, 606, 610, 613, 615]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595]
private theorem hMF_o4 : cFastB 48 48 21 200 48 48 = 616 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 616 = 24 := by decide +kernel
private theorem hML_o4 : buildCMid 48 48 21 200 (nmin (152 + 1) 48) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 616 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 152 48 48 21 = (79464, 6960338, 2448061) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 112 48 48 21 80 73 0 = 640299 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 112 48 48 21 73 0 640299 = 2604728 := by decide +kernel
private theorem hTR_o4 : triRankFastB 112 152 48 48 21 = 2604728 := by
  apply triRankFastB_of_chunk
  rw [show 152 + 1 = 80 + 73 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  exact hTR_o4_1
private theorem hPK_o4_0 : pluckerChunk 152 48 48 21 200 4 24 cML_o4 rIL_o4 616 40 208 0 0 = (776251, 6228360) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 152 48 48 21 200 4 24 cML_o4 rIL_o4 616 40 168 776251 6228360 = (3405745, 55211136) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 152 48 48 21 200 4 24 cML_o4 rIL_o4 616 40 128 3405745 55211136 = (5233590, 152015268) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 152 48 48 21 200 4 24 cML_o4 rIL_o4 616 40 88 5233590 152015268 = (6077040, 228614171) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 152 48 48 21 200 4 24 cML_o4 rIL_o4 616 40 48 6077040 228614171 = (6173010, 240383498) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 152 48 48 21 200 4 24 cML_o4 rIL_o4 616 40 8 6173010 240383498 = (6173010, 240383498) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 152 48 48 21 200 4 24 cML_o4 rIL_o4 616 8 0 6173010 240383498 = (6173010, 240383498) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 152 48 48 21 200 4 = (6173010, 240383498) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 48 + 200 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  exact hPK_o4_6
private theorem row_o4_ok : rowCheck win0.lo win0.hi 1 (win0.ones 4) = true := by
  change rowCheck 1641 2040 1 ⟨112, 152, 48, 48, 21, 4, 26681⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

-- Row win0.o5: S=118, D=160, w=51, t=50, u=22, g=5, A=44786
private def cML_o5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 459, 480, 500, 519, 537, 554, 570, 585, 599, 612, 624, 635, 645, 654, 662, 669, 675, 680, 684, 687]
private def rIL_o5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684]
private theorem hMF_o5 : cFastB 51 50 22 211 50 51 = 689 := by decide +kernel
private theorem hsB_o5 : Nat.sqrt 689 = 26 := by decide +kernel
private theorem hML_o5 : buildCMid 51 50 22 211 (nmin (160 + 1) 50) 0 = cML_o5 := by decide +kernel
private theorem hRL_o5 : buildRInf 5 689 200 1 = rIL_o5 := by decide +kernel
private theorem hTS_o5 : triStatsFast 160 51 50 22 = (93385, 8619030, 3050653) := by decide +kernel
private theorem hTR_o5_0 : triRankChunk 118 51 50 22 80 81 0 = 684304 := by decide +kernel
private theorem hTR_o5_1 : triRankChunk 118 51 50 22 80 1 684304 = 3223166 := by decide +kernel
private theorem hTR_o5_2 : triRankChunk 118 51 50 22 1 0 3223166 = 3223284 := by decide +kernel
private theorem hTR_o5 : triRankFastB 118 160 51 50 22 = 3223284 := by
  apply triRankFastB_of_chunk
  rw [show 160 + 1 = 80 + 81 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_0]
  rw [show 81 = 80 + 1 by decide, triRankChunk_add, Nat.zero_add, hTR_o5_1]
  exact hTR_o5_2
private theorem hPK_o5_0 : pluckerChunk 160 51 50 22 211 5 26 cML_o5 rIL_o5 689 40 222 0 0 = (817901, 7378334) := by decide +kernel
private theorem hPK_o5_1 : pluckerChunk 160 51 50 22 211 5 26 cML_o5 rIL_o5 689 40 182 817901 7378334 = (3870932, 64382524) := by decide +kernel
private theorem hPK_o5_2 : pluckerChunk 160 51 50 22 211 5 26 cML_o5 rIL_o5 689 40 142 3870932 64382524 = (6127702, 181740176) := by decide +kernel
private theorem hPK_o5_3 : pluckerChunk 160 51 50 22 211 5 26 cML_o5 rIL_o5 689 40 102 6127702 181740176 = (7282321, 286132171) := by decide +kernel
private theorem hPK_o5_4 : pluckerChunk 160 51 50 22 211 5 26 cML_o5 rIL_o5 689 40 62 7282321 286132171 = (7489459, 311763018) := by decide +kernel
private theorem hPK_o5_5 : pluckerChunk 160 51 50 22 211 5 26 cML_o5 rIL_o5 689 40 22 7489459 311763018 = (7489459, 311763018) := by decide +kernel
private theorem hPK_o5_6 : pluckerChunk 160 51 50 22 211 5 26 cML_o5 rIL_o5 689 22 0 7489459 311763018 = (7489459, 311763018) := by decide +kernel
private theorem hPK_o5 : pluckerUGFast 160 51 50 22 211 5 = (7489459, 311763018) := by
  apply pluckerUGFast_of_chunk hMF_o5 hsB_o5 hML_o5 hRL_o5
  rw [show 51 + 211 = 40 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_0]
  rw [show 222 = 40 + 182 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_1]
  rw [show 182 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_2]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_3]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_4]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_o5_5]
  exact hPK_o5_6
private theorem row_o5_ok : rowCheck win0.lo win0.hi 1 (win0.ones 5) = true := by
  change rowCheck 1641 2040 1 ⟨118, 160, 51, 50, 22, 5, 44786⟩ = true
  exact rowCheck_of_vals hTS_o5 hTR_o5 hPK_o5 (by decide +kernel)

-- Row win0.o6: S=123, D=167, w=53, t=52, u=23, g=6, A=278882
private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 491, 513, 534, 554, 573, 591, 608, 624, 639, 653, 666, 678, 689, 699, 708, 716, 723, 729, 734, 738, 741]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721]
private theorem hMF_o6 : cFastB 53 52 23 220 52 53 = 743 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 743 = 27 := by decide +kernel
private theorem hML_o6 : buildCMid 53 52 23 220 (nmin (167 + 1) 52) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 6 743 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 167 53 52 23 = (105161, 10125218, 3573773) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 123 53 52 23 80 88 0 = 699271 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 123 53 52 23 80 8 699271 = 3764180 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 123 53 52 23 8 0 3764180 = 3778310 := by decide +kernel
private theorem hTR_o6 : triRankFastB 123 167 53 52 23 = 3778310 := by
  apply triRankFastB_of_chunk
  rw [show 167 + 1 = 80 + 88 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 88 = 80 + 8 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  exact hTR_o6_2
private theorem hPK_o6_0 : pluckerChunk 167 53 52 23 220 6 27 cML_o6 rIL_o6 743 40 233 0 0 = (853601, 8552269) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 167 53 52 23 220 6 27 cML_o6 rIL_o6 743 40 193 853601 8552269 = (4244715, 73408133) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 167 53 52 23 220 6 27 cML_o6 rIL_o6 743 40 153 4244715 73408133 = (6864250, 209359772) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 167 53 52 23 220 6 27 cML_o6 rIL_o6 743 40 113 6864250 209359772 = (8295390, 339062572) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 167 53 52 23 220 6 27 cML_o6 rIL_o6 743 40 73 8295390 339062572 = (8635944, 381737883) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 167 53 52 23 220 6 27 cML_o6 rIL_o6 743 40 33 8635944 381737883 = (8636440, 381817320) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 167 53 52 23 220 6 27 cML_o6 rIL_o6 743 33 0 8636440 381817320 = (8636440, 381817320) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 167 53 52 23 220 6 = (8636440, 381817320) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 53 + 220 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  exact hPK_o6_6
private theorem row_o6_ok : rowCheck win0.lo win0.hi 1 (win0.ones 6) = true := by
  change rowCheck 1641 2040 1 ⟨123, 167, 53, 52, 23, 6, 278882⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

-- Row win0.o7: S=128, D=174, w=55, t=55, u=24, g=7, A=27370
private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 475, 500, 524, 547, 569, 590, 610, 629, 647, 664, 680, 695, 709, 722, 734, 745, 755, 764, 772, 779, 785, 790, 794, 797, 799]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786]
private theorem hMF_o7 : cFastB 55 55 24 229 55 55 = 800 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 800 = 28 := by decide +kernel
private theorem hML_o7 : buildCMid 55 55 24 229 (nmin (174 + 1) 55) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 7 800 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 174 55 55 24 = (118000, 11833600, 4167700) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 128 55 55 24 80 95 0 = 714755 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 128 55 55 24 80 15 714755 = 4325441 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 128 55 55 24 15 0 4325441 = 4405341 := by decide +kernel
private theorem hTR_o7 : triRankFastB 128 174 55 55 24 = 4405341 := by
  apply triRankFastB_of_chunk
  rw [show 174 + 1 = 80 + 95 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 95 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  exact hTR_o7_2
private theorem hPK_o7_0 : pluckerChunk 174 55 55 24 229 7 28 cML_o7 rIL_o7 800 40 244 0 0 = (889301, 9797604) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 174 55 55 24 229 7 28 cML_o7 rIL_o7 800 40 204 889301 9797604 = (4632684, 83024675) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 174 55 55 24 229 7 28 cML_o7 rIL_o7 800 40 164 4632684 83024675 = (7655998, 239224848) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 174 55 55 24 229 7 28 cML_o7 rIL_o7 800 40 124 7655998 239224848 = (9400118, 397281848) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 174 55 55 24 229 7 28 cML_o7 rIL_o7 800 40 84 9400118 397281848 = (9920808, 463147091) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 174 55 55 24 229 7 28 cML_o7 rIL_o7 800 40 44 9920808 463147091 = (9927912, 464279478) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 174 55 55 24 229 7 28 cML_o7 rIL_o7 800 40 4 9927912 464279478 = (9927912, 464279478) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 174 55 55 24 229 7 28 cML_o7 rIL_o7 800 4 0 9927912 464279478 = (9927912, 464279478) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 174 55 55 24 229 7 = (9927912, 464279478) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 55 + 229 = 40 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 244 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  exact hPK_o7_7
private theorem row_o7_ok : rowCheck win0.lo win0.hi 1 (win0.ones 7) = true := by
  change rowCheck 1641 2040 1 ⟨128, 174, 55, 55, 24, 7, 27370⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

-- Row win0.o8: S=132, D=179, w=58, t=58, u=26, g=8, A=25375
private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 566, 591, 615, 638, 660, 681, 701, 720, 738, 755, 771, 786, 800, 813, 825, 836, 846, 855, 863, 870, 876, 881, 885, 888, 890]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884]
private theorem hMF_o8 : cFastB 58 58 26 237 58 58 = 891 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 891 = 29 := by decide +kernel
private theorem hML_o8 : buildCMid 58 58 26 237 (nmin (179 + 1) 58) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 891 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 179 58 58 26 = (134541, 13924845, 5021208) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 132 58 58 26 80 100 0 = 795806 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 132 58 58 26 80 20 795806 = 4991513 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 132 58 58 26 20 0 4991513 = 5172848 := by decide +kernel
private theorem hTR_o8 : triRankFastB 132 179 58 58 26 = 5172848 := by
  apply triRankFastB_of_chunk
  rw [show 179 + 1 = 80 + 100 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 100 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  exact hTR_o8_2
private theorem hPK_o8_0 : pluckerChunk 179 58 58 26 237 8 29 cML_o8 rIL_o8 891 40 255 0 0 = (913101, 10971861) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 179 58 58 26 237 8 29 cML_o8 rIL_o8 891 40 215 913101 10971861 = (5055552, 92246333) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 179 58 58 26 237 8 29 cML_o8 rIL_o8 891 40 175 5055552 92246333 = (8601090, 270475827) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 179 58 58 26 237 8 29 cML_o8 rIL_o8 891 40 135 8601090 270475827 = (10723190, 460027227) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 179 58 58 26 237 8 29 cML_o8 rIL_o8 891 40 95 10723190 460027227 = (11456580, 552426042) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 179 58 58 26 237 8 29 cML_o8 rIL_o8 891 40 55 11456580 552426042 = (11481603, 556391456) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 179 58 58 26 237 8 29 cML_o8 rIL_o8 891 40 15 11481603 556391456 = (11481603, 556391456) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 179 58 58 26 237 8 29 cML_o8 rIL_o8 891 15 0 11481603 556391456 = (11481603, 556391456) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 179 58 58 26 237 8 = (11481603, 556391456) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 58 + 237 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  exact hPK_o8_7
private theorem row_o8_ok : rowCheck win0.lo win0.hi 1 (win0.ones 8) = true := by
  change rowCheck 1641 2040 1 ⟨132, 179, 58, 58, 26, 8, 25375⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

-- Row win0.h0: S=51, D=69, w=21, t=21, u=9, g=1, A=73
private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129]
private theorem hMF_h0 : cFastB 21 21 9 90 21 21 = 130 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 130 = 11 := by decide +kernel
private theorem hML_h0 : buildCMid 21 21 9 90 (nmin (69 + 1) 21) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 130 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 69 21 21 9 = (7735, 306020, 103315) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 51 21 21 9 70 0 0 = 117796 := by decide +kernel
private theorem hTR_h0 : triRankFastB 51 69 21 21 9 = 117796 := by
  apply triRankFastB_of_chunk
  exact hTR_h0_0
private theorem hPK_h0_0 : pluckerChunk 69 21 21 9 90 1 11 cML_h0 rIL_h0 130 40 71 0 0 = (177120, 1411012) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 69 21 21 9 90 1 11 cML_h0 rIL_h0 130 40 31 177120 1411012 = (285521, 4929054) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 69 21 21 9 90 1 11 cML_h0 rIL_h0 130 31 0 285521 4929054 = (286435, 4984943) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 69 21 21 9 90 1 = (286435, 4984943) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 21 + 90 = 40 + 71 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 71 = 40 + 31 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  exact hPK_h0_2
private theorem row_h0_ok : rowCheck win0.lo win0.hi 2 (win0.h0) = true := by
  change rowCheck 1641 2040 2 ⟨51, 69, 21, 21, 9, 1, 73⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

-- Row win0.h1: S=102, D=139, w=44, t=44, u=18, g=15, A=143
private def cML_h1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 360, 377, 393, 408, 422, 435, 447, 458, 468, 477, 485, 492, 498, 503, 507, 510, 512]
private def rIL_h1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510]
private theorem hMF_h1 : cFastB 44 44 18 183 44 44 = 513 := by decide +kernel
private theorem hsB_h1 : Nat.sqrt 513 = 22 := by decide +kernel
private theorem hML_h1 : buildCMid 44 44 18 183 (nmin (139 + 1) 44) 0 = cML_h1 := by decide +kernel
private theorem hRL_h1 : buildRInf 15 513 200 1 = rIL_h1 := by decide +kernel
private theorem hTS_h1 : triStatsFast 139 44 44 18 = (60534, 4849731, 1695522) := by decide +kernel
private theorem hTR_h1_0 : triRankChunk 102 44 44 18 80 60 0 = 576146 := by decide +kernel
private theorem hTR_h1_1 : triRankChunk 102 44 44 18 60 0 576146 = 1798284 := by decide +kernel
private theorem hTR_h1 : triRankFastB 102 139 44 44 18 = 1798284 := by
  apply triRankFastB_of_chunk
  rw [show 139 + 1 = 80 + 60 by decide, triRankChunk_add, Nat.zero_add, hTR_h1_0]
  exact hTR_h1_1
private theorem hPK_h1_0 : pluckerChunk 139 44 44 18 183 15 22 cML_h1 rIL_h1 513 40 187 0 0 = (633117, 12054492) := by decide +kernel
private theorem hPK_h1_1 : pluckerChunk 139 44 44 18 183 15 22 cML_h1 rIL_h1 513 40 147 633117 12054492 = (2292157, 70559952) := by decide +kernel
private theorem hPK_h1_2 : pluckerChunk 139 44 44 18 183 15 22 cML_h1 rIL_h1 513 40 107 2292157 70559952 = (3152457, 133743052) := by decide +kernel
private theorem hPK_h1_3 : pluckerChunk 139 44 44 18 183 15 22 cML_h1 rIL_h1 513 40 67 3152457 133743052 = (3287136, 148073861) := by decide +kernel
private theorem hPK_h1_4 : pluckerChunk 139 44 44 18 183 15 22 cML_h1 rIL_h1 513 40 27 3287136 148073861 = (3287136, 148073861) := by decide +kernel
private theorem hPK_h1_5 : pluckerChunk 139 44 44 18 183 15 22 cML_h1 rIL_h1 513 27 0 3287136 148073861 = (3287136, 148073861) := by decide +kernel
private theorem hPK_h1 : pluckerUGFast 139 44 44 18 183 15 = (3287136, 148073861) := by
  apply pluckerUGFast_of_chunk hMF_h1 hsB_h1 hML_h1 hRL_h1
  rw [show 44 + 183 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_0]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_1]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_2]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_3]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_h1_4]
  exact hPK_h1_5
private theorem row_h1_ok : rowCheck win0.lo win0.hi 2 (win0.h1) = true := by
  change rowCheck 1641 2040 2 ⟨102, 139, 44, 44, 18, 15, 143⟩ = true
  exact rowCheck_of_vals hTS_h1 hTR_h1 hPK_h1 (by decide +kernel)

theorem win0_ok : windowCheck win0 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o0_ok row_o1_ok row_o2_ok row_o3_ok row_o4_ok row_o5_ok row_o6_ok row_o7_ok row_o8_ok
    row_h0_ok row_h1_ok

end Koala7000.MiddleBanks
