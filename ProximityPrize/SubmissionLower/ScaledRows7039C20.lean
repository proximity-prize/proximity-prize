import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 20000000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks
def sheet20 : Device := ⟨⟨105, 144, 40, 40, 16, 24, 363⟩, 25000000, 16⟩

private def cML_z20 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 305, 320, 334, 347, 359, 370, 380, 389, 397, 404, 410, 415, 419, 422, 424]
private def rIL_z20 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404]
private theorem hMF_z20 : cFastB 40 40 16 184 40 40 = 425 := by decide +kernel
private theorem hsB_z20 : Nat.sqrt 425 = 20 := by decide +kernel
private theorem hML_z20 : buildCMid 40 40 16 184 (nmin (144 + 1) 40) 0 = cML_z20 := by decide +kernel
private theorem hRL_z20 : buildRInf 16 425 200 1 = rIL_z20 := by decide +kernel
private theorem hPK_z20_0 : pluckerChunk 144 40 40 16 184 16 20 cML_z20 rIL_z20 425 40 184 0 0 = (653340, 13121310) := by decide +kernel
private theorem hPK_z20_1 : pluckerChunk 144 40 40 16 184 16 20 cML_z20 rIL_z20 425 40 144 653340 13121310 = (2081971, 69736948) := by decide +kernel
private theorem hPK_z20_2 : pluckerChunk 144 40 40 16 184 16 20 cML_z20 rIL_z20 425 40 104 2081971 69736948 = (2830711, 128442508) := by decide +kernel
private theorem hPK_z20_3 : pluckerChunk 144 40 40 16 184 16 20 cML_z20 rIL_z20 425 40 64 2830711 128442508 = (2960713, 142924787) := by decide +kernel
private theorem hPK_z20_4 : pluckerChunk 144 40 40 16 184 16 20 cML_z20 rIL_z20 425 40 24 2960713 142924787 = (2960713, 142924787) := by decide +kernel
private theorem hPK_z20_5 : pluckerChunk 144 40 40 16 184 16 20 cML_z20 rIL_z20 425 24 0 2960713 142924787 = (2960713, 142924787) := by decide +kernel
private theorem hPK_z20 : pluckerUGFast 144 40 40 16 184 16 = (2960713, 142924787) := by
  apply pluckerUGFast_of_chunk hMF_z20 hsB_z20 hML_z20 hRL_z20
  rw [show 40 + 184 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_z20_0]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_z20_1]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_z20_2]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_z20_3]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_z20_4]
  exact hPK_z20_5
private def cML_v20 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 305, 320, 334, 347, 359, 370, 380, 389, 397, 404, 410, 415, 419, 422, 424]
private def rIL_v20 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397]
private theorem hMF_v20 : cFastB 40 40 16 184 40 40 = 425 := by decide +kernel
private theorem hsB_v20 : Nat.sqrt 425 = 20 := by decide +kernel
private theorem hML_v20 : buildCMid 40 40 16 184 (nmin (144 + 1) 40) 0 = cML_v20 := by decide +kernel
private theorem hRL_v20 : buildRInf 24 425 200 1 = rIL_v20 := by decide +kernel
private theorem hTS_v20 : triStatsFast 144 40 40 16 = (53125, 4340100, 1353200) := by decide +kernel
private theorem hTR_v20_0 : triRankChunk 105 40 40 16 80 65 0 = 426564 := by decide +kernel
private theorem hTR_v20_1 : triRankChunk 105 40 40 16 65 0 426564 = 1647589 := by decide +kernel
private theorem hTR_v20 : triRankFastB 105 144 40 40 16 = 1647589 := by
  apply triRankFastB_of_chunk
  rw [show 144 + 1 = 80 + 65 by decide, triRankChunk_add, Nat.zero_add, hTR_v20_0]
  exact hTR_v20_1
private theorem hPK_v20_0 : pluckerChunk 144 40 40 16 184 24 20 cML_v20 rIL_v20 425 40 184 0 0 = (606012, 17021726) := by decide +kernel
private theorem hPK_v20_1 : pluckerChunk 144 40 40 16 184 24 20 cML_v20 rIL_v20 425 40 144 606012 17021726 = (1895740, 78497759) := by decide +kernel
private theorem hPK_v20_2 : pluckerChunk 144 40 40 16 184 24 20 cML_v20 rIL_v20 425 40 104 1895740 78497759 = (2505400, 130951498) := by decide +kernel
private theorem hPK_v20_3 : pluckerChunk 144 40 40 16 184 24 20 cML_v20 rIL_v20 425 40 64 2505400 130951498 = (2565532, 138036717) := by decide +kernel
private theorem hPK_v20_4 : pluckerChunk 144 40 40 16 184 24 20 cML_v20 rIL_v20 425 40 24 2565532 138036717 = (2565532, 138036717) := by decide +kernel
private theorem hPK_v20_5 : pluckerChunk 144 40 40 16 184 24 20 cML_v20 rIL_v20 425 24 0 2565532 138036717 = (2565532, 138036717) := by decide +kernel
private theorem hPK_v20 : pluckerUGFast 144 40 40 16 184 24 = (2565532, 138036717) := by
  apply pluckerUGFast_of_chunk hMF_v20 hsB_v20 hML_v20 hRL_v20
  rw [show 40 + 184 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_v20_0]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_v20_1]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_v20_2]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_v20_3]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_v20_4]
  exact hPK_v20_5

theorem entry20_2751 : proved 2751 2900 sheet20 := by
  change skewCheck 2751 2900 25000000 16 ⟨105, 144, 40, 40, 16, 24, 363⟩ = true
  exact skewCheck_of_vals hTS_v20 hTR_v20 hPK_z20 hPK_v20 (by decide +kernel)

def sheet48 : Device := ⟨⟨77, 105, 32, 32, 13, 22, 155⟩, 459, 1⟩

private def cML_z48 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_z48 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269]
private theorem hMF_z48 : cFastB 32 32 13 137 32 32 = 280 := by decide +kernel
private theorem hsB_z48 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem hML_z48 : buildCMid 32 32 13 137 (nmin (105 + 1) 32) 0 = cML_z48 := by decide +kernel
private theorem hRL_z48 : buildRInf 1 280 200 1 = rIL_z48 := by decide +kernel
private theorem hPK_z48_0 : pluckerChunk 105 32 32 13 137 1 16 cML_z48 rIL_z48 280 40 129 0 0 = (466222, 2584024) := by decide +kernel
private theorem hPK_z48_1 : pluckerChunk 105 32 32 13 137 1 16 cML_z48 rIL_z48 280 40 89 466222 2584024 = (1174280, 20172569) := by decide +kernel
private theorem hPK_z48_2 : pluckerChunk 105 32 32 13 137 1 16 cML_z48 rIL_z48 280 40 49 1174280 20172569 = (1441556, 36397702) := by decide +kernel
private theorem hPK_z48_3 : pluckerChunk 105 32 32 13 137 1 16 cML_z48 rIL_z48 280 40 9 1441556 36397702 = (1449410, 37106325) := by decide +kernel
private theorem hPK_z48_4 : pluckerChunk 105 32 32 13 137 1 16 cML_z48 rIL_z48 280 9 0 1449410 37106325 = (1449410, 37106325) := by decide +kernel
private theorem hPK_z48 : pluckerUGFast 105 32 32 13 137 1 = (1449410, 37106325) := by
  apply pluckerUGFast_of_chunk hMF_z48 hsB_z48 hML_z48 hRL_z48
  rw [show 32 + 137 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_z48_0]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_z48_1]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_z48_2]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_z48_3]
  exact hPK_z48_4
private def cML_v48 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_v48 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271]
private theorem hMF_v48 : cFastB 32 32 13 137 32 32 = 280 := by decide +kernel
private theorem hsB_v48 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem hML_v48 : buildCMid 32 32 13 137 (nmin (105 + 1) 32) 0 = cML_v48 := by decide +kernel
private theorem hRL_v48 : buildRInf 22 280 200 1 = rIL_v48 := by decide +kernel
private theorem hTS_v48 : triStatsFast 105 32 32 13 = (25200, 1517670, 512190) := by decide +kernel
private theorem hTR_v48_0 : triRankChunk 77 32 32 13 80 26 0 = 402119 := by decide +kernel
private theorem hTR_v48_1 : triRankChunk 77 32 32 13 26 0 402119 = 570035 := by decide +kernel
private theorem hTR_v48 : triRankFastB 77 105 32 32 13 = 570035 := by
  apply triRankFastB_of_chunk
  rw [show 105 + 1 = 80 + 26 by decide, triRankChunk_add, Nat.zero_add, hTR_v48_0]
  exact hTR_v48_1
private theorem hPK_v48_0 : pluckerChunk 105 32 32 13 137 22 16 cML_v48 rIL_v48 280 40 129 0 0 = (349430, 9527234) := by decide +kernel
private theorem hPK_v48_1 : pluckerChunk 105 32 32 13 137 22 16 cML_v48 rIL_v48 280 40 89 349430 9527234 = (751230, 29941034) := by decide +kernel
private theorem hPK_v48_2 : pluckerChunk 105 32 32 13 137 22 16 cML_v48 rIL_v48 280 40 49 751230 29941034 = (789405, 33061621) := by decide +kernel
private theorem hPK_v48_3 : pluckerChunk 105 32 32 13 137 22 16 cML_v48 rIL_v48 280 40 9 789405 33061621 = (789405, 33061621) := by decide +kernel
private theorem hPK_v48_4 : pluckerChunk 105 32 32 13 137 22 16 cML_v48 rIL_v48 280 9 0 789405 33061621 = (789405, 33061621) := by decide +kernel
private theorem hPK_v48 : pluckerUGFast 105 32 32 13 137 22 = (789405, 33061621) := by
  apply pluckerUGFast_of_chunk hMF_v48 hsB_v48 hML_v48 hRL_v48
  rw [show 32 + 137 = 40 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_v48_0]
  rw [show 129 = 40 + 89 by decide, pluckerChunk_add, Nat.zero_add, hPK_v48_1]
  rw [show 89 = 40 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_v48_2]
  rw [show 49 = 40 + 9 by decide, pluckerChunk_add, Nat.zero_add, hPK_v48_3]
  exact hPK_v48_4

theorem entry48_2341 : proved 2341 2600 sheet48 := by
  change skewCheck 2341 2600 459 1 ⟨77, 105, 32, 32, 13, 22, 155⟩ = true
  exact skewCheck_of_vals hTS_v48 hTR_v48 hPK_z48 hPK_v48 (by decide +kernel)

def sheet76 : Device := ⟨⟨70, 95, 30, 30, 13, 10, 76⟩, 279, 1⟩

private def cML_z76 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_z76 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237]
private theorem hMF_z76 : cFastB 30 30 13 125 30 30 = 252 := by decide +kernel
private theorem hsB_z76 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem hML_z76 : buildCMid 30 30 13 125 (nmin (95 + 1) 30) 0 = cML_z76 := by decide +kernel
private theorem hRL_z76 : buildRInf 1 252 200 1 = rIL_z76 := by decide +kernel
private theorem hPK_z76_0 : pluckerChunk 95 30 30 13 125 1 15 cML_z76 rIL_z76 252 40 115 0 0 = (395767, 2281347) := by decide +kernel
private theorem hPK_z76_1 : pluckerChunk 95 30 30 13 125 1 15 cML_z76 rIL_z76 252 40 75 395767 2281347 = (922930, 16106189) := by decide +kernel
private theorem hPK_z76_2 : pluckerChunk 95 30 30 13 125 1 15 cML_z76 rIL_z76 252 40 35 922930 16106189 = (1062821, 24505504) := by decide +kernel
private theorem hPK_z76_3 : pluckerChunk 95 30 30 13 125 1 15 cML_z76 rIL_z76 252 35 0 1062821 24505504 = (1062881, 24511004) := by decide +kernel
private theorem hPK_z76 : pluckerUGFast 95 30 30 13 125 1 = (1062881, 24511004) := by
  apply pluckerUGFast_of_chunk hMF_z76 hsB_z76 hML_z76 hRL_z76
  rw [show 30 + 125 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_z76_0]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_z76_1]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_z76_2]
  exact hPK_z76_3
private def cML_v76 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_v76 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235]
private theorem hMF_v76 : cFastB 30 30 13 125 30 30 = 252 := by decide +kernel
private theorem hsB_v76 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem hML_v76 : buildCMid 30 30 13 125 (nmin (95 + 1) 30) 0 = cML_v76 := by decide +kernel
private theorem hRL_v76 : buildRInf 10 252 200 1 = rIL_v76 := by decide +kernel
private theorem hTS_v76 : triStatsFast 95 30 30 13 = (20412, 1117221, 391125) := by decide +kernel
private theorem hTR_v76_0 : triRankChunk 70 30 30 13 80 16 0 = 372540 := by decide +kernel
private theorem hTR_v76_1 : triRankChunk 70 30 30 13 16 0 372540 = 420259 := by decide +kernel
private theorem hTR_v76 : triRankFastB 70 95 30 30 13 = 420259 := by
  apply triRankFastB_of_chunk
  rw [show 95 + 1 = 80 + 16 by decide, triRankChunk_add, Nat.zero_add, hTR_v76_0]
  exact hTR_v76_1
private theorem hPK_v76_0 : pluckerChunk 95 30 30 13 125 10 15 cML_v76 rIL_v76 252 40 115 0 0 = (344634, 5389171) := by decide +kernel
private theorem hPK_v76_1 : pluckerChunk 95 30 30 13 125 10 15 cML_v76 rIL_v76 252 40 75 344634 5389171 = (723794, 20599691) := by decide +kernel
private theorem hPK_v76_2 : pluckerChunk 95 30 30 13 125 10 15 cML_v76 rIL_v76 252 40 35 723794 20599691 = (765689, 23577465) := by decide +kernel
private theorem hPK_v76_3 : pluckerChunk 95 30 30 13 125 10 15 cML_v76 rIL_v76 252 35 0 765689 23577465 = (765689, 23577465) := by decide +kernel
private theorem hPK_v76 : pluckerUGFast 95 30 30 13 125 10 = (765689, 23577465) := by
  apply pluckerUGFast_of_chunk hMF_v76 hsB_v76 hML_v76 hRL_v76
  rw [show 30 + 125 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_v76_0]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_v76_1]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_v76_2]
  exact hPK_v76_3

theorem entry76_2601 : proved 2601 2750 sheet76 := by
  change skewCheck 2601 2750 279 1 ⟨70, 95, 30, 30, 13, 10, 76⟩ = true
  exact skewCheck_of_vals hTS_v76 hTR_v76 hPK_z76 hPK_v76 (by decide +kernel)

def sheet104 : Device := ⟨⟨60, 82, 24, 24, 9, 16, 163⟩, 319, 0⟩

private def cML_z104 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_z104 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156]
private theorem hMF_z104 : cFastB 24 24 9 106 24 24 = 160 := by decide +kernel
private theorem hsB_z104 : Nat.sqrt 160 = 12 := by decide +kernel
private theorem hML_z104 : buildCMid 24 24 9 106 (nmin (82 + 1) 24) 0 = cML_z104 := by decide +kernel
private theorem hRL_z104 : buildRInf 0 160 200 1 = rIL_z104 := by decide +kernel
private theorem hPK_z104_0 : pluckerChunk 82 24 24 9 106 0 12 cML_z104 rIL_z104 160 40 90 0 0 = (259911, 1509018) := by decide +kernel
private theorem hPK_z104_1 : pluckerChunk 82 24 24 9 106 0 12 cML_z104 rIL_z104 160 40 50 259911 1509018 = (502267, 8671238) := by decide +kernel
private theorem hPK_z104_2 : pluckerChunk 82 24 24 9 106 0 12 cML_z104 rIL_z104 160 40 10 502267 8671238 = (530685, 10374846) := by decide +kernel
private theorem hPK_z104_3 : pluckerChunk 82 24 24 9 106 0 12 cML_z104 rIL_z104 160 10 0 530685 10374846 = (530685, 10374846) := by decide +kernel
private theorem hPK_z104 : pluckerUGFast 82 24 24 9 106 0 = (530685, 10374846) := by
  apply pluckerUGFast_of_chunk hMF_z104 hsB_z104 hML_z104 hRL_z104
  rw [show 24 + 106 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_z104_0]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_z104_1]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_z104_2]
  exact hPK_z104_3
private def cML_v104 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_v104 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147]
private theorem hMF_v104 : cFastB 24 24 9 106 24 24 = 160 := by decide +kernel
private theorem hsB_v104 : Nat.sqrt 160 = 12 := by decide +kernel
private theorem hML_v104 : buildCMid 24 24 9 106 (nmin (82 + 1) 24) 0 = cML_v104 := by decide +kernel
private theorem hRL_v104 : buildRInf 16 160 200 1 = rIL_v104 := by decide +kernel
private theorem hTS_v104 : triStatsFast 82 24 24 9 = (11360, 531560, 171005) := by decide +kernel
private theorem hTR_v104_0 : triRankChunk 60 24 24 9 80 3 0 = 201189 := by decide +kernel
private theorem hTR_v104_1 : triRankChunk 60 24 24 9 3 0 201189 = 201774 := by decide +kernel
private theorem hTR_v104 : triRankFastB 60 82 24 24 9 = 201774 := by
  apply triRankFastB_of_chunk
  rw [show 82 + 1 = 80 + 3 by decide, triRankChunk_add, Nat.zero_add, hTR_v104_0]
  exact hTR_v104_1
private theorem hPK_v104_0 : pluckerChunk 82 24 24 9 106 16 12 cML_v104 rIL_v104 160 40 90 0 0 = (188070, 4446705) := by decide +kernel
private theorem hPK_v104_1 : pluckerChunk 82 24 24 9 106 16 12 cML_v104 rIL_v104 160 40 50 188070 4446705 = (291151, 9380912) := by decide +kernel
private theorem hPK_v104_2 : pluckerChunk 82 24 24 9 106 16 12 cML_v104 rIL_v104 160 40 10 291151 9380912 = (291151, 9380912) := by decide +kernel
private theorem hPK_v104_3 : pluckerChunk 82 24 24 9 106 16 12 cML_v104 rIL_v104 160 10 0 291151 9380912 = (291151, 9380912) := by decide +kernel
private theorem hPK_v104 : pluckerUGFast 82 24 24 9 106 16 = (291151, 9380912) := by
  apply pluckerUGFast_of_chunk hMF_v104 hsB_v104 hML_v104 hRL_v104
  rw [show 24 + 106 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_v104_0]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_v104_1]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_v104_2]
  exact hPK_v104_3

theorem entry104_2751 : proved 2751 2900 sheet104 := by
  change skewCheck 2751 2900 319 0 ⟨60, 82, 24, 24, 9, 16, 163⟩ = true
  exact skewCheck_of_vals hTS_v104 hTR_v104 hPK_z104 hPK_v104 (by decide +kernel)

def sheet132 : Device := ⟨⟨53, 73, 20, 20, 6, 2, 104⟩, 8500000, 6⟩

private def cML_z132 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 77, 84, 90, 95, 99, 102, 104]
private def rIL_z132 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93]
private theorem hMF_z132 : cFastB 20 20 6 93 20 20 = 105 := by decide +kernel
private theorem hsB_z132 : Nat.sqrt 105 = 10 := by decide +kernel
private theorem hML_z132 : buildCMid 20 20 6 93 (nmin (73 + 1) 20) 0 = cML_z132 := by decide +kernel
private theorem hRL_z132 : buildRInf 6 105 200 1 = rIL_z132 := by decide +kernel
private theorem hPK_z132_0 : pluckerChunk 73 20 20 6 93 6 10 cML_z132 rIL_z132 105 40 73 0 0 = (141097, 2126561) := by decide +kernel
private theorem hPK_z132_1 : pluckerChunk 73 20 20 6 93 6 10 cML_z132 rIL_z132 105 40 33 141097 2126561 = (206552, 4815676) := by decide +kernel
private theorem hPK_z132_2 : pluckerChunk 73 20 20 6 93 6 10 cML_z132 rIL_z132 105 33 0 206552 4815676 = (206552, 4815676) := by decide +kernel
private theorem hPK_z132 : pluckerUGFast 73 20 20 6 93 6 = (206552, 4815676) := by
  apply pluckerUGFast_of_chunk hMF_z132 hsB_z132 hML_z132 hRL_z132
  rw [show 20 + 93 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_z132_0]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_z132_1]
  exact hPK_z132_2
private def cML_v132 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 77, 84, 90, 95, 99, 102, 104]
private def rIL_v132 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101]
private theorem hMF_v132 : cFastB 20 20 6 93 20 20 = 105 := by decide +kernel
private theorem hsB_v132 : Nat.sqrt 105 = 10 := by decide +kernel
private theorem hML_v132 : buildCMid 20 20 6 93 (nmin (73 + 1) 20) 0 = cML_v132 := by decide +kernel
private theorem hRL_v132 : buildRInf 2 105 200 1 = rIL_v132 := by decide +kernel
private theorem hTS_v132 : triStatsFast 73 20 20 6 = (6720, 277690, 81396) := by decide +kernel
private theorem hTR_v132_0 : triRankChunk 53 20 20 6 74 0 0 = 105924 := by decide +kernel
private theorem hTR_v132 : triRankFastB 53 73 20 20 6 = 105924 := by
  apply triRankFastB_of_chunk
  exact hTR_v132_0
private theorem hPK_v132_0 : pluckerChunk 73 20 20 6 93 2 10 cML_v132 rIL_v132 105 40 73 0 0 = (155808, 1594654) := by decide +kernel
private theorem hPK_v132_1 : pluckerChunk 73 20 20 6 93 2 10 cML_v132 rIL_v132 105 40 33 155808 1594654 = (244888, 4869783) := by decide +kernel
private theorem hPK_v132_2 : pluckerChunk 73 20 20 6 93 2 10 cML_v132 rIL_v132 105 33 0 244888 4869783 = (245536, 4912501) := by decide +kernel
private theorem hPK_v132 : pluckerUGFast 73 20 20 6 93 2 = (245536, 4912501) := by
  apply pluckerUGFast_of_chunk hMF_v132 hsB_v132 hML_v132 hRL_v132
  rw [show 20 + 93 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_v132_0]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_v132_1]
  exact hPK_v132_2

theorem entry132_3201 : proved 3201 3429 sheet132 := by
  change skewCheck 3201 3429 8500000 6 ⟨53, 73, 20, 20, 6, 2, 104⟩ = true
  exact skewCheck_of_vals hTS_v132 hTR_v132 hPK_z132 hPK_v132 (by decide +kernel)

def sheet160 : Device := ⟨⟨43, 59, 18, 18, 7, 0, 97⟩, 139, 0⟩

private def cML_z160 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_z160 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90]
private theorem hMF_z160 : cFastB 18 18 7 77 18 18 = 96 := by decide +kernel
private theorem hsB_z160 : Nat.sqrt 96 = 9 := by decide +kernel
private theorem hML_z160 : buildCMid 18 18 7 77 (nmin (59 + 1) 18) 0 = cML_z160 := by decide +kernel
private theorem hRL_z160 : buildRInf 0 96 200 1 = rIL_z160 := by decide +kernel
private theorem hPK_z160_0 : pluckerChunk 59 18 18 7 77 0 9 cML_z160 rIL_z160 96 40 55 0 0 = (118075, 881521) := by decide +kernel
private theorem hPK_z160_1 : pluckerChunk 59 18 18 7 77 0 9 cML_z160 rIL_z160 96 40 15 118075 881521 = (165493, 2331571) := by decide +kernel
private theorem hPK_z160_2 : pluckerChunk 59 18 18 7 77 0 9 cML_z160 rIL_z160 96 15 0 165493 2331571 = (165493, 2331571) := by decide +kernel
private theorem hPK_z160 : pluckerUGFast 59 18 18 7 77 0 = (165493, 2331571) := by
  apply pluckerUGFast_of_chunk hMF_z160 hsB_z160 hML_z160 hRL_z160
  rw [show 18 + 77 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_z160_0]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_z160_1]
  exact hPK_z160_2
private def cML_v160 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_v160 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90]
private theorem hMF_v160 : cFastB 18 18 7 77 18 18 = 96 := by decide +kernel
private theorem hsB_v160 : Nat.sqrt 96 = 9 := by decide +kernel
private theorem hML_v160 : buildCMid 18 18 7 77 (nmin (59 + 1) 18) 0 = cML_v160 := by decide +kernel
private theorem hRL_v160 : buildRInf 0 96 200 1 = rIL_v160 := by decide +kernel
private theorem hTS_v160 : triStatsFast 59 18 18 7 = (4896, 165640, 55268) := by decide +kernel
private theorem hTR_v160_0 : triRankChunk 43 18 18 7 60 0 0 = 61911 := by decide +kernel
private theorem hTR_v160 : triRankFastB 43 59 18 18 7 = 61911 := by
  apply triRankFastB_of_chunk
  exact hTR_v160_0
private theorem hPK_v160_0 : pluckerChunk 59 18 18 7 77 0 9 cML_v160 rIL_v160 96 40 55 0 0 = (118075, 881521) := by decide +kernel
private theorem hPK_v160_1 : pluckerChunk 59 18 18 7 77 0 9 cML_v160 rIL_v160 96 40 15 118075 881521 = (165493, 2331571) := by decide +kernel
private theorem hPK_v160_2 : pluckerChunk 59 18 18 7 77 0 9 cML_v160 rIL_v160 96 15 0 165493 2331571 = (165493, 2331571) := by decide +kernel
private theorem hPK_v160 : pluckerUGFast 59 18 18 7 77 0 = (165493, 2331571) := by
  apply pluckerUGFast_of_chunk hMF_v160 hsB_v160 hML_v160 hRL_v160
  rw [show 18 + 77 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_v160_0]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_v160_1]
  exact hPK_v160_2

theorem entry160_2031 : proved 2031 2340 sheet160 := by
  change skewCheck 2031 2340 139 0 ⟨43, 59, 18, 18, 7, 0, 97⟩ = true
  exact skewCheck_of_vals hTS_v160 hTR_v160 hPK_z160 hPK_v160 (by decide +kernel)

def sheet188 : Device := ⟨⟨36, 49, 14, 14, 5, 0, 130⟩, 229, 0⟩

private def cML_z188 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_z188 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem hMF_z188 : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem hsB_z188 : Nat.sqrt 60 = 7 := by decide +kernel
private theorem hML_z188 : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_z188 := by decide +kernel
private theorem hRL_z188 : buildRInf 0 60 200 1 = rIL_z188 := by decide +kernel
private theorem hPK_z188_0 : pluckerChunk 49 14 14 5 63 0 7 cML_z188 rIL_z188 60 40 37 0 0 = (61270, 538967) := by decide +kernel
private theorem hPK_z188_1 : pluckerChunk 49 14 14 5 63 0 7 cML_z188 rIL_z188 60 37 0 61270 538967 = (71782, 865907) := by decide +kernel
private theorem hPK_z188 : pluckerUGFast 49 14 14 5 63 0 = (71782, 865907) := by
  apply pluckerUGFast_of_chunk hMF_z188 hsB_z188 hML_z188 hRL_z188
  rw [show 14 + 63 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_z188_0]
  exact hPK_z188_1
private def cML_v188 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_v188 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem hMF_v188 : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem hsB_v188 : Nat.sqrt 60 = 7 := by decide +kernel
private theorem hML_v188 : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_v188 := by decide +kernel
private theorem hRL_v188 : buildRInf 0 60 200 1 = rIL_v188 := by decide +kernel
private theorem hTS_v188 : triStatsFast 49 14 14 5 = (2580, 71905, 22335) := by decide +kernel
private theorem hTR_v188_0 : triRankChunk 36 14 14 5 50 0 0 = 28020 := by decide +kernel
private theorem hTR_v188 : triRankFastB 36 49 14 14 5 = 28020 := by
  apply triRankFastB_of_chunk
  exact hTR_v188_0
private theorem hPK_v188_0 : pluckerChunk 49 14 14 5 63 0 7 cML_v188 rIL_v188 60 40 37 0 0 = (61270, 538967) := by decide +kernel
private theorem hPK_v188_1 : pluckerChunk 49 14 14 5 63 0 7 cML_v188 rIL_v188 60 37 0 61270 538967 = (71782, 865907) := by decide +kernel
private theorem hPK_v188 : pluckerUGFast 49 14 14 5 63 0 = (71782, 865907) := by
  apply pluckerUGFast_of_chunk hMF_v188 hsB_v188 hML_v188 hRL_v188
  rw [show 14 + 63 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_v188_0]
  exact hPK_v188_1

theorem entry188_2341 : proved 2341 2600 sheet188 := by
  change skewCheck 2341 2600 229 0 ⟨36, 49, 14, 14, 5, 0, 130⟩ = true
  exact skewCheck_of_vals hTS_v188 hTR_v188 hPK_z188 hPK_v188 (by decide +kernel)

def sheet216 : Device := ⟨⟨32, 44, 13, 13, 5, 0, 87⟩, 89, 0⟩

private def cML_z216 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_z216 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem hMF_z216 : cFastB 13 13 5 57 13 13 = 54 := by decide +kernel
private theorem hsB_z216 : Nat.sqrt 54 = 7 := by decide +kernel
private theorem hML_z216 : buildCMid 13 13 5 57 (nmin (44 + 1) 13) 0 = cML_z216 := by decide +kernel
private theorem hRL_z216 : buildRInf 0 54 200 1 = rIL_z216 := by decide +kernel
private theorem hPK_z216_0 : pluckerChunk 44 13 13 5 57 0 7 cML_z216 rIL_z216 54 40 30 0 0 = (47437, 418556) := by decide +kernel
private theorem hPK_z216_1 : pluckerChunk 44 13 13 5 57 0 7 cML_z216 rIL_z216 54 30 0 47437 418556 = (52199, 563045) := by decide +kernel
private theorem hPK_z216 : pluckerUGFast 44 13 13 5 57 0 = (52199, 563045) := by
  apply pluckerUGFast_of_chunk hMF_z216 hsB_z216 hML_z216 hRL_z216
  rw [show 13 + 57 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_z216_0]
  exact hPK_z216_1
private def cML_v216 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_v216 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem hMF_v216 : cFastB 13 13 5 57 13 13 = 54 := by decide +kernel
private theorem hsB_v216 : Nat.sqrt 54 = 7 := by decide +kernel
private theorem hML_v216 : buildCMid 13 13 5 57 (nmin (44 + 1) 13) 0 = cML_v216 := by decide +kernel
private theorem hRL_v216 : buildRInf 0 54 200 1 = rIL_v216 := by decide +kernel
private theorem hTS_v216 : triStatsFast 44 13 13 5 = (2079, 52236, 16846) := by decide +kernel
private theorem hTR_v216_0 : triRankChunk 32 13 13 5 45 0 0 = 19749 := by decide +kernel
private theorem hTR_v216 : triRankFastB 32 44 13 13 5 = 19749 := by
  apply triRankFastB_of_chunk
  exact hTR_v216_0
private theorem hPK_v216_0 : pluckerChunk 44 13 13 5 57 0 7 cML_v216 rIL_v216 54 40 30 0 0 = (47437, 418556) := by decide +kernel
private theorem hPK_v216_1 : pluckerChunk 44 13 13 5 57 0 7 cML_v216 rIL_v216 54 30 0 47437 418556 = (52199, 563045) := by decide +kernel
private theorem hPK_v216 : pluckerUGFast 44 13 13 5 57 0 = (52199, 563045) := by
  apply pluckerUGFast_of_chunk hMF_v216 hsB_v216 hML_v216 hRL_v216
  rw [show 13 + 57 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_v216_0]
  exact hPK_v216_1

theorem entry216_2901 : proved 2901 3200 sheet216 := by
  change skewCheck 2901 3200 89 0 ⟨32, 44, 13, 13, 5, 0, 87⟩ = true
  exact skewCheck_of_vals hTS_v216 hTR_v216 hPK_z216 hPK_v216 (by decide +kernel)


end Koala7039.Projection.Cases
