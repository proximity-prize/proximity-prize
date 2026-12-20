import ProximityPrize.SubmissionLower.Device7039

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 24000
namespace Koala7039.Projection.Cases
open Koala7000.MiddleBanks
def sheet16 : Device := ⟨⟨140, 191, 59, 59, 26, 30, 154⟩, 25000, 19⟩

private def cML_z16 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 593, 618, 642, 665, 687, 708, 728, 747, 765, 782, 798, 813, 827, 840, 852, 863, 873, 882, 890, 897, 903, 908, 912, 915, 917]
private def rIL_z16 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655, 690, 726, 762, 799, 836, 874, 912]
private theorem hMF_z16 : cFastB 59 59 26 250 59 59 = 918 := by decide +kernel
private theorem hsB_z16 : Nat.sqrt 918 = 30 := by decide +kernel
private theorem hML_z16 : buildCMid 59 59 26 250 (nmin (191 + 1) 59) 0 = cML_z16 := by decide +kernel
private theorem hRL_z16 : buildRInf 19 918 200 1 = rIL_z16 := by decide +kernel
private theorem hPK_z16_0 : pluckerChunk 191 59 59 26 250 19 30 cML_z16 rIL_z16 918 40 269 0 0 = (919051, 21152661) := by decide +kernel
private theorem hPK_z16_1 : pluckerChunk 191 59 59 26 250 19 30 cML_z16 rIL_z16 918 40 229 919051 21152661 = (5124089, 154080748) := by decide +kernel
private theorem hPK_z16_2 : pluckerChunk 191 59 59 26 250 19 30 cML_z16 rIL_z16 918 40 189 5124089 154080748 = (8656489, 384743888) := by decide +kernel
private theorem hPK_z16_3 : pluckerChunk 191 59 59 26 250 19 30 cML_z16 rIL_z16 918 40 149 8656489 384743888 = (10720089, 600567028) := by decide +kernel
private theorem hPK_z16_4 : pluckerChunk 191 59 59 26 250 19 30 cML_z16 rIL_z16 918 40 109 10720089 600567028 = (11353095, 689987705) := by decide +kernel
private theorem hPK_z16_5 : pluckerChunk 191 59 59 26 250 19 30 cML_z16 rIL_z16 918 40 69 11353095 689987705 = (11359565, 691130235) := by decide +kernel
private theorem hPK_z16_6 : pluckerChunk 191 59 59 26 250 19 30 cML_z16 rIL_z16 918 40 29 11359565 691130235 = (11359565, 691130235) := by decide +kernel
private theorem hPK_z16_7 : pluckerChunk 191 59 59 26 250 19 30 cML_z16 rIL_z16 918 29 0 11359565 691130235 = (11359565, 691130235) := by decide +kernel
private theorem hPK_z16 : pluckerUGFast 191 59 59 26 250 19 = (11359565, 691130235) := by
  apply pluckerUGFast_of_chunk hMF_z16 hsB_z16 hML_z16 hRL_z16
  rw [show 59 + 250 = 40 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_z16_0]
  rw [show 269 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_z16_1]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_z16_2]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_z16_3]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_z16_4]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_z16_5]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_z16_6]
  exact hPK_z16_7
private def cML_v16 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 567, 593, 618, 642, 665, 687, 708, 728, 747, 765, 782, 798, 813, 827, 840, 852, 863, 873, 882, 890, 897, 903, 908, 912, 915, 917]
private def rIL_v16 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 767, 814, 861, 909]
private theorem hMF_v16 : cFastB 59 59 26 250 59 59 = 918 := by decide +kernel
private theorem hsB_v16 : Nat.sqrt 918 = 30 := by decide +kernel
private theorem hML_v16 : buildCMid 59 59 26 250 (nmin (191 + 1) 59) 0 = cML_v16 := by decide +kernel
private theorem hRL_v16 : buildRInf 30 918 200 1 = rIL_v16 := by decide +kernel
private theorem hTS_v16 : triStatsFast 191 59 59 26 = (149175, 16374519, 5663538) := by decide +kernel
private theorem hTR_v16_0 : triRankChunk 140 59 59 26 80 112 0 = 712468 := by decide +kernel
private theorem hTR_v16_1 : triRankChunk 140 59 59 26 80 32 712468 = 5387619 := by decide +kernel
private theorem hTR_v16_2 : triRankChunk 140 59 59 26 32 0 5387619 = 6082401 := by decide +kernel
private theorem hTR_v16 : triRankFastB 140 191 59 59 26 = 6082401 := by
  apply triRankFastB_of_chunk
  rw [show 191 + 1 = 80 + 112 by decide, triRankChunk_add, Nat.zero_add, hTR_v16_0]
  rw [show 112 = 80 + 32 by decide, triRankChunk_add, Nat.zero_add, hTR_v16_1]
  exact hTR_v16_2
private theorem hPK_v16_0 : pluckerChunk 191 59 59 26 250 30 30 cML_v16 rIL_v16 918 40 269 0 0 = (853601, 29038693) := by decide +kernel
private theorem hPK_v16_1 : pluckerChunk 191 59 59 26 250 30 30 cML_v16 rIL_v16 918 40 229 853601 29038693 = (4696767, 194180081) := by decide +kernel
private theorem hPK_v16_2 : pluckerChunk 191 59 59 26 250 30 30 cML_v16 rIL_v16 918 40 189 4696767 194180081 = (7793567, 432966341) := by decide +kernel
private theorem hPK_v16_3 : pluckerChunk 191 59 59 26 250 30 30 cML_v16 rIL_v16 918 40 149 7793567 432966341 = (9421567, 622064545) := by decide +kernel
private theorem hPK_v16_4 : pluckerChunk 191 59 59 26 250 30 30 cML_v16 rIL_v16 918 40 109 9421567 622064545 = (9724717, 667810441) := by decide +kernel
private theorem hPK_v16_5 : pluckerChunk 191 59 59 26 250 30 30 cML_v16 rIL_v16 918 40 69 9724717 667810441 = (9724717, 667810441) := by decide +kernel
private theorem hPK_v16_6 : pluckerChunk 191 59 59 26 250 30 30 cML_v16 rIL_v16 918 40 29 9724717 667810441 = (9724717, 667810441) := by decide +kernel
private theorem hPK_v16_7 : pluckerChunk 191 59 59 26 250 30 30 cML_v16 rIL_v16 918 29 0 9724717 667810441 = (9724717, 667810441) := by decide +kernel
private theorem hPK_v16 : pluckerUGFast 191 59 59 26 250 30 = (9724717, 667810441) := by
  apply pluckerUGFast_of_chunk hMF_v16 hsB_v16 hML_v16 hRL_v16
  rw [show 59 + 250 = 40 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_v16_0]
  rw [show 269 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_v16_1]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_v16_2]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_v16_3]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_v16_4]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_v16_5]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_v16_6]
  exact hPK_v16_7

theorem entry16_3001 : proved 3001 3349 sheet16 := by
  change skewCheck 3001 3349 25000 19 ⟨140, 191, 59, 59, 26, 30, 154⟩ = true
  exact skewCheck_of_vals hTS_v16 hTR_v16 hPK_z16 hPK_v16 (by decide +kernel)


theorem entry16_3201 : proved 3201 3349 sheet16 := by
  change skewCheck 3201 3349 25000 19 ⟨140, 191, 59, 59, 26, 30, 154⟩ = true
  exact skewCheck_of_vals hTS_v16 hTR_v16 hPK_z16 hPK_v16 (by decide +kernel)

def sheet32 : Device := ⟨⟨98, 134, 40, 40, 17, 40, 371⟩, 374, 2⟩

private def cML_z32 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 296, 312, 327, 341, 354, 366, 377, 387, 396, 404, 411, 417, 422, 426, 429, 431]
private def rIL_z32 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411]
private theorem hMF_z32 : cFastB 40 40 17 174 40 40 = 432 := by decide +kernel
private theorem hsB_z32 : Nat.sqrt 432 = 20 := by decide +kernel
private theorem hML_z32 : buildCMid 40 40 17 174 (nmin (134 + 1) 40) 0 = cML_z32 := by decide +kernel
private theorem hRL_z32 : buildRInf 2 432 200 1 = rIL_z32 := by decide +kernel
private theorem hPK_z32_0 : pluckerChunk 134 40 40 17 174 2 20 cML_z32 rIL_z32 432 40 174 0 0 = (679544, 4106910) := by decide +kernel
private theorem hPK_z32_1 : pluckerChunk 134 40 40 17 174 2 20 cML_z32 rIL_z32 432 40 134 679544 4106910 = (2298508, 37061963) := by decide +kernel
private theorem hPK_z32_2 : pluckerChunk 134 40 40 17 174 2 20 cML_z32 rIL_z32 432 40 94 2298508 37061963 = (3257628, 91711323) := by decide +kernel
private theorem hPK_z32_3 : pluckerChunk 134 40 40 17 174 2 20 cML_z32 rIL_z32 432 40 54 3257628 91711323 = (3546414, 118356733) := by decide +kernel
private theorem hPK_z32_4 : pluckerChunk 134 40 40 17 174 2 20 cML_z32 rIL_z32 432 40 14 3546414 118356733 = (3548804, 118651572) := by decide +kernel
private theorem hPK_z32_5 : pluckerChunk 134 40 40 17 174 2 20 cML_z32 rIL_z32 432 14 0 3548804 118651572 = (3548804, 118651572) := by decide +kernel
private theorem hPK_z32 : pluckerUGFast 134 40 40 17 174 2 = (3548804, 118651572) := by
  apply pluckerUGFast_of_chunk hMF_z32 hsB_z32 hML_z32 hRL_z32
  rw [show 40 + 174 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_z32_0]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_z32_1]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_z32_2]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_z32_3]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_z32_4]
  exact hPK_z32_5
private def cML_v32 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 296, 312, 327, 341, 354, 366, 377, 387, 396, 404, 411, 417, 422, 426, 429, 431]
private def rIL_v32 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397]
private theorem hMF_v32 : cFastB 40 40 17 174 40 40 = 432 := by decide +kernel
private theorem hsB_v32 : Nat.sqrt 432 = 20 := by decide +kernel
private theorem hML_v32 : buildCMid 40 40 17 174 (nmin (134 + 1) 40) 0 = cML_v32 := by decide +kernel
private theorem hRL_v32 : buildRInf 40 432 200 1 = rIL_v32 := by decide +kernel
private theorem hTS_v32 : triStatsFast 134 40 40 17 = (49680, 3809196, 1272117) := by decide +kernel
private theorem hTR_v32_0 : triRankChunk 98 40 40 17 80 55 0 = 487853 := by decide +kernel
private theorem hTR_v32_1 : triRankChunk 98 40 40 17 55 0 487853 = 1426337 := by decide +kernel
private theorem hTR_v32 : triRankFastB 98 134 40 40 17 = 1426337 := by
  apply triRankFastB_of_chunk
  rw [show 134 + 1 = 80 + 55 by decide, triRankChunk_add, Nat.zero_add, hTR_v32_0]
  exact hTR_v32_1
private theorem hPK_v32_0 : pluckerChunk 134 40 40 17 174 40 20 cML_v32 rIL_v32 432 40 174 0 0 = (453896, 20007509) := by decide +kernel
private theorem hPK_v32_1 : pluckerChunk 134 40 40 17 174 40 20 cML_v32 rIL_v32 432 40 134 453896 20007509 = (1317763, 74225821) := by decide +kernel
private theorem hPK_v32_2 : pluckerChunk 134 40 40 17 174 40 20 cML_v32 rIL_v32 432 40 94 1317763 74225821 = (1518847, 93729869) := by decide +kernel
private theorem hPK_v32_3 : pluckerChunk 134 40 40 17 174 40 20 cML_v32 rIL_v32 432 40 54 1518847 93729869 = (1518847, 93729869) := by decide +kernel
private theorem hPK_v32_4 : pluckerChunk 134 40 40 17 174 40 20 cML_v32 rIL_v32 432 40 14 1518847 93729869 = (1518847, 93729869) := by decide +kernel
private theorem hPK_v32_5 : pluckerChunk 134 40 40 17 174 40 20 cML_v32 rIL_v32 432 14 0 1518847 93729869 = (1518847, 93729869) := by decide +kernel
private theorem hPK_v32 : pluckerUGFast 134 40 40 17 174 40 = (1518847, 93729869) := by
  apply pluckerUGFast_of_chunk hMF_v32 hsB_v32 hML_v32 hRL_v32
  rw [show 40 + 174 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_v32_0]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_v32_1]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_v32_2]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_v32_3]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_v32_4]
  exact hPK_v32_5

theorem entry32_2031 : proved 2031 2600 sheet32 := by
  change skewCheck 2031 2600 374 2 ⟨98, 134, 40, 40, 17, 40, 371⟩ = true
  exact skewCheck_of_vals hTS_v32 hTR_v32 hPK_z32 hPK_v32 (by decide +kernel)

def sheet48 : Device := ⟨⟨82, 112, 35, 35, 16, 25, 129⟩, 151, 0⟩

private def cML_z48 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 220, 235, 249, 262, 274, 285, 295, 304, 312, 319, 325, 330, 334, 337, 339]
private def rIL_z48 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272, 289, 306, 324]
private theorem hMF_z48 : cFastB 35 35 16 147 35 35 = 340 := by decide +kernel
private theorem hsB_z48 : Nat.sqrt 340 = 18 := by decide +kernel
private theorem hML_z48 : buildCMid 35 35 16 147 (nmin (112 + 1) 35) 0 = cML_z48 := by decide +kernel
private theorem hRL_z48 : buildRInf 0 340 200 1 = rIL_z48 := by decide +kernel
private theorem hPK_z48_0 : pluckerChunk 112 35 35 16 147 0 18 cML_z48 rIL_z48 340 40 142 0 0 = (544569, 2269394) := by decide +kernel
private theorem hPK_z48_1 : pluckerChunk 112 35 35 16 147 0 18 cML_z48 rIL_z48 340 40 102 544569 2269394 = (1554351, 22334145) := by decide +kernel
private theorem hPK_z48_2 : pluckerChunk 112 35 35 16 147 0 18 cML_z48 rIL_z48 340 40 62 1554351 22334145 = (2038601, 49407344) := by decide +kernel
private theorem hPK_z48_3 : pluckerChunk 112 35 35 16 147 0 18 cML_z48 rIL_z48 340 40 22 2038601 49407344 = (2092606, 54087107) := by decide +kernel
private theorem hPK_z48_4 : pluckerChunk 112 35 35 16 147 0 18 cML_z48 rIL_z48 340 22 0 2092606 54087107 = (2092606, 54087107) := by decide +kernel
private theorem hPK_z48 : pluckerUGFast 112 35 35 16 147 0 = (2092606, 54087107) := by
  apply pluckerUGFast_of_chunk hMF_z48 hsB_z48 hML_z48 hRL_z48
  rw [show 35 + 147 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_z48_0]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_z48_1]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_z48_2]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_z48_3]
  exact hPK_z48_4
private def cML_v48 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 220, 235, 249, 262, 274, 285, 295, 304, 312, 319, 325, 330, 334, 337, 339]
private def rIL_v48 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331]
private theorem hMF_v48 : cFastB 35 35 16 147 35 35 = 340 := by decide +kernel
private theorem hsB_v48 : Nat.sqrt 340 = 18 := by decide +kernel
private theorem hML_v48 : buildCMid 35 35 16 147 (nmin (112 + 1) 35) 0 = cML_v48 := by decide +kernel
private theorem hRL_v48 : buildRInf 25 340 200 1 = rIL_v48 := by decide +kernel
private theorem hTS_v48 : triStatsFast 112 35 35 16 = (32470, 2092700, 730592) := by decide +kernel
private theorem hTR_v48_0 : triRankChunk 82 35 35 16 80 33 0 = 464598 := by decide +kernel
private theorem hTR_v48_1 : triRankChunk 82 35 35 16 33 0 464598 = 776233 := by decide +kernel
private theorem hTR_v48 : triRankFastB 82 112 35 35 16 = 776233 := by
  apply triRankFastB_of_chunk
  rw [show 112 + 1 = 80 + 33 by decide, triRankChunk_add, Nat.zero_add, hTR_v48_0]
  exact hTR_v48_1
private theorem hPK_v48_0 : pluckerChunk 112 35 35 16 147 25 18 cML_v48 rIL_v48 340 40 142 0 0 = (398649, 11776325) := by decide +kernel
private theorem hPK_v48_1 : pluckerChunk 112 35 35 16 147 25 18 cML_v48 rIL_v48 340 40 102 398649 11776325 = (958809, 40603285) := by decide +kernel
private theorem hPK_v48_2 : pluckerChunk 112 35 35 16 147 25 18 cML_v48 rIL_v48 340 40 62 958809 40603285 = (1039396, 47328703) := by decide +kernel
private theorem hPK_v48_3 : pluckerChunk 112 35 35 16 147 25 18 cML_v48 rIL_v48 340 40 22 1039396 47328703 = (1039396, 47328703) := by decide +kernel
private theorem hPK_v48_4 : pluckerChunk 112 35 35 16 147 25 18 cML_v48 rIL_v48 340 22 0 1039396 47328703 = (1039396, 47328703) := by decide +kernel
private theorem hPK_v48 : pluckerUGFast 112 35 35 16 147 25 = (1039396, 47328703) := by
  apply pluckerUGFast_of_chunk hMF_v48 hsB_v48 hML_v48 hRL_v48
  rw [show 35 + 147 = 40 + 142 by decide, pluckerChunk_add, Nat.zero_add, hPK_v48_0]
  rw [show 142 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_v48_1]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_v48_2]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_v48_3]
  exact hPK_v48_4

theorem entry48_3201 : proved 3201 3349 sheet48 := by
  change skewCheck 3201 3349 151 0 ⟨82, 112, 35, 35, 16, 25, 129⟩ = true
  exact skewCheck_of_vals hTS_v48 hTR_v48 hPK_z48 hPK_v48 (by decide +kernel)

def sheet64 : Device := ⟨⟨65, 89, 26, 26, 11, 4, 142⟩, 25000, 8⟩

private def cML_z64 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_z64 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181]
private theorem hMF_z64 : cFastB 26 26 11 115 26 26 = 192 := by decide +kernel
private theorem hsB_z64 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem hML_z64 : buildCMid 26 26 11 115 (nmin (89 + 1) 26) 0 = cML_z64 := by decide +kernel
private theorem hRL_z64 : buildRInf 8 192 200 1 = rIL_z64 := by decide +kernel
private theorem hPK_z64_0 : pluckerChunk 89 26 26 11 115 8 13 cML_z64 rIL_z64 192 40 101 0 0 = (279323, 4138365) := by decide +kernel
private theorem hPK_z64_1 : pluckerChunk 89 26 26 11 115 8 13 cML_z64 rIL_z64 192 40 61 279323 4138365 = (526163, 14245045) := by decide +kernel
private theorem hPK_z64_2 : pluckerChunk 89 26 26 11 115 8 13 cML_z64 rIL_z64 192 40 21 526163 14245045 = (542027, 15368357) := by decide +kernel
private theorem hPK_z64_3 : pluckerChunk 89 26 26 11 115 8 13 cML_z64 rIL_z64 192 21 0 542027 15368357 = (542027, 15368357) := by decide +kernel
private theorem hPK_z64 : pluckerUGFast 89 26 26 11 115 8 = (542027, 15368357) := by
  apply pluckerUGFast_of_chunk hMF_z64 hsB_z64 hML_z64 hRL_z64
  rw [show 26 + 115 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_z64_0]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_z64_1]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_z64_2]
  exact hPK_z64_3
private def cML_v64 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_v64 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180]
private theorem hMF_v64 : cFastB 26 26 11 115 26 26 = 192 := by decide +kernel
private theorem hsB_v64 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem hML_v64 : buildCMid 26 26 11 115 (nmin (89 + 1) 26) 0 = cML_v64 := by decide +kernel
private theorem hRL_v64 : buildRInf 4 192 200 1 = rIL_v64 := by decide +kernel
private theorem hTS_v64 : triStatsFast 89 26 26 11 = (14784, 750800, 245114) := by decide +kernel
private theorem hTR_v64_0 : triRankChunk 65 26 26 11 80 10 0 = 270540 := by decide +kernel
private theorem hTR_v64_1 : triRankChunk 65 26 26 11 10 0 270540 = 283355 := by decide +kernel
private theorem hTR_v64 : triRankFastB 65 89 26 26 11 = 283355 := by
  apply triRankFastB_of_chunk
  rw [show 89 + 1 = 80 + 10 by decide, triRankChunk_add, Nat.zero_add, hTR_v64_0]
  exact hTR_v64_1
private theorem hPK_v64_0 : pluckerChunk 89 26 26 11 115 4 13 cML_v64 rIL_v64 192 40 101 0 0 = (299752, 3082778) := by decide +kernel
private theorem hPK_v64_1 : pluckerChunk 89 26 26 11 115 4 13 cML_v64 rIL_v64 192 40 61 299752 3082778 = (590191, 13458423) := by decide +kernel
private theorem hPK_v64_2 : pluckerChunk 89 26 26 11 115 4 13 cML_v64 rIL_v64 192 40 21 590191 13458423 = (623336, 15656957) := by decide +kernel
private theorem hPK_v64_3 : pluckerChunk 89 26 26 11 115 4 13 cML_v64 rIL_v64 192 21 0 623336 15656957 = (623336, 15656957) := by decide +kernel
private theorem hPK_v64 : pluckerUGFast 89 26 26 11 115 4 = (623336, 15656957) := by
  apply pluckerUGFast_of_chunk hMF_v64 hsB_v64 hML_v64 hRL_v64
  rw [show 26 + 115 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_v64_0]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_v64_1]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_v64_2]
  exact hPK_v64_3

theorem entry64_2031 : proved 2031 2600 sheet64 := by
  change skewCheck 2031 2600 25000 8 ⟨65, 89, 26, 26, 11, 4, 142⟩ = true
  exact skewCheck_of_vals hTS_v64 hTR_v64 hPK_z64 hPK_v64 (by decide +kernel)

def sheet80 : Device := ⟨⟨52, 71, 21, 21, 8, 14, 170⟩, 189, 0⟩

private def cML_z80 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_z80 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121]
private theorem hMF_z80 : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem hsB_z80 : Nat.sqrt 126 = 11 := by decide +kernel
private theorem hML_z80 : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_z80 := by decide +kernel
private theorem hRL_z80 : buildRInf 0 126 200 1 = rIL_z80 := by decide +kernel
private theorem hPK_z80_0 : pluckerChunk 71 21 21 8 92 0 11 cML_z80 rIL_z80 126 40 73 0 0 = (184643, 1215240) := by decide +kernel
private theorem hPK_z80_1 : pluckerChunk 71 21 21 8 92 0 11 cML_z80 rIL_z80 126 40 33 184643 1215240 = (310802, 5140646) := by decide +kernel
private theorem hPK_z80_2 : pluckerChunk 71 21 21 8 92 0 11 cML_z80 rIL_z80 126 33 0 310802 5140646 = (313918, 5326452) := by decide +kernel
private theorem hPK_z80 : pluckerUGFast 71 21 21 8 92 0 = (313918, 5326452) := by
  apply pluckerUGFast_of_chunk hMF_z80 hsB_z80 hML_z80 hRL_z80
  rw [show 21 + 92 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_z80_0]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_z80_1]
  exact hPK_z80_2
private def cML_v80 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_v80 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108]
private theorem hMF_v80 : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem hsB_v80 : Nat.sqrt 126 = 11 := by decide +kernel
private theorem hML_v80 : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_v80 := by decide +kernel
private theorem hRL_v80 : buildRInf 14 126 200 1 = rIL_v80 := by decide +kernel
private theorem hTS_v80 : triStatsFast 71 21 21 8 = (7749, 314328, 102093) := by decide +kernel
private theorem hTR_v80_0 : triRankChunk 52 21 21 8 72 0 0 = 119474 := by decide +kernel
private theorem hTR_v80 : triRankFastB 52 71 21 21 8 = 119474 := by
  apply triRankFastB_of_chunk
  exact hTR_v80_0
private theorem hPK_v80_0 : pluckerChunk 71 21 21 8 92 14 11 cML_v80 rIL_v80 126 40 73 0 0 = (129286, 2906475) := by decide +kernel
private theorem hPK_v80_1 : pluckerChunk 71 21 21 8 92 14 11 cML_v80 rIL_v80 126 40 33 129286 2906475 = (171211, 4799608) := by decide +kernel
private theorem hPK_v80_2 : pluckerChunk 71 21 21 8 92 14 11 cML_v80 rIL_v80 126 33 0 171211 4799608 = (171211, 4799608) := by decide +kernel
private theorem hPK_v80 : pluckerUGFast 71 21 21 8 92 14 = (171211, 4799608) := by
  apply pluckerUGFast_of_chunk hMF_v80 hsB_v80 hML_v80 hRL_v80
  rw [show 21 + 92 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_v80_0]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_v80_1]
  exact hPK_v80_2

theorem entry80_3201 : proved 3201 3349 sheet80 := by
  change skewCheck 3201 3349 189 0 ⟨52, 71, 21, 21, 8, 14, 170⟩ = true
  exact skewCheck_of_vals hTS_v80 hTR_v80 hPK_z80 hPK_v80 (by decide +kernel)

def sheet96 : Device := ⟨⟨45, 62, 17, 17, 5, 1, 102⟩, 25000, 5⟩

private def cML_z96 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 57, 63, 68, 72, 75, 77]
private def rIL_z96 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76]
private theorem hMF_z96 : cFastB 17 17 5 79 17 17 = 78 := by decide +kernel
private theorem hsB_z96 : Nat.sqrt 78 = 8 := by decide +kernel
private theorem hML_z96 : buildCMid 17 17 5 79 (nmin (62 + 1) 17) 0 = cML_z96 := by decide +kernel
private theorem hRL_z96 : buildRInf 5 78 200 1 = rIL_z96 := by decide +kernel
private theorem hPK_z96_0 : pluckerChunk 62 17 17 5 79 5 8 cML_z96 rIL_z96 78 40 56 0 0 = (88861, 1321258) := by decide +kernel
private theorem hPK_z96_1 : pluckerChunk 62 17 17 5 79 5 8 cML_z96 rIL_z96 78 40 16 88861 1321258 = (111721, 2213637) := by decide +kernel
private theorem hPK_z96_2 : pluckerChunk 62 17 17 5 79 5 8 cML_z96 rIL_z96 78 16 0 111721 2213637 = (111721, 2213637) := by decide +kernel
private theorem hPK_z96 : pluckerUGFast 62 17 17 5 79 5 = (111721, 2213637) := by
  apply pluckerUGFast_of_chunk hMF_z96 hsB_z96 hML_z96 hRL_z96
  rw [show 17 + 79 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_z96_0]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_z96_1]
  exact hPK_z96_2
private def cML_v96 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 57, 63, 68, 72, 75, 77]
private def rIL_v96 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem hMF_v96 : cFastB 17 17 5 79 17 17 = 78 := by decide +kernel
private theorem hsB_v96 : Nat.sqrt 78 = 8 := by decide +kernel
private theorem hML_v96 : buildCMid 17 17 5 79 (nmin (62 + 1) 17) 0 = cML_v96 := by decide +kernel
private theorem hRL_v96 : buildRInf 1 78 200 1 = rIL_v96 := by decide +kernel
private theorem hTS_v96 : triStatsFast 62 17 17 5 = (4251, 149188, 43534) := by decide +kernel
private theorem hTR_v96_0 : triRankChunk 45 17 17 5 63 0 0 = 57030 := by decide +kernel
private theorem hTR_v96 : triRankFastB 45 62 17 17 5 = 57030 := by
  apply triRankFastB_of_chunk
  exact hTR_v96_0
private theorem hPK_v96_0 : pluckerChunk 62 17 17 5 79 1 8 cML_v96 rIL_v96 78 40 56 0 0 = (101414, 997987) := by decide +kernel
private theorem hPK_v96_1 : pluckerChunk 62 17 17 5 79 1 8 cML_v96 rIL_v96 78 40 16 101414 997987 = (137989, 2264310) := by decide +kernel
private theorem hPK_v96_2 : pluckerChunk 62 17 17 5 79 1 8 cML_v96 rIL_v96 78 16 0 137989 2264310 = (137989, 2264310) := by decide +kernel
private theorem hPK_v96 : pluckerUGFast 62 17 17 5 79 1 = (137989, 2264310) := by
  apply pluckerUGFast_of_chunk hMF_v96 hsB_v96 hML_v96 hRL_v96
  rw [show 17 + 79 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_v96_0]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_v96_1]
  exact hPK_v96_2

theorem entry96_3201 : proved 3201 3349 sheet96 := by
  change skewCheck 3201 3349 25000 5 ⟨45, 62, 17, 17, 5, 1, 102⟩ = true
  exact skewCheck_of_vals hTS_v96 hTR_v96 hPK_z96 hPK_v96 (by decide +kernel)

def sheet112 : Device := ⟨⟨36, 49, 15, 15, 6, 1, 82⟩, 83, 0⟩

private def cML_z112 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_z112 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem hMF_z112 : cFastB 15 15 6 64 15 15 = 70 := by decide +kernel
private theorem hsB_z112 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem hML_z112 : buildCMid 15 15 6 64 (nmin (49 + 1) 15) 0 = cML_z112 := by decide +kernel
private theorem hRL_z112 : buildRInf 0 70 200 1 = rIL_z112 := by decide +kernel
private theorem hPK_z112_0 : pluckerChunk 49 15 15 6 64 0 8 cML_z112 rIL_z112 70 40 39 0 0 = (70158, 583307) := by decide +kernel
private theorem hPK_z112_1 : pluckerChunk 49 15 15 6 64 0 8 cML_z112 rIL_z112 70 39 0 70158 583307 = (83574, 986505) := by decide +kernel
private theorem hPK_z112 : pluckerUGFast 49 15 15 6 64 0 = (83574, 986505) := by
  apply pluckerUGFast_of_chunk hMF_z112 hsB_z112 hML_z112 hRL_z112
  rw [show 15 + 64 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_z112_0]
  exact hPK_z112_1
private def cML_v112 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_v112 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem hMF_v112 : cFastB 15 15 6 64 15 15 = 70 := by decide +kernel
private theorem hsB_v112 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem hML_v112 : buildCMid 15 15 6 64 (nmin (49 + 1) 15) 0 = cML_v112 := by decide +kernel
private theorem hRL_v112 : buildRInf 1 70 200 1 = rIL_v112 := by decide +kernel
private theorem hTS_v112 : triStatsFast 49 15 15 6 = (2975, 83615, 28000) := by decide +kernel
private theorem hTR_v112_0 : triRankChunk 36 15 15 6 50 0 0 = 31933 := by decide +kernel
private theorem hTR_v112 : triRankFastB 36 49 15 15 6 = 31933 := by
  apply triRankFastB_of_chunk
  exact hTR_v112_0
private theorem hPK_v112_0 : pluckerChunk 49 15 15 6 64 1 8 cML_v112 rIL_v112 70 40 39 0 0 = (66178, 653694) := by decide +kernel
private theorem hPK_v112_1 : pluckerChunk 49 15 15 6 64 1 8 cML_v112 rIL_v112 70 39 0 66178 653694 = (76510, 981611) := by decide +kernel
private theorem hPK_v112 : pluckerUGFast 49 15 15 6 64 1 = (76510, 981611) := by
  apply pluckerUGFast_of_chunk hMF_v112 hsB_v112 hML_v112 hRL_v112
  rw [show 15 + 64 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_v112_0]
  exact hPK_v112_1

theorem entry112_2901 : proved 2901 3349 sheet112 := by
  change skewCheck 2901 3349 83 0 ⟨36, 49, 15, 15, 6, 1, 82⟩ = true
  exact skewCheck_of_vals hTS_v112 hTR_v112 hPK_z112 hPK_v112 (by decide +kernel)


end Koala7039.Projection.Cases
