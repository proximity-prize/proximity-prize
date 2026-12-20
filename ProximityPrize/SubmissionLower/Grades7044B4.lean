import ProximityPrize.SubmissionLower.MiddleBanks7000Core
import ProximityPrize.SubmissionLower.Grades7044B1

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 58000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks

private def cML_m330_449_146_146_68_10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2484, 2553, 2622, 2691, 2760, 2829, 2898, 2967, 3036, 3105, 3173, 3240, 3306, 3371, 3435, 3498, 3560, 3621, 3681, 3740, 3798, 3855, 3911, 3966, 4020, 4073, 4125, 4176, 4226, 4275, 4323, 4370, 4416, 4461, 4505, 4548, 4590, 4631, 4671, 4710, 4748, 4785, 4821, 4856, 4890, 4923, 4955, 4986, 5016, 5045, 5073, 5100, 5126, 5151, 5175, 5198, 5220, 5241, 5261, 5280, 5298, 5315, 5331, 5346, 5360, 5373, 5385, 5396, 5406, 5415, 5423, 5430, 5436, 5441, 5445, 5448, 5450]
private def rIL_m330_449_146_146_68_10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060, 1095, 1131, 1167, 1204, 1241, 1279, 1317, 1356, 1395, 1435, 1475, 1516, 1557, 1599, 1641, 1684, 1727, 1771, 1815, 1860, 1905, 1951, 1997, 2044, 2091, 2139, 2187, 2236, 2285, 2335, 2385, 2436, 2487, 2539, 2591, 2644, 2697, 2751, 2805, 2860, 2915, 2971, 3027, 3084, 3141, 3199, 3257, 3316, 3375, 3435, 3495, 3556, 3617, 3679, 3741, 3804, 3867, 3931, 3995, 4060, 4125, 4191, 4257, 4324, 4391, 4459, 4527, 4596, 4665, 4735, 4805, 4876, 4947, 5019, 5091, 5164, 5237, 5311, 5385]
private theorem hMF_m330_449_146_146_68_10 : cFastB 146 146 68 595 146 146 = 5451 := by decide +kernel
private theorem hsB_m330_449_146_146_68_10 : Nat.sqrt 5451 = 73 := by decide +kernel
private theorem hML_m330_449_146_146_68_10 : buildCMid 146 146 68 595 (nmin (449 + 1) 146) 0 = cML_m330_449_146_146_68_10 := by decide +kernel
private theorem hRL_m330_449_146_146_68_10 : buildRInf 10 5451 200 1 = rIL_m330_449_146_146_68_10 := by decide +kernel
theorem hTS_m330_449_146_146_68_10 : triStatsFast 449 146 146 68 = (2055027, 533863672, 194254159) := by decide +kernel
private theorem hTR_m330_449_146_146_68_10_0 : triRankChunk 330 146 146 68 50 400 0 = 517681 := by decide +kernel
private theorem hTR_m330_449_146_146_68_10_1 : triRankChunk 330 146 146 68 50 350 517681 = 3637531 := by decide +kernel
private theorem hTR_m330_449_146_146_68_10_2 : triRankChunk 330 146 146 68 50 300 3637531 = 12368670 := by decide +kernel
private theorem hTR_m330_449_146_146_68_10_3 : triRankChunk 330 146 146 68 50 250 12368670 = 29793666 := by decide +kernel
private theorem hTR_m330_449_146_146_68_10_4 : triRankChunk 330 146 146 68 50 200 29793666 = 58834330 := by decide +kernel
private theorem hTR_m330_449_146_146_68_10_5 : triRankChunk 330 146 146 68 50 150 58834330 = 101217130 := by decide +kernel
private theorem hTR_m330_449_146_146_68_10_6 : triRankChunk 330 146 146 68 50 100 101217130 = 153442655 := by decide +kernel
private theorem hTR_m330_449_146_146_68_10_7 : triRankChunk 330 146 146 68 50 50 153442655 = 189154893 := by decide +kernel
private theorem hTR_m330_449_146_146_68_10_8 : triRankChunk 330 146 146 68 50 0 189154893 = 195635718 := by decide +kernel
theorem hTR_m330_449_146_146_68_10 : triRankFastB 330 449 146 146 68 = 195635718 := by
  apply triRankFastB_of_chunk
  rw [show 449 + 1 = 50 + 400 by decide, triRankChunk_add, Nat.zero_add, hTR_m330_449_146_146_68_10_0]
  rw [show 400 = 50 + 350 by decide, triRankChunk_add, Nat.zero_add, hTR_m330_449_146_146_68_10_1]
  rw [show 350 = 50 + 300 by decide, triRankChunk_add, Nat.zero_add, hTR_m330_449_146_146_68_10_2]
  rw [show 300 = 50 + 250 by decide, triRankChunk_add, Nat.zero_add, hTR_m330_449_146_146_68_10_3]
  rw [show 250 = 50 + 200 by decide, triRankChunk_add, Nat.zero_add, hTR_m330_449_146_146_68_10_4]
  rw [show 200 = 50 + 150 by decide, triRankChunk_add, Nat.zero_add, hTR_m330_449_146_146_68_10_5]
  rw [show 150 = 50 + 100 by decide, triRankChunk_add, Nat.zero_add, hTR_m330_449_146_146_68_10_6]
  rw [show 100 = 50 + 50 by decide, triRankChunk_add, Nat.zero_add, hTR_m330_449_146_146_68_10_7]
  exact hTR_m330_449_146_146_68_10_8
private theorem hPK_m330_449_146_146_68_10_0 : pluckerChunk 449 146 146 68 595 10 73 cML_m330_449_146_146_68_10 rIL_m330_449_146_146_68_10 5451 28 713 0 0 = (911550, 11837876) := by decide +kernel
private theorem hPK_m330_449_146_146_68_10_1 : pluckerChunk 449 146 146 68 595 10 73 cML_m330_449_146_146_68_10 rIL_m330_449_146_146_68_10 5451 28 685 911550 11837876 = (6557393, 100545841) := by decide +kernel
private theorem hPK_m330_449_146_146_68_10_2 : pluckerChunk 449 146 146 68 595 10 73 cML_m330_449_146_146_68_10 rIL_m330_449_146_146_68_10 5451 28 657 6557393 100545841 = (20897121, 369948868) := by decide +kernel
private theorem hPK_m330_449_146_146_68_10_3 : pluckerChunk 449 146 146 68 595 10 73 cML_m330_449_146_146_68_10 rIL_m330_449_146_146_68_10 5451 28 629 20897121 369948868 = (47326891, 950973785) := by decide +kernel
private theorem hPK_m330_449_146_146_68_10_4 : pluckerChunk 449 146 146 68 595 10 73 cML_m330_449_146_146_68_10 rIL_m330_449_146_146_68_10 5451 28 601 47326891 950973785 = (88678284, 1995751551) := by decide +kernel
private theorem hPK_m330_449_146_146_68_10_5 : pluckerChunk 449 146 146 68 595 10 73 cML_m330_449_146_146_68_10 rIL_m330_449_146_146_68_10 5451 28 573 88678284 1995751551 = (140996351, 3662584540) := by decide +kernel
private theorem hPK_m330_449_146_146_68_10_6 : pluckerChunk 449 146 146 68 595 10 73 cML_m330_449_146_146_68_10 rIL_m330_449_146_146_68_10 5451 28 545 140996351 3662584540 = (191224591, 6081925921) := by decide +kernel
private theorem hPK_m330_449_146_146_68_10_7 : pluckerChunk 449 146 146 68 595 10 73 cML_m330_449_146_146_68_10 rIL_m330_449_146_146_68_10 5451 28 517 191224591 6081925921 = (238138267, 9342414596) := by decide +kernel
private theorem hPK_m330_449_146_146_68_10_8 : pluckerChunk 449 146 146 68 595 10 73 cML_m330_449_146_146_68_10 rIL_m330_449_146_146_68_10 5451 28 489 238138267 9342414596 = (281164660, 13415974326) := by decide +kernel
private theorem hPK_m330_449_146_146_68_10_9 : pluckerChunk 449 146 146 68 595 10 73 cML_m330_449_146_146_68_10 rIL_m330_449_146_146_68_10 5451 28 461 281164660 13415974326 = (319994945, 18154339595) := by decide +kernel
private theorem hPK_m330_449_146_146_68_10_10 : pluckerChunk 449 146 146 68 595 10 73 cML_m330_449_146_146_68_10 rIL_m330_449_146_146_68_10 5451 28 433 319994945 18154339595 = (354552643, 23336256755) := by decide +kernel
private theorem hPK_m330_449_146_146_68_10_11 : pluckerChunk 449 146 146 68 595 10 73 cML_m330_449_146_146_68_10 rIL_m330_449_146_146_68_10 5451 28 405 354552643 23336256755 = (384836757, 28722603483) := by decide +kernel
private theorem hPK_m330_449_146_146_68_10_12 : pluckerChunk 449 146 146 68 595 10 73 cML_m330_449_146_146_68_10 rIL_m330_449_146_146_68_10 5451 28 377 384836757 28722603483 = (410847287, 34074059075) := by decide +kernel
private theorem hPK_m330_449_146_146_68_10_13 : pluckerChunk 449 146 146 68 595 10 73 cML_m330_449_146_146_68_10 rIL_m330_449_146_146_68_10 5451 28 349 410847287 34074059075 = (432584233, 39151302827) := by decide +kernel
private theorem hPK_m330_449_146_146_68_10_14 : pluckerChunk 449 146 146 68 595 10 73 cML_m330_449_146_146_68_10 rIL_m330_449_146_146_68_10 5451 28 321 432584233 39151302827 = (450047595, 43715014035) := by decide +kernel
private theorem hPK_m330_449_146_146_68_10_15 : pluckerChunk 449 146 146 68 595 10 73 cML_m330_449_146_146_68_10 rIL_m330_449_146_146_68_10 5451 28 293 450047595 43715014035 = (463237783, 47525997045) := by decide +kernel
private theorem hPK_m330_449_146_146_68_10_16 : pluckerChunk 449 146 146 68 595 10 73 cML_m330_449_146_146_68_10 rIL_m330_449_146_146_68_10 5451 28 265 463237783 47525997045 = (472250227, 50376489693) := by decide +kernel
private theorem hPK_m330_449_146_146_68_10_17 : pluckerChunk 449 146 146 68 595 10 73 cML_m330_449_146_146_68_10 rIL_m330_449_146_146_68_10 5451 28 237 472250227 50376489693 = (477544551, 52196079405) := by decide +kernel
private theorem hPK_m330_449_146_146_68_10_18 : pluckerChunk 449 146 146 68 595 10 73 cML_m330_449_146_146_68_10 rIL_m330_449_146_146_68_10 5451 28 209 477544551 52196079405 = (479911027, 53076308867) := by decide +kernel
private theorem hPK_m330_449_146_146_68_10_19 : pluckerChunk 449 146 146 68 595 10 73 cML_m330_449_146_146_68_10 rIL_m330_449_146_146_68_10 5451 28 181 479911027 53076308867 = (480447255, 53291842620) := by decide +kernel
private theorem hPK_m330_449_146_146_68_10_20 : pluckerChunk 449 146 146 68 595 10 73 cML_m330_449_146_146_68_10 rIL_m330_449_146_146_68_10 5451 28 153 480447255 53291842620 = (480453223, 53294434646) := by decide +kernel
private theorem hPK_m330_449_146_146_68_10_21 : pluckerChunk 449 146 146 68 595 10 73 cML_m330_449_146_146_68_10 rIL_m330_449_146_146_68_10 5451 28 125 480453223 53294434646 = (480453223, 53294434646) := by decide +kernel
private theorem hPK_m330_449_146_146_68_10_22 : pluckerChunk 449 146 146 68 595 10 73 cML_m330_449_146_146_68_10 rIL_m330_449_146_146_68_10 5451 28 97 480453223 53294434646 = (480453223, 53294434646) := by decide +kernel
private theorem hPK_m330_449_146_146_68_10_23 : pluckerChunk 449 146 146 68 595 10 73 cML_m330_449_146_146_68_10 rIL_m330_449_146_146_68_10 5451 28 69 480453223 53294434646 = (480453223, 53294434646) := by decide +kernel
private theorem hPK_m330_449_146_146_68_10_24 : pluckerChunk 449 146 146 68 595 10 73 cML_m330_449_146_146_68_10 rIL_m330_449_146_146_68_10 5451 28 41 480453223 53294434646 = (480453223, 53294434646) := by decide +kernel
private theorem hPK_m330_449_146_146_68_10_25 : pluckerChunk 449 146 146 68 595 10 73 cML_m330_449_146_146_68_10 rIL_m330_449_146_146_68_10 5451 28 13 480453223 53294434646 = (480453223, 53294434646) := by decide +kernel
private theorem hPK_m330_449_146_146_68_10_26 : pluckerChunk 449 146 146 68 595 10 73 cML_m330_449_146_146_68_10 rIL_m330_449_146_146_68_10 5451 13 0 480453223 53294434646 = (480453223, 53294434646) := by decide +kernel
theorem hPK_m330_449_146_146_68_10 : pluckerUGFast 449 146 146 68 595 10 = (480453223, 53294434646) := by
  apply pluckerUGFast_of_chunk hMF_m330_449_146_146_68_10 hsB_m330_449_146_146_68_10 hML_m330_449_146_146_68_10 hRL_m330_449_146_146_68_10
  rw [show 146 + 595 = 28 + 713 by decide, pluckerChunk_add, Nat.zero_add, hPK_m330_449_146_146_68_10_0]
  rw [show 713 = 28 + 685 by decide, pluckerChunk_add, Nat.zero_add, hPK_m330_449_146_146_68_10_1]
  rw [show 685 = 28 + 657 by decide, pluckerChunk_add, Nat.zero_add, hPK_m330_449_146_146_68_10_2]
  rw [show 657 = 28 + 629 by decide, pluckerChunk_add, Nat.zero_add, hPK_m330_449_146_146_68_10_3]
  rw [show 629 = 28 + 601 by decide, pluckerChunk_add, Nat.zero_add, hPK_m330_449_146_146_68_10_4]
  rw [show 601 = 28 + 573 by decide, pluckerChunk_add, Nat.zero_add, hPK_m330_449_146_146_68_10_5]
  rw [show 573 = 28 + 545 by decide, pluckerChunk_add, Nat.zero_add, hPK_m330_449_146_146_68_10_6]
  rw [show 545 = 28 + 517 by decide, pluckerChunk_add, Nat.zero_add, hPK_m330_449_146_146_68_10_7]
  rw [show 517 = 28 + 489 by decide, pluckerChunk_add, Nat.zero_add, hPK_m330_449_146_146_68_10_8]
  rw [show 489 = 28 + 461 by decide, pluckerChunk_add, Nat.zero_add, hPK_m330_449_146_146_68_10_9]
  rw [show 461 = 28 + 433 by decide, pluckerChunk_add, Nat.zero_add, hPK_m330_449_146_146_68_10_10]
  rw [show 433 = 28 + 405 by decide, pluckerChunk_add, Nat.zero_add, hPK_m330_449_146_146_68_10_11]
  rw [show 405 = 28 + 377 by decide, pluckerChunk_add, Nat.zero_add, hPK_m330_449_146_146_68_10_12]
  rw [show 377 = 28 + 349 by decide, pluckerChunk_add, Nat.zero_add, hPK_m330_449_146_146_68_10_13]
  rw [show 349 = 28 + 321 by decide, pluckerChunk_add, Nat.zero_add, hPK_m330_449_146_146_68_10_14]
  rw [show 321 = 28 + 293 by decide, pluckerChunk_add, Nat.zero_add, hPK_m330_449_146_146_68_10_15]
  rw [show 293 = 28 + 265 by decide, pluckerChunk_add, Nat.zero_add, hPK_m330_449_146_146_68_10_16]
  rw [show 265 = 28 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_m330_449_146_146_68_10_17]
  rw [show 237 = 28 + 209 by decide, pluckerChunk_add, Nat.zero_add, hPK_m330_449_146_146_68_10_18]
  rw [show 209 = 28 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_m330_449_146_146_68_10_19]
  rw [show 181 = 28 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_m330_449_146_146_68_10_20]
  rw [show 153 = 28 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_m330_449_146_146_68_10_21]
  rw [show 125 = 28 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_m330_449_146_146_68_10_22]
  rw [show 97 = 28 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_m330_449_146_146_68_10_23]
  rw [show 69 = 28 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_m330_449_146_146_68_10_24]
  rw [show 41 = 28 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_m330_449_146_146_68_10_25]
  exact hPK_m330_449_146_146_68_10_26

private def cML_m168_229_73_73_34_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 839, 872, 904, 935, 965, 994, 1022, 1049, 1075, 1100, 1124, 1147, 1169, 1190, 1210, 1229, 1247, 1264, 1280, 1295, 1309, 1322, 1334, 1345, 1355, 1364, 1372, 1379, 1385, 1390, 1394, 1397, 1399]
private def rIL_m168_229_73_73_34_5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399]
private theorem hMF_m168_229_73_73_34_5 : cFastB 73 73 34 302 73 73 = 1400 := by decide +kernel
private theorem hsB_m168_229_73_73_34_5 : Nat.sqrt 1400 = 37 := by decide +kernel
private theorem hML_m168_229_73_73_34_5 : buildCMid 73 73 34 302 (nmin (229 + 1) 73) 0 = cML_m168_229_73_73_34_5 := by decide +kernel
private theorem hRL_m168_229_73_73_34_5 : buildRInf 5 1400 200 1 = rIL_m168_229_73_73_34_5 := by decide +kernel
theorem hTS_m168_229_73_73_34_5 : triStatsFast 229 73 73 34 = (270900, 35797300, 12782210) := by decide +kernel
private theorem hTR_m168_229_73_73_34_5_0 : triRankChunk 168 73 73 34 80 150 0 = 919315 := by decide +kernel
private theorem hTR_m168_229_73_73_34_5_1 : triRankChunk 168 73 73 34 80 70 919315 = 7609330 := by decide +kernel
private theorem hTR_m168_229_73_73_34_5_2 : triRankChunk 168 73 73 34 70 0 7609330 = 13180205 := by decide +kernel
theorem hTR_m168_229_73_73_34_5 : triRankFastB 168 229 73 73 34 = 13180205 := by
  apply triRankFastB_of_chunk
  rw [show 229 + 1 = 80 + 150 by decide, triRankChunk_add, Nat.zero_add, hTR_m168_229_73_73_34_5_0]
  rw [show 150 = 80 + 70 by decide, triRankChunk_add, Nat.zero_add, hTR_m168_229_73_73_34_5_1]
  exact hTR_m168_229_73_73_34_5_2
private theorem hPK_m168_229_73_73_34_5_0 : pluckerChunk 229 73 73 34 302 5 37 cML_m168_229_73_73_34_5 rIL_m168_229_73_73_34_5 1400 40 335 0 0 = (1228451, 11062175) := by decide +kernel
private theorem hPK_m168_229_73_73_34_5_1 : pluckerChunk 229 73 73 34 302 5 37 cML_m168_229_73_73_34_5 rIL_m168_229_73_73_34_5 1400 40 295 1228451 11062175 = (8335101, 105430209) := by decide +kernel
private theorem hPK_m168_229_73_73_34_5_2 : pluckerChunk 229 73 73 34 302 5 37 cML_m168_229_73_73_34_5 rIL_m168_229_73_73_34_5 1400 40 255 8335101 105430209 = (17403674, 387750812) := by decide +kernel
private theorem hPK_m168_229_73_73_34_5_3 : pluckerChunk 229 73 73 34 302 5 37 cML_m168_229_73_73_34_5 rIL_m168_229_73_73_34_5 1400 40 215 17403674 387750812 = (24404077, 858740110) := by decide +kernel
private theorem hPK_m168_229_73_73_34_5_4 : pluckerChunk 229 73 73 34 302 5 37 cML_m168_229_73_73_34_5 rIL_m168_229_73_73_34_5 1400 40 175 24404077 858740110 = (29165397, 1366692430) := by decide +kernel
private theorem hPK_m168_229_73_73_34_5_5 : pluckerChunk 229 73 73 34 302 5 37 cML_m168_229_73_73_34_5 rIL_m168_229_73_73_34_5 1400 40 135 29165397 1366692430 = (31690318, 1733113316) := by decide +kernel
private theorem hPK_m168_229_73_73_34_5_6 : pluckerChunk 229 73 73 34 302 5 37 cML_m168_229_73_73_34_5 rIL_m168_229_73_73_34_5 1400 40 95 31690318 1733113316 = (32311968, 1845376638) := by decide +kernel
private theorem hPK_m168_229_73_73_34_5_7 : pluckerChunk 229 73 73 34 302 5 37 cML_m168_229_73_73_34_5 rIL_m168_229_73_73_34_5 1400 40 55 32311968 1845376638 = (32316443, 1846343112) := by decide +kernel
private theorem hPK_m168_229_73_73_34_5_8 : pluckerChunk 229 73 73 34 302 5 37 cML_m168_229_73_73_34_5 rIL_m168_229_73_73_34_5 1400 40 15 32316443 1846343112 = (32316443, 1846343112) := by decide +kernel
private theorem hPK_m168_229_73_73_34_5_9 : pluckerChunk 229 73 73 34 302 5 37 cML_m168_229_73_73_34_5 rIL_m168_229_73_73_34_5 1400 15 0 32316443 1846343112 = (32316443, 1846343112) := by decide +kernel
theorem hPK_m168_229_73_73_34_5 : pluckerUGFast 229 73 73 34 302 5 = (32316443, 1846343112) := by
  apply pluckerUGFast_of_chunk hMF_m168_229_73_73_34_5 hsB_m168_229_73_73_34_5 hML_m168_229_73_73_34_5 hRL_m168_229_73_73_34_5
  rw [show 73 + 302 = 40 + 335 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_229_73_73_34_5_0]
  rw [show 335 = 40 + 295 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_229_73_73_34_5_1]
  rw [show 295 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_229_73_73_34_5_2]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_229_73_73_34_5_3]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_229_73_73_34_5_4]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_229_73_73_34_5_5]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_229_73_73_34_5_6]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_229_73_73_34_5_7]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_229_73_73_34_5_8]
  exact hPK_m168_229_73_73_34_5_9

private def cML_m161_219_71_71_33_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 629, 663, 697, 731, 765, 798, 830, 861, 891, 920, 948, 975, 1001, 1026, 1050, 1073, 1095, 1116, 1136, 1155, 1173, 1190, 1206, 1221, 1235, 1248, 1260, 1271, 1281, 1290, 1298, 1305, 1311, 1316, 1320, 1323, 1325]
private def rIL_m161_219_71_71_33_5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324]
private theorem hMF_m161_219_71_71_33_5 : cFastB 71 71 33 290 71 71 = 1326 := by decide +kernel
private theorem hsB_m161_219_71_71_33_5 : Nat.sqrt 1326 = 36 := by decide +kernel
private theorem hML_m161_219_71_71_33_5 : buildCMid 71 71 33 290 (nmin (219 + 1) 71) 0 = cML_m161_219_71_71_33_5 := by decide +kernel
private theorem hRL_m161_219_71_71_33_5 : buildRInf 5 1326 200 1 = rIL_m161_219_71_71_33_5 := by decide +kernel
theorem hTS_m161_219_71_71_33_5 : triStatsFast 219 71 71 33 = (244647, 30983537, 11218504) := by decide +kernel
private theorem hTR_m161_219_71_71_33_5_0 : triRankChunk 161 71 71 33 80 140 0 = 944384 := by decide +kernel
private theorem hTR_m161_219_71_71_33_5_1 : triRankChunk 161 71 71 33 80 60 944384 = 7536625 := by decide +kernel
private theorem hTR_m161_219_71_71_33_5_2 : triRankChunk 161 71 71 33 60 0 7536625 = 11407986 := by decide +kernel
theorem hTR_m161_219_71_71_33_5 : triRankFastB 161 219 71 71 33 = 11407986 := by
  apply triRankFastB_of_chunk
  rw [show 219 + 1 = 80 + 140 by decide, triRankChunk_add, Nat.zero_add, hTR_m161_219_71_71_33_5_0]
  rw [show 140 = 80 + 60 by decide, triRankChunk_add, Nat.zero_add, hTR_m161_219_71_71_33_5_1]
  exact hTR_m161_219_71_71_33_5_2
private theorem hPK_m161_219_71_71_33_5_0 : pluckerChunk 219 71 71 33 290 5 36 cML_m161_219_71_71_33_5 rIL_m161_219_71_71_33_5 1326 40 321 0 0 = (1168951, 10528285) := by decide +kernel
private theorem hPK_m161_219_71_71_33_5_1 : pluckerChunk 219 71 71 33 290 5 36 cML_m161_219_71_71_33_5 rIL_m161_219_71_71_33_5 1326 40 281 1168951 10528285 = (7798567, 99813237) := by decide +kernel
private theorem hPK_m161_219_71_71_33_5_2 : pluckerChunk 219 71 71 33 290 5 36 cML_m161_219_71_71_33_5 rIL_m161_219_71_71_33_5 1326 40 241 7798567 99813237 = (15824041, 361882106) := by decide +kernel
private theorem hPK_m161_219_71_71_33_5_3 : pluckerChunk 219 71 71 33 290 5 36 cML_m161_219_71_71_33_5 rIL_m161_219_71_71_33_5 1326 40 201 15824041 361882106 = (21856540, 780789433) := by decide +kernel
private theorem hPK_m161_219_71_71_33_5_4 : pluckerChunk 219 71 71 33 290 5 36 cML_m161_219_71_71_33_5 rIL_m161_219_71_71_33_5 1326 40 161 21856540 780789433 = (25767660, 1205993013) := by decide +kernel
private theorem hPK_m161_219_71_71_33_5_5 : pluckerChunk 219 71 71 33 290 5 36 cML_m161_219_71_71_33_5 rIL_m161_219_71_71_33_5 1326 40 121 25767660 1205993013 = (27578426, 1471362136) := by decide +kernel
private theorem hPK_m161_219_71_71_33_5_6 : pluckerChunk 219 71 71 33 290 5 36 cML_m161_219_71_71_33_5 rIL_m161_219_71_71_33_5 1326 40 81 27578426 1471362136 = (27853033, 1520881777) := by decide +kernel
private theorem hPK_m161_219_71_71_33_5_7 : pluckerChunk 219 71 71 33 290 5 36 cML_m161_219_71_71_33_5 rIL_m161_219_71_71_33_5 1326 40 41 27853033 1520881777 = (27853033, 1520881777) := by decide +kernel
private theorem hPK_m161_219_71_71_33_5_8 : pluckerChunk 219 71 71 33 290 5 36 cML_m161_219_71_71_33_5 rIL_m161_219_71_71_33_5 1326 40 1 27853033 1520881777 = (27853033, 1520881777) := by decide +kernel
private theorem hPK_m161_219_71_71_33_5_9 : pluckerChunk 219 71 71 33 290 5 36 cML_m161_219_71_71_33_5 rIL_m161_219_71_71_33_5 1326 1 0 27853033 1520881777 = (27853033, 1520881777) := by decide +kernel
theorem hPK_m161_219_71_71_33_5 : pluckerUGFast 219 71 71 33 290 5 = (27853033, 1520881777) := by
  apply pluckerUGFast_of_chunk hMF_m161_219_71_71_33_5 hsB_m161_219_71_71_33_5 hML_m161_219_71_71_33_5 hRL_m161_219_71_71_33_5
  rw [show 71 + 290 = 40 + 321 by decide, pluckerChunk_add, Nat.zero_add, hPK_m161_219_71_71_33_5_0]
  rw [show 321 = 40 + 281 by decide, pluckerChunk_add, Nat.zero_add, hPK_m161_219_71_71_33_5_1]
  rw [show 281 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_m161_219_71_71_33_5_2]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_m161_219_71_71_33_5_3]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_m161_219_71_71_33_5_4]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_m161_219_71_71_33_5_5]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_m161_219_71_71_33_5_6]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_m161_219_71_71_33_5_7]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_m161_219_71_71_33_5_8]
  exact hPK_m161_219_71_71_33_5_9

private def cML_m154_209_67_67_30_50 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 743, 772, 800, 827, 853, 878, 902, 925, 947, 968, 988, 1007, 1025, 1042, 1058, 1073, 1087, 1100, 1112, 1123, 1133, 1142, 1150, 1157, 1163, 1168, 1172, 1175, 1177]
private def rIL_m154_209_67_67_30_50 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1141]
private theorem hMF_m154_209_67_67_30_50 : cFastB 67 67 30 276 67 67 = 1178 := by decide +kernel
private theorem hsB_m154_209_67_67_30_50 : Nat.sqrt 1178 = 34 := by decide +kernel
private theorem hML_m154_209_67_67_30_50 : buildCMid 67 67 30 276 (nmin (209 + 1) 67) 0 = cML_m154_209_67_67_30_50 := by decide +kernel
private theorem hRL_m154_209_67_67_30_50 : buildRInf 50 1178 200 1 = rIL_m154_209_67_67_30_50 := by decide +kernel
theorem hTS_m154_209_67_67_30_50 : triStatsFast 209 67 67 30 = (207917, 25091989, 8972640) := by decide +kernel
private theorem hTR_m154_209_67_67_30_50_0 : triRankChunk 154 67 67 30 80 130 0 = 882395 := by decide +kernel
private theorem hTR_m154_209_67_67_30_50_1 : triRankChunk 154 67 67 30 80 50 882395 = 6917924 := by decide +kernel
private theorem hTR_m154_209_67_67_30_50_2 : triRankChunk 154 67 67 30 50 0 6917924 = 9324293 := by decide +kernel
theorem hTR_m154_209_67_67_30_50 : triRankFastB 154 209 67 67 30 = 9324293 := by
  apply triRankFastB_of_chunk
  rw [show 209 + 1 = 80 + 130 by decide, triRankChunk_add, Nat.zero_add, hTR_m154_209_67_67_30_50_0]
  rw [show 130 = 80 + 50 by decide, triRankChunk_add, Nat.zero_add, hTR_m154_209_67_67_30_50_1]
  exact hTR_m154_209_67_67_30_50_2
private theorem hPK_m154_209_67_67_30_50_0 : pluckerChunk 209 67 67 30 276 50 34 cML_m154_209_67_67_30_50 rIL_m154_209_67_67_30_50 1178 40 303 0 0 = (841701, 45468435) := by decide +kernel
private theorem hPK_m154_209_67_67_30_50_1 : pluckerChunk 209 67 67 30 276 50 34 cML_m154_209_67_67_30_50 rIL_m154_209_67_67_30_50 1178 40 263 841701 45468435 = (5168088, 305965401) := by decide +kernel
private theorem hPK_m154_209_67_67_30_50_2 : pluckerChunk 209 67 67 30 276 50 34 cML_m154_209_67_67_30_50 rIL_m154_209_67_67_30_50 1178 40 223 5168088 305965401 = (9193008, 668934461) := by decide +kernel
private theorem hPK_m154_209_67_67_30_50_3 : pluckerChunk 209 67 67 30 276 50 34 cML_m154_209_67_67_30_50 rIL_m154_209_67_67_30_50 1178 40 183 9193008 668934461 = (11333128, 945837459) := by decide +kernel
private theorem hPK_m154_209_67_67_30_50_4 : pluckerChunk 209 67 67 30 276 50 34 cML_m154_209_67_67_30_50 rIL_m154_209_67_67_30_50 1178 40 143 11333128 945837459 = (11765036, 1017135812) := by decide +kernel
private theorem hPK_m154_209_67_67_30_50_5 : pluckerChunk 209 67 67 30 276 50 34 cML_m154_209_67_67_30_50 rIL_m154_209_67_67_30_50 1178 40 103 11765036 1017135812 = (11765036, 1017135812) := by decide +kernel
private theorem hPK_m154_209_67_67_30_50_6 : pluckerChunk 209 67 67 30 276 50 34 cML_m154_209_67_67_30_50 rIL_m154_209_67_67_30_50 1178 40 63 11765036 1017135812 = (11765036, 1017135812) := by decide +kernel
private theorem hPK_m154_209_67_67_30_50_7 : pluckerChunk 209 67 67 30 276 50 34 cML_m154_209_67_67_30_50 rIL_m154_209_67_67_30_50 1178 40 23 11765036 1017135812 = (11765036, 1017135812) := by decide +kernel
private theorem hPK_m154_209_67_67_30_50_8 : pluckerChunk 209 67 67 30 276 50 34 cML_m154_209_67_67_30_50 rIL_m154_209_67_67_30_50 1178 23 0 11765036 1017135812 = (11765036, 1017135812) := by decide +kernel
theorem hPK_m154_209_67_67_30_50 : pluckerUGFast 209 67 67 30 276 50 = (11765036, 1017135812) := by
  apply pluckerUGFast_of_chunk hMF_m154_209_67_67_30_50 hsB_m154_209_67_67_30_50 hML_m154_209_67_67_30_50 hRL_m154_209_67_67_30_50
  rw [show 67 + 276 = 40 + 303 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_209_67_67_30_50_0]
  rw [show 303 = 40 + 263 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_209_67_67_30_50_1]
  rw [show 263 = 40 + 223 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_209_67_67_30_50_2]
  rw [show 223 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_209_67_67_30_50_3]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_209_67_67_30_50_4]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_209_67_67_30_50_5]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_209_67_67_30_50_6]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_209_67_67_30_50_7]
  exact hPK_m154_209_67_67_30_50_8

private def cML_m146_199_63_63_30_14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 619, 648, 676, 703, 729, 754, 778, 801, 823, 844, 864, 883, 901, 918, 934, 949, 963, 976, 988, 999, 1009, 1018, 1026, 1033, 1039, 1044, 1048, 1051, 1053]
private def rIL_m146_199_63_63_30_14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741, 774, 807, 841, 875, 910, 945, 981, 1017]
private theorem hMF_m146_199_63_63_30_14 : cFastB 63 63 30 262 63 63 = 1054 := by decide +kernel
private theorem hsB_m146_199_63_63_30_14 : Nat.sqrt 1054 = 32 := by decide +kernel
private theorem hML_m146_199_63_63_30_14 : buildCMid 63 63 30 262 (nmin (199 + 1) 63) 0 = cML_m146_199_63_63_30_14 := by decide +kernel
private theorem hRL_m146_199_63_63_30_14 : buildRInf 14 1054 200 1 = rIL_m146_199_63_63_30_14 := by decide +kernel
theorem hTS_m146_199_63_63_30_14 : triStatsFast 199 63 63 30 = (177599, 20375401, 7236826) := by decide +kernel
private theorem hTR_m146_199_63_63_30_14_0 : triRankChunk 146 63 63 30 80 120 0 = 802667 := by decide +kernel
private theorem hTR_m146_199_63_63_30_14_1 : triRankChunk 146 63 63 30 80 40 802667 = 6209148 := by decide +kernel
private theorem hTR_m146_199_63_63_30_14_2 : triRankChunk 146 63 63 30 40 0 6209148 = 7525391 := by decide +kernel
theorem hTR_m146_199_63_63_30_14 : triRankFastB 146 199 63 63 30 = 7525391 := by
  apply triRankFastB_of_chunk
  rw [show 199 + 1 = 80 + 120 by decide, triRankChunk_add, Nat.zero_add, hTR_m146_199_63_63_30_14_0]
  rw [show 120 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_m146_199_63_63_30_14_1]
  exact hTR_m146_199_63_63_30_14_2
private theorem hPK_m146_199_63_63_30_14_0 : pluckerChunk 199 63 63 30 262 14 32 cML_m146_199_63_63_30_14 rIL_m146_199_63_63_30_14 1054 40 285 0 0 = (996401, 17947613) := by decide +kernel
private theorem hPK_m146_199_63_63_30_14_1 : pluckerChunk 199 63 63 30 262 14 32 cML_m146_199_63_63_30_14 rIL_m146_199_63_63_30_14 1054 40 245 996401 17947613 = (6017323, 141809526) := by decide +kernel
private theorem hPK_m146_199_63_63_30_14_2 : pluckerChunk 199 63 63 30 262 14 32 cML_m146_199_63_63_30_14 rIL_m146_199_63_63_30_14 1054 40 205 6017323 141809526 = (10774285, 402152230) := by decide +kernel
private theorem hPK_m146_199_63_63_30_14_3 : pluckerChunk 199 63 63 30 262 14 32 cML_m146_199_63_63_30_14 rIL_m146_199_63_63_30_14 1054 40 165 10774285 402152230 = (13846085, 691406610) := by decide +kernel
private theorem hPK_m146_199_63_63_30_14_4 : pluckerChunk 199 63 63 30 262 14 32 cML_m146_199_63_63_30_14 rIL_m146_199_63_63_30_14 1054 40 125 13846085 691406610 = (15234649, 875257840) := by decide +kernel
private theorem hPK_m146_199_63_63_30_14_5 : pluckerChunk 199 63 63 30 262 14 32 cML_m146_199_63_63_30_14 rIL_m146_199_63_63_30_14 1054 40 85 15234649 875257840 = (15384164, 900077569) := by decide +kernel
private theorem hPK_m146_199_63_63_30_14_6 : pluckerChunk 199 63 63 30 262 14 32 cML_m146_199_63_63_30_14 rIL_m146_199_63_63_30_14 1054 40 45 15384164 900077569 = (15384164, 900077569) := by decide +kernel
private theorem hPK_m146_199_63_63_30_14_7 : pluckerChunk 199 63 63 30 262 14 32 cML_m146_199_63_63_30_14 rIL_m146_199_63_63_30_14 1054 40 5 15384164 900077569 = (15384164, 900077569) := by decide +kernel
private theorem hPK_m146_199_63_63_30_14_8 : pluckerChunk 199 63 63 30 262 14 32 cML_m146_199_63_63_30_14 rIL_m146_199_63_63_30_14 1054 5 0 15384164 900077569 = (15384164, 900077569) := by decide +kernel
theorem hPK_m146_199_63_63_30_14 : pluckerUGFast 199 63 63 30 262 14 = (15384164, 900077569) := by
  apply pluckerUGFast_of_chunk hMF_m146_199_63_63_30_14 hsB_m146_199_63_63_30_14 hML_m146_199_63_63_30_14 hRL_m146_199_63_63_30_14
  rw [show 63 + 262 = 40 + 285 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_63_63_30_14_0]
  rw [show 285 = 40 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_63_63_30_14_1]
  rw [show 245 = 40 + 205 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_63_63_30_14_2]
  rw [show 205 = 40 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_63_63_30_14_3]
  rw [show 165 = 40 + 125 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_63_63_30_14_4]
  rw [show 125 = 40 + 85 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_63_63_30_14_5]
  rw [show 85 = 40 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_63_63_30_14_6]
  rw [show 45 = 40 + 5 by decide, pluckerChunk_add, Nat.zero_add, hPK_m146_199_63_63_30_14_7]
  exact hPK_m146_199_63_63_30_14_8

private def cML_m138_188_59_59_28_17 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 550, 577, 603, 628, 652, 675, 697, 718, 738, 757, 775, 792, 808, 823, 837, 850, 862, 873, 883, 892, 900, 907, 913, 918, 922, 925, 927]
private def rIL_m138_188_59_59_28_17 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597, 630, 663, 697, 731, 766, 801, 837, 873, 910]
private theorem hMF_m138_188_59_59_28_17 : cFastB 59 59 28 247 59 59 = 928 := by decide +kernel
private theorem hsB_m138_188_59_59_28_17 : Nat.sqrt 928 = 30 := by decide +kernel
private theorem hML_m138_188_59_59_28_17 : buildCMid 59 59 28 247 (nmin (188 + 1) 59) 0 = cML_m138_188_59_59_28_17 := by decide +kernel
private theorem hRL_m138_188_59_59_28_17 : buildRInf 17 928 200 1 = rIL_m138_188_59_59_28_17 := by decide +kernel
theorem hTS_m138_188_59_59_28_17 : triStatsFast 188 59 59 28 = (148016, 16024704, 5647054) := by decide +kernel
private theorem hTR_m138_188_59_59_28_17_0 : triRankChunk 138 59 59 28 80 109 0 = 749130 := by decide +kernel
private theorem hTR_m138_188_59_59_28_17_1 : triRankChunk 138 59 59 28 80 29 749130 = 5417824 := by decide +kernel
private theorem hTR_m138_188_59_59_28_17_2 : triRankChunk 138 59 59 28 29 0 5417824 = 5943739 := by decide +kernel
theorem hTR_m138_188_59_59_28_17 : triRankFastB 138 188 59 59 28 = 5943739 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 80 + 109 by decide, triRankChunk_add, Nat.zero_add, hTR_m138_188_59_59_28_17_0]
  rw [show 109 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_m138_188_59_59_28_17_1]
  exact hTR_m138_188_59_59_28_17_2
private theorem hPK_m138_188_59_59_28_17_0 : pluckerChunk 188 59 59 28 247 17 30 cML_m138_188_59_59_28_17 rIL_m138_188_59_59_28_17 928 40 266 0 0 = (913101, 19189770) := by decide +kernel
private theorem hPK_m138_188_59_59_28_17_1 : pluckerChunk 188 59 59 28 247 17 30 cML_m138_188_59_59_28_17 rIL_m138_188_59_59_28_17 928 40 226 913101 19189770 = (5124453, 142869609) := by decide +kernel
private theorem hPK_m138_188_59_59_28_17_2 : pluckerChunk 188 59 59 28 247 17 30 cML_m138_188_59_59_28_17 rIL_m138_188_59_59_28_17 928 40 186 5124453 142869609 = (8680653, 365628769) := by decide +kernel
private theorem hPK_m138_188_59_59_28_17_3 : pluckerChunk 188 59 59 28 247 17 30 cML_m138_188_59_59_28_17 rIL_m138_188_59_59_28_17 928 40 146 8680653 365628769 = (10752053, 576666329) := by decide +kernel
private theorem hPK_m138_188_59_59_28_17_4 : pluckerChunk 188 59 59 28 247 17 30 cML_m138_188_59_59_28_17 rIL_m138_188_59_59_28_17 928 40 106 10752053 576666329 = (11382143, 663886548) := by decide +kernel
private theorem hPK_m138_188_59_59_28_17_5 : pluckerChunk 188 59 59 28 247 17 30 cML_m138_188_59_59_28_17 rIL_m138_188_59_59_28_17 928 40 66 11382143 663886548 = (11389038, 665081967) := by decide +kernel
private theorem hPK_m138_188_59_59_28_17_6 : pluckerChunk 188 59 59 28 247 17 30 cML_m138_188_59_59_28_17 rIL_m138_188_59_59_28_17 928 40 26 11389038 665081967 = (11389038, 665081967) := by decide +kernel
private theorem hPK_m138_188_59_59_28_17_7 : pluckerChunk 188 59 59 28 247 17 30 cML_m138_188_59_59_28_17 rIL_m138_188_59_59_28_17 928 26 0 11389038 665081967 = (11389038, 665081967) := by decide +kernel
theorem hPK_m138_188_59_59_28_17 : pluckerUGFast 188 59 59 28 247 17 = (11389038, 665081967) := by
  apply pluckerUGFast_of_chunk hMF_m138_188_59_59_28_17 hsB_m138_188_59_59_28_17 hML_m138_188_59_59_28_17 hRL_m138_188_59_59_28_17
  rw [show 59 + 247 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_59_59_28_17_0]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_59_59_28_17_1]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_59_59_28_17_2]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_59_59_28_17_3]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_59_59_28_17_4]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_59_59_28_17_5]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_59_59_28_17_6]
  exact hPK_m138_188_59_59_28_17_7

private def cML_m135_184_57_57_26_24 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_m135_184_57_57_26_24 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 506, 544, 582, 621, 660, 700, 740, 781, 822]
private theorem hMF_m135_184_57_57_26_24 : cFastB 57 57 26 241 57 57 = 864 := by decide +kernel
private theorem hsB_m135_184_57_57_26_24 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem hML_m135_184_57_57_26_24 : buildCMid 57 57 26 241 (nmin (184 + 1) 57) 0 = cML_m135_184_57_57_26_24 := by decide +kernel
private theorem hRL_m135_184_57_57_26_24 : buildRInf 24 864 200 1 = rIL_m135_184_57_57_26_24 := by decide +kernel
theorem hTS_m135_184_57_57_26_24 : triStatsFast 184 57 57 26 = (135216, 14303664, 4972698) := by decide +kernel
private theorem hTR_m135_184_57_57_26_24_0 : triRankChunk 135 57 57 26 80 105 0 = 705315 := by decide +kernel
private theorem hTR_m135_184_57_57_26_24_1 : triRankChunk 135 57 57 26 80 25 705315 = 4979316 := by decide +kernel
private theorem hTR_m135_184_57_57_26_24_2 : triRankChunk 135 57 57 26 25 0 4979316 = 5321541 := by decide +kernel
theorem hTR_m135_184_57_57_26_24 : triRankFastB 135 184 57 57 26 = 5321541 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 80 + 105 by decide, triRankChunk_add, Nat.zero_add, hTR_m135_184_57_57_26_24_0]
  rw [show 105 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_m135_184_57_57_26_24_1]
  exact hTR_m135_184_57_57_26_24_2
private theorem hPK_m135_184_57_57_26_24_0 : pluckerChunk 184 57 57 26 241 24 29 cML_m135_184_57_57_26_24 rIL_m135_184_57_57_26_24 864 40 258 0 0 = (847651, 23750648) := by decide +kernel
private theorem hPK_m135_184_57_57_26_24_1 : pluckerChunk 184 57 57 26 241 24 29 cML_m135_184_57_57_26_24 rIL_m135_184_57_57_26_24 864 40 218 847651 23750648 = (4516308, 161932725) := by decide +kernel
private theorem hPK_m135_184_57_57_26_24_2 : pluckerChunk 184 57 57 26 241 24 29 cML_m135_184_57_57_26_24 rIL_m135_184_57_57_26_24 864 40 178 4516308 161932725 = (7378108, 369574845) := by decide +kernel
private theorem hPK_m135_184_57_57_26_24_3 : pluckerChunk 184 57 57 26 241 24 29 cML_m135_184_57_57_26_24 rIL_m135_184_57_57_26_24 864 40 138 7378108 369574845 = (8857508, 534519239) := by decide +kernel
private theorem hPK_m135_184_57_57_26_24_4 : pluckerChunk 184 57 57 26 241 24 29 cML_m135_184_57_57_26_24 rIL_m135_184_57_57_26_24 864 40 98 8857508 534519239 = (9111277, 571518470) := by decide +kernel
private theorem hPK_m135_184_57_57_26_24_5 : pluckerChunk 184 57 57 26 241 24 29 cML_m135_184_57_57_26_24 rIL_m135_184_57_57_26_24 864 40 58 9111277 571518470 = (9111277, 571518470) := by decide +kernel
private theorem hPK_m135_184_57_57_26_24_6 : pluckerChunk 184 57 57 26 241 24 29 cML_m135_184_57_57_26_24 rIL_m135_184_57_57_26_24 864 40 18 9111277 571518470 = (9111277, 571518470) := by decide +kernel
private theorem hPK_m135_184_57_57_26_24_7 : pluckerChunk 184 57 57 26 241 24 29 cML_m135_184_57_57_26_24 rIL_m135_184_57_57_26_24 864 18 0 9111277 571518470 = (9111277, 571518470) := by decide +kernel
theorem hPK_m135_184_57_57_26_24 : pluckerUGFast 184 57 57 26 241 24 = (9111277, 571518470) := by
  apply pluckerUGFast_of_chunk hMF_m135_184_57_57_26_24 hsB_m135_184_57_57_26_24 hML_m135_184_57_57_26_24 hRL_m135_184_57_57_26_24
  rw [show 57 + 241 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_57_57_26_24_0]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_57_57_26_24_1]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_57_57_26_24_2]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_57_57_26_24_3]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_57_57_26_24_4]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_57_57_26_24_5]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_57_57_26_24_6]
  exact hPK_m135_184_57_57_26_24_7

private def cML_m131_178_56_56_26_29 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_m131_178_56_56_26_29 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 720, 765, 811]
private theorem hMF_m131_178_56_56_26_29 : cFastB 56 56 26 234 56 56 = 837 := by decide +kernel
private theorem hsB_m131_178_56_56_26_29 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem hML_m131_178_56_56_26_29 : buildCMid 56 56 26 234 (nmin (178 + 1) 56) 0 = cML_m131_178_56_56_26_29 := by decide +kernel
private theorem hRL_m131_178_56_56_26_29 : buildRInf 29 837 200 1 = rIL_m131_178_56_56_26_29 := by decide +kernel
theorem hTS_m131_178_56_56_26_29 : triStatsFast 178 56 56 26 = (126387, 12958992, 4569453) := by decide +kernel
private theorem hTR_m131_178_56_56_26_29_0 : triRankChunk 131 56 56 26 80 99 0 = 728769 := by decide +kernel
private theorem hTR_m131_178_56_56_26_29_1 : triRankChunk 131 56 56 26 80 19 728769 = 4678213 := by decide +kernel
private theorem hTR_m131_178_56_56_26_29_2 : triRankChunk 131 56 56 26 19 0 4678213 = 4834488 := by decide +kernel
theorem hTR_m131_178_56_56_26_29 : triRankFastB 131 178 56 56 26 = 4834488 := by
  apply triRankFastB_of_chunk
  rw [show 178 + 1 = 80 + 99 by decide, triRankChunk_add, Nat.zero_add, hTR_m131_178_56_56_26_29_0]
  rw [show 99 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_m131_178_56_56_26_29_1]
  exact hTR_m131_178_56_56_26_29_2
private theorem hPK_m131_178_56_56_26_29_0 : pluckerChunk 178 56 56 26 234 29 28 cML_m131_178_56_56_26_29 rIL_m131_178_56_56_26_29 837 40 250 0 0 = (782201, 25830824) := by decide +kernel
private theorem hPK_m131_178_56_56_26_29_1 : pluckerChunk 178 56 56 26 234 29 28 cML_m131_178_56_56_26_29 rIL_m131_178_56_56_26_29 837 40 210 782201 25830824 = (4040251, 166406066) := by decide +kernel
private theorem hPK_m131_178_56_56_26_29_2 : pluckerChunk 178 56 56 26 234 29 28 cML_m131_178_56_56_26_29 rIL_m131_178_56_56_26_29 837 40 170 4040251 166406066 = (6426711, 353499826) := by decide +kernel
private theorem hPK_m131_178_56_56_26_29_3 : pluckerChunk 178 56 56 26 234 29 28 cML_m131_178_56_56_26_29 rIL_m131_178_56_56_26_29 837 40 130 6426711 353499826 = (7474886, 475835756) := by decide +kernel
private theorem hPK_m131_178_56_56_26_29_4 : pluckerChunk 178 56 56 26 234 29 28 cML_m131_178_56_56_26_29 rIL_m131_178_56_56_26_29 837 40 90 7474886 475835756 = (7553245, 487591087) := by decide +kernel
private theorem hPK_m131_178_56_56_26_29_5 : pluckerChunk 178 56 56 26 234 29 28 cML_m131_178_56_56_26_29 rIL_m131_178_56_56_26_29 837 40 50 7553245 487591087 = (7553245, 487591087) := by decide +kernel
private theorem hPK_m131_178_56_56_26_29_6 : pluckerChunk 178 56 56 26 234 29 28 cML_m131_178_56_56_26_29 rIL_m131_178_56_56_26_29 837 40 10 7553245 487591087 = (7553245, 487591087) := by decide +kernel
private theorem hPK_m131_178_56_56_26_29_7 : pluckerChunk 178 56 56 26 234 29 28 cML_m131_178_56_56_26_29 rIL_m131_178_56_56_26_29 837 10 0 7553245 487591087 = (7553245, 487591087) := by decide +kernel
theorem hPK_m131_178_56_56_26_29 : pluckerUGFast 178 56 56 26 234 29 = (7553245, 487591087) := by
  apply pluckerUGFast_of_chunk hMF_m131_178_56_56_26_29 hsB_m131_178_56_56_26_29 hML_m131_178_56_56_26_29 hRL_m131_178_56_56_26_29
  rw [show 56 + 234 = 40 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_m131_178_56_56_26_29_0]
  rw [show 250 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_m131_178_56_56_26_29_1]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_m131_178_56_56_26_29_2]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_m131_178_56_56_26_29_3]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_m131_178_56_56_26_29_4]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_m131_178_56_56_26_29_5]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_m131_178_56_56_26_29_6]
  exact hPK_m131_178_56_56_26_29_7

private def cML_m127_173_53_53_22_22 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 505, 526, 546, 565, 583, 600, 616, 631, 645, 658, 670, 681, 691, 700, 708, 715, 721, 726, 730, 733, 735]
private def rIL_m127_173_53_53_22_22 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723]
private theorem hMF_m127_173_53_53_22_22 : cFastB 53 53 22 226 53 53 = 736 := by decide +kernel
private theorem hsB_m127_173_53_53_22_22 : Nat.sqrt 736 = 27 := by decide +kernel
private theorem hML_m127_173_53_53_22_22 : buildCMid 53 53 22 226 (nmin (173 + 1) 53) 0 = cML_m127_173_53_53_22_22 := by decide +kernel
private theorem hRL_m127_173_53_53_22_22 : buildRInf 22 736 200 1 = rIL_m127_173_53_53_22_22 := by decide +kernel
theorem hTS_m127_173_53_53_22_22 : triStatsFast 173 53 53 22 = (108560, 10781296, 3677332) := by decide +kernel
private theorem hTR_m127_173_53_53_22_22_0 : triRankChunk 127 53 53 22 80 94 0 = 641652 := by decide +kernel
private theorem hTR_m127_173_53_53_22_22_1 : triRankChunk 127 53 53 22 80 14 641652 = 3967462 := by decide +kernel
private theorem hTR_m127_173_53_53_22_22_2 : triRankChunk 127 53 53 22 14 0 3967462 = 4033122 := by decide +kernel
theorem hTR_m127_173_53_53_22_22 : triRankFastB 127 173 53 53 22 = 4033122 := by
  apply triRankFastB_of_chunk
  rw [show 173 + 1 = 80 + 94 by decide, triRankChunk_add, Nat.zero_add, hTR_m127_173_53_53_22_22_0]
  rw [show 94 = 80 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_m127_173_53_53_22_22_1]
  exact hTR_m127_173_53_53_22_22_2
private theorem hPK_m127_173_53_53_22_22_0 : pluckerChunk 173 53 53 22 226 22 27 cML_m127_173_53_53_22_22 rIL_m127_173_53_53_22_22 736 40 239 0 0 = (794101, 20664495) := by decide +kernel
private theorem hPK_m127_173_53_53_22_22_1 : pluckerChunk 173 53 53 22 226 22 27 cML_m127_173_53_53_22_22 rIL_m127_173_53_53_22_22 736 40 199 794101 20664495 = (3809988, 134044061) := by decide +kernel
private theorem hPK_m127_173_53_53_22_22_2 : pluckerChunk 173 53 53 22 226 22 27 cML_m127_173_53_53_22_22 rIL_m127_173_53_53_22_22 736 40 159 3809988 134044061 = (5931468, 291214381) := by decide +kernel
private theorem hPK_m127_173_53_53_22_22_3 : pluckerChunk 173 53 53 22 226 22 27 cML_m127_173_53_53_22_22 rIL_m127_173_53_53_22_22 736 40 119 5931468 291214381 = (6875758, 397350768) := by decide +kernel
private theorem hPK_m127_173_53_53_22_22_4 : pluckerChunk 173 53 53 22 226 22 27 cML_m127_173_53_53_22_22 rIL_m127_173_53_53_22_22 736 40 79 6875758 397350768 = (6950053, 408155827) := by decide +kernel
private theorem hPK_m127_173_53_53_22_22_5 : pluckerChunk 173 53 53 22 226 22 27 cML_m127_173_53_53_22_22 rIL_m127_173_53_53_22_22 736 40 39 6950053 408155827 = (6950053, 408155827) := by decide +kernel
private theorem hPK_m127_173_53_53_22_22_6 : pluckerChunk 173 53 53 22 226 22 27 cML_m127_173_53_53_22_22 rIL_m127_173_53_53_22_22 736 39 0 6950053 408155827 = (6950053, 408155827) := by decide +kernel
theorem hPK_m127_173_53_53_22_22 : pluckerUGFast 173 53 53 22 226 22 = (6950053, 408155827) := by
  apply pluckerUGFast_of_chunk hMF_m127_173_53_53_22_22 hsB_m127_173_53_53_22_22 hML_m127_173_53_53_22_22 hRL_m127_173_53_53_22_22
  rw [show 53 + 226 = 40 + 239 by decide, pluckerChunk_add, Nat.zero_add, hPK_m127_173_53_53_22_22_0]
  rw [show 239 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_m127_173_53_53_22_22_1]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_m127_173_53_53_22_22_2]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_m127_173_53_53_22_22_3]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_m127_173_53_53_22_22_4]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_m127_173_53_53_22_22_5]
  exact hPK_m127_173_53_53_22_22_6

private def cML_m114_156_48_48_19_19 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 429, 447, 464, 480, 495, 509, 522, 534, 545, 555, 564, 572, 579, 585, 590, 594, 597, 599]
private def rIL_m114_156_48_48_19_19 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586]
private theorem hMF_m114_156_48_48_19_19 : cFastB 48 48 19 204 48 48 = 600 := by decide +kernel
private theorem hsB_m114_156_48_48_19_19 : Nat.sqrt 600 = 24 := by decide +kernel
private theorem hML_m114_156_48_48_19_19 : buildCMid 48 48 19 204 (nmin (156 + 1) 48) 0 = cML_m114_156_48_48_19_19 := by decide +kernel
private theorem hRL_m114_156_48_48_19_19 : buildRInf 19 600 200 1 = rIL_m114_156_48_48_19_19 := by decide +kernel
theorem hTS_m114_156_48_48_19_19 : triStatsFast 156 48 48 19 = (79800, 7149550, 2431510) := by decide +kernel
private theorem hTR_m114_156_48_48_19_19_0 : triRankChunk 114 48 48 19 80 77 0 = 577836 := by decide +kernel
private theorem hTR_m114_156_48_48_19_19_1 : triRankChunk 114 48 48 19 77 0 577836 = 2645811 := by decide +kernel
theorem hTR_m114_156_48_48_19_19 : triRankFastB 114 156 48 48 19 = 2645811 := by
  apply triRankFastB_of_chunk
  rw [show 156 + 1 = 80 + 77 by decide, triRankChunk_add, Nat.zero_add, hTR_m114_156_48_48_19_19_0]
  exact hTR_m114_156_48_48_19_19_1
private theorem hPK_m114_156_48_48_19_19_0 : pluckerChunk 156 48 48 19 204 19 24 cML_m114_156_48_48_19_19 rIL_m114_156_48_48_19_19 600 40 212 0 0 = (710801, 16368546) := by decide +kernel
private theorem hPK_m114_156_48_48_19_19_1 : pluckerChunk 156 48 48 19 204 19 24 cML_m114_156_48_48_19_19 rIL_m114_156_48_48_19_19 600 40 172 710801 16368546 = (2928676, 98932191) := by decide +kernel
private theorem hPK_m114_156_48_48_19_19_2 : pluckerChunk 156 48 48 19 204 19 24 cML_m114_156_48_48_19_19 rIL_m114_156_48_48_19_19 600 40 132 2928676 98932191 = (4274476, 199978991) := by decide +kernel
private theorem hPK_m114_156_48_48_19_19_3 : pluckerChunk 156 48 48 19 204 19 24 cML_m114_156_48_48_19_19 rIL_m114_156_48_48_19_19 600 40 92 4274476 199978991 = (4677761, 244824351) := by decide +kernel
private theorem hPK_m114_156_48_48_19_19_4 : pluckerChunk 156 48 48 19 204 19 24 cML_m114_156_48_48_19_19 rIL_m114_156_48_48_19_19 600 40 52 4677761 244824351 = (4679221, 245038280) := by decide +kernel
private theorem hPK_m114_156_48_48_19_19_5 : pluckerChunk 156 48 48 19 204 19 24 cML_m114_156_48_48_19_19 rIL_m114_156_48_48_19_19 600 40 12 4679221 245038280 = (4679221, 245038280) := by decide +kernel
private theorem hPK_m114_156_48_48_19_19_6 : pluckerChunk 156 48 48 19 204 19 24 cML_m114_156_48_48_19_19 rIL_m114_156_48_48_19_19 600 12 0 4679221 245038280 = (4679221, 245038280) := by decide +kernel
theorem hPK_m114_156_48_48_19_19 : pluckerUGFast 156 48 48 19 204 19 = (4679221, 245038280) := by
  apply pluckerUGFast_of_chunk hMF_m114_156_48_48_19_19 hsB_m114_156_48_48_19_19 hML_m114_156_48_48_19_19 hRL_m114_156_48_48_19_19
  rw [show 48 + 204 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_m114_156_48_48_19_19_0]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_m114_156_48_48_19_19_1]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_m114_156_48_48_19_19_2]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_m114_156_48_48_19_19_3]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_m114_156_48_48_19_19_4]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_m114_156_48_48_19_19_5]
  exact hPK_m114_156_48_48_19_19_6

private def cML_m99_135_41_41_16_13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 322, 337, 351, 364, 376, 387, 397, 406, 414, 421, 427, 432, 436, 439, 441]
private def rIL_m99_135_41_41_16_13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429]
private theorem hMF_m99_135_41_41_16_13 : cFastB 41 41 16 176 41 41 = 442 := by decide +kernel
private theorem hsB_m99_135_41_41_16_13 : Nat.sqrt 442 = 21 := by decide +kernel
private theorem hML_m99_135_41_41_16_13 : buildCMid 41 41 16 176 (nmin (135 + 1) 41) 0 = cML_m99_135_41_41_16_13 := by decide +kernel
private theorem hRL_m99_135_41_41_16_13 : buildRInf 13 442 200 1 = rIL_m99_135_41_41_16_13 := by decide +kernel
theorem hTS_m99_135_41_41_16_13 : triStatsFast 135 41 41 16 = (51051, 3951480, 1325235) := by decide +kernel
private theorem hTR_m99_135_41_41_16_13_0 : triRankChunk 99 41 41 16 80 56 0 = 503332 := by decide +kernel
private theorem hTR_m99_135_41_41_16_13_1 : triRankChunk 99 41 41 16 56 0 503332 = 1482141 := by decide +kernel
theorem hTR_m99_135_41_41_16_13 : triRankFastB 99 135 41 41 16 = 1482141 := by
  apply triRankFastB_of_chunk
  rw [show 135 + 1 = 80 + 56 by decide, triRankChunk_add, Nat.zero_add, hTR_m99_135_41_41_16_13_0]
  exact hTR_m99_135_41_41_16_13_1
private theorem hPK_m99_135_41_41_16_13_0 : pluckerChunk 135 41 41 16 176 13 21 cML_m99_135_41_41_16_13 rIL_m99_135_41_41_16_13 442 40 177 0 0 = (617844, 10557018) := by decide +kernel
private theorem hPK_m99_135_41_41_16_13_1 : pluckerChunk 135 41 41 16 176 13 21 cML_m99_135_41_41_16_13 rIL_m99_135_41_41_16_13 442 40 137 617844 10557018 = (2007933, 59786094) := by decide +kernel
private theorem hPK_m99_135_41_41_16_13_2 : pluckerChunk 135 41 41 16 176 13 21 cML_m99_135_41_41_16_13 rIL_m99_135_41_41_16_13 442 40 97 2007933 59786094 = (2693813, 110393793) := by decide +kernel
private theorem hPK_m99_135_41_41_16_13_3 : pluckerChunk 135 41 41 16 176 13 21 cML_m99_135_41_41_16_13 rIL_m99_135_41_41_16_13 442 40 57 2693813 110393793 = (2780705, 119605689) := by decide +kernel
private theorem hPK_m99_135_41_41_16_13_4 : pluckerChunk 135 41 41 16 176 13 21 cML_m99_135_41_41_16_13 rIL_m99_135_41_41_16_13 442 40 17 2780705 119605689 = (2780705, 119605689) := by decide +kernel
private theorem hPK_m99_135_41_41_16_13_5 : pluckerChunk 135 41 41 16 176 13 21 cML_m99_135_41_41_16_13 rIL_m99_135_41_41_16_13 442 17 0 2780705 119605689 = (2780705, 119605689) := by decide +kernel
theorem hPK_m99_135_41_41_16_13 : pluckerUGFast 135 41 41 16 176 13 = (2780705, 119605689) := by
  apply pluckerUGFast_of_chunk hMF_m99_135_41_41_16_13 hsB_m99_135_41_41_16_13 hML_m99_135_41_41_16_13 hRL_m99_135_41_41_16_13
  rw [show 41 + 176 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_m99_135_41_41_16_13_0]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_m99_135_41_41_16_13_1]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_m99_135_41_41_16_13_2]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_m99_135_41_41_16_13_3]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_m99_135_41_41_16_13_4]
  exact hPK_m99_135_41_41_16_13_5

private def cML_m91_124_37_37_15_10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 263, 277, 290, 302, 313, 323, 332, 340, 347, 353, 358, 362, 365, 367]
private def rIL_m91_124_37_37_15_10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364]
private theorem hMF_m91_124_37_37_15_10 : cFastB 37 37 15 161 37 37 = 368 := by decide +kernel
private theorem hsB_m91_124_37_37_15_10 : Nat.sqrt 368 = 19 := by decide +kernel
private theorem hML_m91_124_37_37_15_10 : buildCMid 37 37 15 161 (nmin (124 + 1) 37) 0 = cML_m91_124_37_37_15_10 := by decide +kernel
private theorem hRL_m91_124_37_37_15_10 : buildRInf 10 368 200 1 = rIL_m91_124_37_37_15_10 := by decide +kernel
theorem hTS_m91_124_37_37_15_10 : triStatsFast 124 37 37 15 = (39192, 2780424, 922560) := by decide +kernel
private theorem hTR_m91_124_37_37_15_10_0 : triRankChunk 91 37 37 15 80 45 0 = 456022 := by decide +kernel
private theorem hTR_m91_124_37_37_15_10_1 : triRankChunk 91 37 37 15 45 0 456022 = 1050710 := by decide +kernel
theorem hTR_m91_124_37_37_15_10 : triRankFastB 91 124 37 37 15 = 1050710 := by
  apply triRankFastB_of_chunk
  rw [show 124 + 1 = 80 + 45 by decide, triRankChunk_add, Nat.zero_add, hTR_m91_124_37_37_15_10_0]
  exact hTR_m91_124_37_37_15_10_1
private theorem hPK_m91_124_37_37_15_10_0 : pluckerChunk 124 37 37 15 161 10 19 cML_m91_124_37_37_15_10 rIL_m91_124_37_37_15_10 368 40 158 0 0 = (562388, 8009088) := by decide +kernel
private theorem hPK_m91_124_37_37_15_10_1 : pluckerChunk 124 37 37 15 161 10 19 cML_m91_124_37_37_15_10 rIL_m91_124_37_37_15_10 368 40 118 562388 8009088 = (1588490, 44029612) := by decide +kernel
private theorem hPK_m91_124_37_37_15_10_2 : pluckerChunk 124 37 37 15 161 10 19 cML_m91_124_37_37_15_10 rIL_m91_124_37_37_15_10 368 40 78 1588490 44029612 = (2026531, 75890117) := by decide +kernel
private theorem hPK_m91_124_37_37_15_10_3 : pluckerChunk 124 37 37 15 161 10 19 cML_m91_124_37_37_15_10 rIL_m91_124_37_37_15_10 368 40 38 2026531 75890117 = (2050811, 78407769) := by decide +kernel
private theorem hPK_m91_124_37_37_15_10_4 : pluckerChunk 124 37 37 15 161 10 19 cML_m91_124_37_37_15_10 rIL_m91_124_37_37_15_10 368 38 0 2050811 78407769 = (2050811, 78407769) := by decide +kernel
theorem hPK_m91_124_37_37_15_10 : pluckerUGFast 124 37 37 15 161 10 = (2050811, 78407769) := by
  apply pluckerUGFast_of_chunk hMF_m91_124_37_37_15_10 hsB_m91_124_37_37_15_10 hML_m91_124_37_37_15_10 hRL_m91_124_37_37_15_10
  rw [show 37 + 161 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_m91_124_37_37_15_10_0]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_m91_124_37_37_15_10_1]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_m91_124_37_37_15_10_2]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_m91_124_37_37_15_10_3]
  exact hPK_m91_124_37_37_15_10_4

private def cML_m79_108_33_33_14_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 209, 222, 234, 245, 255, 264, 272, 279, 285, 290, 294, 297, 299]
private def rIL_m79_108_33_33_14_7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296]
private theorem hMF_m79_108_33_33_14_7 : cFastB 33 33 14 141 33 33 = 300 := by decide +kernel
private theorem hsB_m79_108_33_33_14_7 : Nat.sqrt 300 = 17 := by decide +kernel
private theorem hML_m79_108_33_33_14_7 : buildCMid 33 33 14 141 (nmin (108 + 1) 33) 0 = cML_m79_108_33_33_14_7 := by decide +kernel
private theorem hRL_m79_108_33_33_14_7 : buildRInf 7 300 200 1 = rIL_m79_108_33_33_14_7 := by decide +kernel
theorem hTS_m79_108_33_33_14_7 : triStatsFast 108 33 33 14 = (27750, 1719650, 584750) := by decide +kernel
private theorem hTR_m79_108_33_33_14_7_0 : triRankChunk 79 33 33 14 80 29 0 = 419655 := by decide +kernel
private theorem hTR_m79_108_33_33_14_7_1 : triRankChunk 79 33 33 14 29 0 419655 = 641240 := by decide +kernel
theorem hTR_m79_108_33_33_14_7 : triRankFastB 79 108 33 33 14 = 641240 := by
  apply triRankFastB_of_chunk
  rw [show 108 + 1 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_m79_108_33_33_14_7_0]
  exact hTR_m79_108_33_33_14_7_1
private theorem hPK_m79_108_33_33_14_7_0 : pluckerChunk 108 33 33 14 141 7 17 cML_m79_108_33_33_14_7 rIL_m79_108_33_33_14_7 300 40 134 0 0 = (460389, 5417011) := by decide +kernel
private theorem hPK_m79_108_33_33_14_7_1 : pluckerChunk 108 33 33 14 141 7 17 cML_m79_108_33_33_14_7 rIL_m79_108_33_33_14_7 300 40 94 460389 5417011 = (1131575, 28468913) := by decide +kernel
private theorem hPK_m79_108_33_33_14_7_2 : pluckerChunk 108 33 33 14 141 7 17 cML_m79_108_33_33_14_7 rIL_m79_108_33_33_14_7 300 40 54 1131575 28468913 = (1330525, 42300124) := by decide +kernel
private theorem hPK_m79_108_33_33_14_7_3 : pluckerChunk 108 33 33 14 141 7 17 cML_m79_108_33_33_14_7 rIL_m79_108_33_33_14_7 300 40 14 1330525 42300124 = (1330961, 42344414) := by decide +kernel
private theorem hPK_m79_108_33_33_14_7_4 : pluckerChunk 108 33 33 14 141 7 17 cML_m79_108_33_33_14_7 rIL_m79_108_33_33_14_7 300 14 0 1330961 42344414 = (1330961, 42344414) := by decide +kernel
theorem hPK_m79_108_33_33_14_7 : pluckerUGFast 108 33 33 14 141 7 = (1330961, 42344414) := by
  apply pluckerUGFast_of_chunk hMF_m79_108_33_33_14_7 hsB_m79_108_33_33_14_7 hML_m79_108_33_33_14_7 hRL_m79_108_33_33_14_7
  rw [show 33 + 141 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_m79_108_33_33_14_7_0]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_m79_108_33_33_14_7_1]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_m79_108_33_33_14_7_2]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_m79_108_33_33_14_7_3]
  exact hPK_m79_108_33_33_14_7_4

private def cML_m72_98_29_29_13_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 160, 172, 183, 193, 202, 210, 217, 223, 228, 232, 235, 237]
private def rIL_m72_98_29_29_13_5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227]
private theorem hMF_m72_98_29_29_13_5 : cFastB 29 29 13 127 29 29 = 238 := by decide +kernel
private theorem hsB_m72_98_29_29_13_5 : Nat.sqrt 238 = 15 := by decide +kernel
private theorem hML_m72_98_29_29_13_5 : buildCMid 29 29 13 127 (nmin (98 + 1) 29) 0 = cML_m72_98_29_29_13_5 := by decide +kernel
private theorem hRL_m72_98_29_29_13_5 : buildRInf 5 238 200 1 = rIL_m72_98_29_29_13_5 := by decide +kernel
theorem hTS_m72_98_29_29_13_5 : triStatsFast 98 29 29 13 = (20111, 1126454, 374304) := by decide +kernel
private theorem hTR_m72_98_29_29_13_5_0 : triRankChunk 72 29 29 13 80 19 0 = 353118 := by decide +kernel
private theorem hTR_m72_98_29_29_13_5_1 : triRankChunk 72 29 29 13 19 0 353118 = 428781 := by decide +kernel
theorem hTR_m72_98_29_29_13_5 : triRankFastB 72 98 29 29 13 = 428781 := by
  apply triRankFastB_of_chunk
  rw [show 98 + 1 = 80 + 19 by decide, triRankChunk_add, Nat.zero_add, hTR_m72_98_29_29_13_5_0]
  exact hTR_m72_98_29_29_13_5_1
private theorem hPK_m72_98_29_29_13_5_0 : pluckerChunk 98 29 29 13 127 5 15 cML_m72_98_29_29_13_5 rIL_m72_98_29_29_13_5 238 40 116 0 0 = (377211, 3967325) := by decide +kernel
private theorem hPK_m72_98_29_29_13_5_1 : pluckerChunk 98 29 29 13 127 5 15 cML_m72_98_29_29_13_5 rIL_m72_98_29_29_13_5 238 40 76 377211 3967325 = (824186, 19519859) := by decide +kernel
private theorem hPK_m72_98_29_29_13_5_2 : pluckerChunk 98 29 29 13 127 5 15 cML_m72_98_29_29_13_5 rIL_m72_98_29_29_13_5 238 40 36 824186 19519859 = (914552, 25624802) := by decide +kernel
private theorem hPK_m72_98_29_29_13_5_3 : pluckerChunk 98 29 29 13 127 5 15 cML_m72_98_29_29_13_5 rIL_m72_98_29_29_13_5 238 36 0 914552 25624802 = (914552, 25624802) := by decide +kernel
theorem hPK_m72_98_29_29_13_5 : pluckerUGFast 98 29 29 13 127 5 = (914552, 25624802) := by
  apply pluckerUGFast_of_chunk hMF_m72_98_29_29_13_5 hsB_m72_98_29_29_13_5 hML_m72_98_29_29_13_5 hRL_m72_98_29_29_13_5
  rw [show 29 + 127 = 40 + 116 by decide, pluckerChunk_add, Nat.zero_add, hPK_m72_98_29_29_13_5_0]
  rw [show 116 = 40 + 76 by decide, pluckerChunk_add, Nat.zero_add, hPK_m72_98_29_29_13_5_1]
  rw [show 76 = 40 + 36 by decide, pluckerChunk_add, Nat.zero_add, hPK_m72_98_29_29_13_5_2]
  exact hPK_m72_98_29_29_13_5_3

private def cML_m65_89_26_26_13_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 118, 130, 141, 151, 160, 168, 175, 181, 186, 190, 193, 195]
private def rIL_m65_89_26_26_13_5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195]
private theorem hMF_m65_89_26_26_13_5 : cFastB 26 26 13 115 26 26 = 196 := by decide +kernel
private theorem hsB_m65_89_26_26_13_5 : Nat.sqrt 196 = 14 := by decide +kernel
private theorem hML_m65_89_26_26_13_5 : buildCMid 26 26 13 115 (nmin (89 + 1) 26) 0 = cML_m65_89_26_26_13_5 := by decide +kernel
private theorem hRL_m65_89_26_26_13_5 : buildRInf 5 196 200 1 = rIL_m65_89_26_26_13_5 := by decide +kernel
theorem hTS_m65_89_26_26_13_5 : triStatsFast 89 26 26 13 = (15092, 766507, 252889) := by decide +kernel
private theorem hTR_m65_89_26_26_13_5_0 : triRankChunk 65 26 26 13 80 10 0 = 276382 := by decide +kernel
private theorem hTR_m65_89_26_26_13_5_1 : triRankChunk 65 26 26 13 10 0 276382 = 289197 := by decide +kernel
theorem hTR_m65_89_26_26_13_5 : triRankFastB 65 89 26 26 13 = 289197 := by
  apply triRankFastB_of_chunk
  rw [show 89 + 1 = 80 + 10 by decide, triRankChunk_add, Nat.zero_add, hTR_m65_89_26_26_13_5_0]
  exact hTR_m65_89_26_26_13_5_1
private theorem hPK_m65_89_26_26_13_5_0 : pluckerChunk 89 26 26 13 115 5 14 cML_m65_89_26_26_13_5 rIL_m65_89_26_26_13_5 196 40 101 0 0 = (298573, 3403109) := by decide +kernel
private theorem hPK_m65_89_26_26_13_5_1 : pluckerChunk 89 26 26 13 115 5 14 cML_m65_89_26_26_13_5 rIL_m65_89_26_26_13_5 196 40 61 298573 3403109 = (583653, 13970869) := by decide +kernel
private theorem hPK_m65_89_26_26_13_5_2 : pluckerChunk 89 26 26 13 115 5 14 cML_m65_89_26_26_13_5 rIL_m65_89_26_26_13_5 196 40 21 583653 13970869 = (612353, 15905544) := by decide +kernel
private theorem hPK_m65_89_26_26_13_5_3 : pluckerChunk 89 26 26 13 115 5 14 cML_m65_89_26_26_13_5 rIL_m65_89_26_26_13_5 196 21 0 612353 15905544 = (612353, 15905544) := by decide +kernel
theorem hPK_m65_89_26_26_13_5 : pluckerUGFast 89 26 26 13 115 5 = (612353, 15905544) := by
  apply pluckerUGFast_of_chunk hMF_m65_89_26_26_13_5 hsB_m65_89_26_26_13_5 hML_m65_89_26_26_13_5 hRL_m65_89_26_26_13_5
  rw [show 26 + 115 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_m65_89_26_26_13_5_0]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_m65_89_26_26_13_5_1]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_m65_89_26_26_13_5_2]
  exact hPK_m65_89_26_26_13_5_3

private def cML_m46_63_19_19_8_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 80, 87, 93, 98, 102, 105, 107]
private def rIL_m46_63_19_19_8_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101]
private theorem hMF_m46_63_19_19_8_2 : cFastB 19 19 8 82 19 19 = 108 := by decide +kernel
private theorem hsB_m46_63_19_19_8_2 : Nat.sqrt 108 = 10 := by decide +kernel
private theorem hML_m46_63_19_19_8_2 : buildCMid 19 19 8 82 (nmin (63 + 1) 19) 0 = cML_m46_63_19_19_8_2 := by decide +kernel
private theorem hRL_m46_63_19_19_8_2 : buildRInf 2 108 200 1 = rIL_m46_63_19_19_8_2 := by decide +kernel
theorem hTS_m46_63_19_19_8_2 : triStatsFast 63 19 19 8 = (5886, 212364, 70914) := by decide +kernel
private theorem hTR_m46_63_19_19_8_2_0 : triRankChunk 46 19 19 8 64 0 0 = 79829 := by decide +kernel
theorem hTR_m46_63_19_19_8_2 : triRankFastB 46 63 19 19 8 = 79829 := by
  apply triRankFastB_of_chunk
  exact hTR_m46_63_19_19_8_2_0
private theorem hPK_m46_63_19_19_8_2_0 : pluckerChunk 63 19 19 8 82 2 10 cML_m46_63_19_19_8_2 rIL_m46_63_19_19_8_2 108 40 61 0 0 = (131643, 1330410) := by decide +kernel
private theorem hPK_m46_63_19_19_8_2_1 : pluckerChunk 63 19 19 8 82 2 10 cML_m46_63_19_19_8_2 rIL_m46_63_19_19_8_2 108 40 21 131643 1330410 = (185545, 3163752) := by decide +kernel
private theorem hPK_m46_63_19_19_8_2_2 : pluckerChunk 63 19 19 8 82 2 10 cML_m46_63_19_19_8_2 rIL_m46_63_19_19_8_2 108 21 0 185545 3163752 = (185545, 3163752) := by decide +kernel
theorem hPK_m46_63_19_19_8_2 : pluckerUGFast 63 19 19 8 82 2 = (185545, 3163752) := by
  apply pluckerUGFast_of_chunk hMF_m46_63_19_19_8_2 hsB_m46_63_19_19_8_2 hML_m46_63_19_19_8_2 hRL_m46_63_19_19_8_2
  rw [show 19 + 82 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_m46_63_19_19_8_2_0]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_m46_63_19_19_8_2_1]
  exact hPK_m46_63_19_19_8_2_2

end Koala7039
