import ProximityPrize.SubmissionLower.MiddleBanks7000Core
import ProximityPrize.SubmissionLower.Grades7044B2

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 58000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks

private def cML_m323_439_143_143_67_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2414, 2482, 2550, 2618, 2686, 2754, 2822, 2890, 2958, 3025, 3091, 3156, 3220, 3283, 3345, 3406, 3466, 3525, 3583, 3640, 3696, 3751, 3805, 3858, 3910, 3961, 4011, 4060, 4108, 4155, 4201, 4246, 4290, 4333, 4375, 4416, 4456, 4495, 4533, 4570, 4606, 4641, 4675, 4708, 4740, 4771, 4801, 4830, 4858, 4885, 4911, 4936, 4960, 4983, 5005, 5026, 5046, 5065, 5083, 5100, 5116, 5131, 5145, 5158, 5170, 5181, 5191, 5200, 5208, 5215, 5221, 5226, 5230, 5233, 5235]
private def rIL_m323_439_143_143_67_7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317, 2366, 2416, 2466, 2517, 2568, 2620, 2672, 2725, 2778, 2832, 2886, 2941, 2996, 3052, 3108, 3165, 3222, 3280, 3338, 3397, 3456, 3516, 3576, 3637, 3698, 3760, 3822, 3885, 3948, 4012, 4076, 4141, 4206, 4272, 4338, 4405, 4472, 4540, 4608, 4677, 4746, 4816, 4886, 4957, 5028, 5100, 5172]
private theorem hMF_m323_439_143_143_67_7 : cFastB 143 143 67 582 143 143 = 5236 := by decide +kernel
private theorem hsB_m323_439_143_143_67_7 : Nat.sqrt 5236 = 72 := by decide +kernel
private theorem hML_m323_439_143_143_67_7 : buildCMid 143 143 67 582 (nmin (439 + 1) 143) 0 = cML_m323_439_143_143_67_7 := by decide +kernel
private theorem hRL_m323_439_143_143_67_7 : buildRInf 7 5236 200 1 = rIL_m323_439_143_143_67_7 := by decide +kernel
theorem hTS_m323_439_143_143_67_7 : triStatsFast 439 143 143 67 = (1929466, 490194320, 178682988) := by decide +kernel
private theorem hTR_m323_439_143_143_67_7_0 : triRankChunk 323 143 143 67 50 390 0 = 517641 := by decide +kernel
private theorem hTR_m323_439_143_143_67_7_1 : triRankChunk 323 143 143 67 50 340 517641 = 3625671 := by decide +kernel
private theorem hTR_m323_439_143_143_67_7_2 : triRankChunk 323 143 143 67 50 290 3625671 = 12281835 := by decide +kernel
private theorem hTR_m323_439_143_143_67_7_3 : triRankChunk 323 143 143 67 50 240 12281835 = 29505709 := by decide +kernel
private theorem hTR_m323_439_143_143_67_7_4 : triRankChunk 323 143 143 67 50 190 29505709 = 58109123 := by decide +kernel
private theorem hTR_m323_439_143_143_67_7_5 : triRankChunk 323 143 143 67 50 140 58109123 = 99602829 := by decide +kernel
private theorem hTR_m323_439_143_143_67_7_6 : triRankChunk 323 143 143 67 50 90 99602829 = 148418254 := by decide +kernel
private theorem hTR_m323_439_143_143_67_7_7 : triRankChunk 323 143 143 67 50 40 148418254 = 176633802 := by decide +kernel
private theorem hTR_m323_439_143_143_67_7_8 : triRankChunk 323 143 143 67 40 0 176633802 = 180006052 := by decide +kernel
theorem hTR_m323_439_143_143_67_7 : triRankFastB 323 439 143 143 67 = 180006052 := by
  apply triRankFastB_of_chunk
  rw [show 439 + 1 = 50 + 390 by decide, triRankChunk_add, Nat.zero_add, hTR_m323_439_143_143_67_7_0]
  rw [show 390 = 50 + 340 by decide, triRankChunk_add, Nat.zero_add, hTR_m323_439_143_143_67_7_1]
  rw [show 340 = 50 + 290 by decide, triRankChunk_add, Nat.zero_add, hTR_m323_439_143_143_67_7_2]
  rw [show 290 = 50 + 240 by decide, triRankChunk_add, Nat.zero_add, hTR_m323_439_143_143_67_7_3]
  rw [show 240 = 50 + 190 by decide, triRankChunk_add, Nat.zero_add, hTR_m323_439_143_143_67_7_4]
  rw [show 190 = 50 + 140 by decide, triRankChunk_add, Nat.zero_add, hTR_m323_439_143_143_67_7_5]
  rw [show 140 = 50 + 90 by decide, triRankChunk_add, Nat.zero_add, hTR_m323_439_143_143_67_7_6]
  rw [show 90 = 50 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_m323_439_143_143_67_7_7]
  exact hTR_m323_439_143_143_67_7_8
private theorem hPK_m323_439_143_143_67_7_0 : pluckerChunk 439 143 143 67 582 7 72 cML_m323_439_143_143_67_7 rIL_m323_439_143_143_67_7 5236 28 697 0 0 = (896605, 8954091) := by decide +kernel
private theorem hPK_m323_439_143_143_67_7_1 : pluckerChunk 439 143 143 67 582 7 72 cML_m323_439_143_143_67_7 rIL_m323_439_143_143_67_7 5236 28 669 896605 8954091 = (6446555, 79510111) := by decide +kernel
private theorem hPK_m323_439_143_143_67_7_2 : pluckerChunk 439 143 143 67 582 7 72 cML_m323_439_143_143_67_7 rIL_m323_439_143_143_67_7 5236 28 641 6446555 79510111 = (20532610, 301923953) := by decide +kernel
private theorem hPK_m323_439_143_143_67_7_3 : pluckerChunk 439 143 143 67 582 7 72 cML_m323_439_143_143_67_7 rIL_m323_439_143_143_67_7 5236 28 613 20532610 301923953 = (46474095, 794526569) := by decide +kernel
private theorem hPK_m323_439_143_143_67_7_4 : pluckerChunk 439 143 143 67 582 7 72 cML_m323_439_143_143_67_7 rIL_m323_439_143_143_67_7 5236 28 585 46474095 794526569 = (87022079, 1697823784) := by decide +kernel
private theorem hPK_m323_439_143_143_67_7_5 : pluckerChunk 439 143 143 67 582 7 72 cML_m323_439_143_143_67_7 rIL_m323_439_143_143_67_7 5236 28 557 87022079 1697823784 = (136690644, 3159118680) := by decide +kernel
private theorem hPK_m323_439_143_143_67_7_6 : pluckerChunk 439 143 143 67 582 7 72 cML_m323_439_143_143_67_7 rIL_m323_439_143_143_67_7 5236 28 529 136690644 3159118680 = (184110711, 5306007409) := by decide +kernel
private theorem hPK_m323_439_143_143_67_7_7 : pluckerChunk 439 143 143 67 582 7 72 cML_m323_439_143_143_67_7 rIL_m323_439_143_143_67_7 5236 28 501 184110711 5306007409 = (228426472, 8232440813) := by decide +kernel
private theorem hPK_m323_439_143_143_67_7_8 : pluckerChunk 439 143 143 67 582 7 72 cML_m323_439_143_143_67_7 rIL_m323_439_143_143_67_7 5236 28 473 228426472 8232440813 = (269041120, 11926909624) := by decide +kernel
private theorem hPK_m323_439_143_143_67_7_9 : pluckerChunk 439 143 143 67 582 7 72 cML_m323_439_143_143_67_7 rIL_m323_439_143_143_67_7 5236 28 445 269041120 11926909624 = (305634780, 16253368311) := by decide +kernel
private theorem hPK_m323_439_143_143_67_7_10 : pluckerChunk 439 143 143 67 582 7 72 cML_m323_439_143_143_67_7 rIL_m323_439_143_143_67_7 5236 28 417 305634780 16253368311 = (338125140, 21001187667) := by decide +kernel
private theorem hPK_m323_439_143_143_67_7_11 : pluckerChunk 439 143 143 67 582 7 72 cML_m323_439_143_143_67_7 rIL_m323_439_143_143_67_7 5236 28 389 338125140 21001187667 = (366510476, 25940825167) := by decide +kernel
private theorem hPK_m323_439_143_143_67_7_12 : pluckerChunk 439 143 143 67 582 7 72 cML_m323_439_143_143_67_7 rIL_m323_439_143_143_67_7 5236 28 361 366510476 25940825167 = (390790788, 30842399467) := by decide +kernel
private theorem hPK_m323_439_143_143_67_7_13 : pluckerChunk 439 143 143 67 582 7 72 cML_m323_439_143_143_67_7 rIL_m323_439_143_143_67_7 5236 28 333 390790788 30842399467 = (410966076, 35476029223) := by decide +kernel
private theorem hPK_m323_439_143_143_67_7_14 : pluckerChunk 439 143 143 67 582 7 72 cML_m323_439_143_143_67_7 rIL_m323_439_143_143_67_7 5236 28 305 410966076 35476029223 = (427036340, 39611833091) := by decide +kernel
private theorem hPK_m323_439_143_143_67_7_15 : pluckerChunk 439 143 143 67 582 7 72 cML_m323_439_143_143_67_7 rIL_m323_439_143_143_67_7 5236 28 277 427036340 39611833091 = (439005466, 43021099392) := by decide +kernel
private theorem hPK_m323_439_143_143_67_7_16 : pluckerChunk 439 143 143 67 582 7 72 cML_m323_439_143_143_67_7 rIL_m323_439_143_143_67_7 5236 28 249 439005466 43021099392 = (447022237, 45522840087) := by decide +kernel
private theorem hPK_m323_439_143_143_67_7_17 : pluckerChunk 439 143 143 67 582 7 72 cML_m323_439_143_143_67_7 rIL_m323_439_143_143_67_7 5236 28 221 447022237 45522840087 = (451575884, 47068347133) := by decide +kernel
private theorem hPK_m323_439_143_143_67_7_18 : pluckerChunk 439 143 143 67 582 7 72 cML_m323_439_143_143_67_7 rIL_m323_439_143_143_67_7 5236 28 193 451575884 47068347133 = (453467655, 47764085068) := by decide +kernel
private theorem hPK_m323_439_143_143_67_7_19 : pluckerChunk 439 143 143 67 582 7 72 cML_m323_439_143_143_67_7 rIL_m323_439_143_143_67_7 5236 28 165 453467655 47764085068 = (453806126, 47898641590) := by decide +kernel
private theorem hPK_m323_439_143_143_67_7_20 : pluckerChunk 439 143 143 67 582 7 72 cML_m323_439_143_143_67_7 rIL_m323_439_143_143_67_7 5236 28 137 453806126 47898641590 = (453806390, 47898755859) := by decide +kernel
private theorem hPK_m323_439_143_143_67_7_21 : pluckerChunk 439 143 143 67 582 7 72 cML_m323_439_143_143_67_7 rIL_m323_439_143_143_67_7 5236 28 109 453806390 47898755859 = (453806390, 47898755859) := by decide +kernel
private theorem hPK_m323_439_143_143_67_7_22 : pluckerChunk 439 143 143 67 582 7 72 cML_m323_439_143_143_67_7 rIL_m323_439_143_143_67_7 5236 28 81 453806390 47898755859 = (453806390, 47898755859) := by decide +kernel
private theorem hPK_m323_439_143_143_67_7_23 : pluckerChunk 439 143 143 67 582 7 72 cML_m323_439_143_143_67_7 rIL_m323_439_143_143_67_7 5236 28 53 453806390 47898755859 = (453806390, 47898755859) := by decide +kernel
private theorem hPK_m323_439_143_143_67_7_24 : pluckerChunk 439 143 143 67 582 7 72 cML_m323_439_143_143_67_7 rIL_m323_439_143_143_67_7 5236 28 25 453806390 47898755859 = (453806390, 47898755859) := by decide +kernel
private theorem hPK_m323_439_143_143_67_7_25 : pluckerChunk 439 143 143 67 582 7 72 cML_m323_439_143_143_67_7 rIL_m323_439_143_143_67_7 5236 25 0 453806390 47898755859 = (453806390, 47898755859) := by decide +kernel
theorem hPK_m323_439_143_143_67_7 : pluckerUGFast 439 143 143 67 582 7 = (453806390, 47898755859) := by
  apply pluckerUGFast_of_chunk hMF_m323_439_143_143_67_7 hsB_m323_439_143_143_67_7 hML_m323_439_143_143_67_7 hRL_m323_439_143_143_67_7
  rw [show 143 + 582 = 28 + 697 by decide, pluckerChunk_add, Nat.zero_add, hPK_m323_439_143_143_67_7_0]
  rw [show 697 = 28 + 669 by decide, pluckerChunk_add, Nat.zero_add, hPK_m323_439_143_143_67_7_1]
  rw [show 669 = 28 + 641 by decide, pluckerChunk_add, Nat.zero_add, hPK_m323_439_143_143_67_7_2]
  rw [show 641 = 28 + 613 by decide, pluckerChunk_add, Nat.zero_add, hPK_m323_439_143_143_67_7_3]
  rw [show 613 = 28 + 585 by decide, pluckerChunk_add, Nat.zero_add, hPK_m323_439_143_143_67_7_4]
  rw [show 585 = 28 + 557 by decide, pluckerChunk_add, Nat.zero_add, hPK_m323_439_143_143_67_7_5]
  rw [show 557 = 28 + 529 by decide, pluckerChunk_add, Nat.zero_add, hPK_m323_439_143_143_67_7_6]
  rw [show 529 = 28 + 501 by decide, pluckerChunk_add, Nat.zero_add, hPK_m323_439_143_143_67_7_7]
  rw [show 501 = 28 + 473 by decide, pluckerChunk_add, Nat.zero_add, hPK_m323_439_143_143_67_7_8]
  rw [show 473 = 28 + 445 by decide, pluckerChunk_add, Nat.zero_add, hPK_m323_439_143_143_67_7_9]
  rw [show 445 = 28 + 417 by decide, pluckerChunk_add, Nat.zero_add, hPK_m323_439_143_143_67_7_10]
  rw [show 417 = 28 + 389 by decide, pluckerChunk_add, Nat.zero_add, hPK_m323_439_143_143_67_7_11]
  rw [show 389 = 28 + 361 by decide, pluckerChunk_add, Nat.zero_add, hPK_m323_439_143_143_67_7_12]
  rw [show 361 = 28 + 333 by decide, pluckerChunk_add, Nat.zero_add, hPK_m323_439_143_143_67_7_13]
  rw [show 333 = 28 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_m323_439_143_143_67_7_14]
  rw [show 305 = 28 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_m323_439_143_143_67_7_15]
  rw [show 277 = 28 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_m323_439_143_143_67_7_16]
  rw [show 249 = 28 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_m323_439_143_143_67_7_17]
  rw [show 221 = 28 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_m323_439_143_143_67_7_18]
  rw [show 193 = 28 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_m323_439_143_143_67_7_19]
  rw [show 165 = 28 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_m323_439_143_143_67_7_20]
  rw [show 137 = 28 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_m323_439_143_143_67_7_21]
  rw [show 109 = 28 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_m323_439_143_143_67_7_22]
  rw [show 81 = 28 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_m323_439_143_143_67_7_23]
  rw [show 53 = 28 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_m323_439_143_143_67_7_24]
  exact hPK_m323_439_143_143_67_7_25

private def cML_m168_229_73_73_34_81 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 839, 872, 904, 935, 965, 994, 1022, 1049, 1075, 1100, 1124, 1147, 1169, 1190, 1210, 1229, 1247, 1264, 1280, 1295, 1309, 1322, 1334, 1345, 1355, 1364, 1372, 1379, 1385, 1390, 1394, 1397, 1399]
private def rIL_m168_229_73_73_34_81 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1141, 1200, 1261, 1323, 1387]
private theorem hMF_m168_229_73_73_34_81 : cFastB 73 73 34 302 73 73 = 1400 := by decide +kernel
private theorem hsB_m168_229_73_73_34_81 : Nat.sqrt 1400 = 37 := by decide +kernel
private theorem hML_m168_229_73_73_34_81 : buildCMid 73 73 34 302 (nmin (229 + 1) 73) 0 = cML_m168_229_73_73_34_81 := by decide +kernel
private theorem hRL_m168_229_73_73_34_81 : buildRInf 81 1400 200 1 = rIL_m168_229_73_73_34_81 := by decide +kernel
theorem hTS_m168_229_73_73_34_81 : triStatsFast 229 73 73 34 = (270900, 35797300, 12782210) := by decide +kernel
private theorem hTR_m168_229_73_73_34_81_0 : triRankChunk 168 73 73 34 80 150 0 = 919315 := by decide +kernel
private theorem hTR_m168_229_73_73_34_81_1 : triRankChunk 168 73 73 34 80 70 919315 = 7609330 := by decide +kernel
private theorem hTR_m168_229_73_73_34_81_2 : triRankChunk 168 73 73 34 70 0 7609330 = 13180205 := by decide +kernel
theorem hTR_m168_229_73_73_34_81 : triRankFastB 168 229 73 73 34 = 13180205 := by
  apply triRankFastB_of_chunk
  rw [show 229 + 1 = 80 + 150 by decide, triRankChunk_add, Nat.zero_add, hTR_m168_229_73_73_34_81_0]
  rw [show 150 = 80 + 70 by decide, triRankChunk_add, Nat.zero_add, hTR_m168_229_73_73_34_81_1]
  exact hTR_m168_229_73_73_34_81_2
private theorem hPK_m168_229_73_73_34_81_0 : pluckerChunk 229 73 73 34 302 81 37 cML_m168_229_73_73_34_81 rIL_m168_229_73_73_34_81 1400 40 335 0 0 = (776251, 65999687) := by decide +kernel
private theorem hPK_m168_229_73_73_34_81_1 : pluckerChunk 229 73 73 34 302 81 37 cML_m168_229_73_73_34_81 rIL_m168_229_73_73_34_81 1400 40 295 776251 65999687 = (4956414, 441394659) := by decide +kernel
private theorem hPK_m168_229_73_73_34_81_2 : pluckerChunk 229 73 73 34 302 81 37 cML_m168_229_73_73_34_81 rIL_m168_229_73_73_34_81 1400 40 255 4956414 441394659 = (9257201, 939509106) := by decide +kernel
private theorem hPK_m168_229_73_73_34_81_3 : pluckerChunk 229 73 73 34 302 81 37 cML_m168_229_73_73_34_81 rIL_m168_229_73_73_34_81 1400 40 215 9257201 939509106 = (11319257, 1258840369) := by decide +kernel
private theorem hPK_m168_229_73_73_34_81_4 : pluckerChunk 229 73 73 34 302 81 37 cML_m168_229_73_73_34_81 rIL_m168_229_73_73_34_81 1400 40 175 11319257 1258840369 = (11588025, 1309974020) := by decide +kernel
private theorem hPK_m168_229_73_73_34_81_5 : pluckerChunk 229 73 73 34 302 81 37 cML_m168_229_73_73_34_81 rIL_m168_229_73_73_34_81 1400 40 135 11588025 1309974020 = (11588025, 1309974020) := by decide +kernel
private theorem hPK_m168_229_73_73_34_81_6 : pluckerChunk 229 73 73 34 302 81 37 cML_m168_229_73_73_34_81 rIL_m168_229_73_73_34_81 1400 40 95 11588025 1309974020 = (11588025, 1309974020) := by decide +kernel
private theorem hPK_m168_229_73_73_34_81_7 : pluckerChunk 229 73 73 34 302 81 37 cML_m168_229_73_73_34_81 rIL_m168_229_73_73_34_81 1400 40 55 11588025 1309974020 = (11588025, 1309974020) := by decide +kernel
private theorem hPK_m168_229_73_73_34_81_8 : pluckerChunk 229 73 73 34 302 81 37 cML_m168_229_73_73_34_81 rIL_m168_229_73_73_34_81 1400 40 15 11588025 1309974020 = (11588025, 1309974020) := by decide +kernel
private theorem hPK_m168_229_73_73_34_81_9 : pluckerChunk 229 73 73 34 302 81 37 cML_m168_229_73_73_34_81 rIL_m168_229_73_73_34_81 1400 15 0 11588025 1309974020 = (11588025, 1309974020) := by decide +kernel
theorem hPK_m168_229_73_73_34_81 : pluckerUGFast 229 73 73 34 302 81 = (11588025, 1309974020) := by
  apply pluckerUGFast_of_chunk hMF_m168_229_73_73_34_81 hsB_m168_229_73_73_34_81 hML_m168_229_73_73_34_81 hRL_m168_229_73_73_34_81
  rw [show 73 + 302 = 40 + 335 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_229_73_73_34_81_0]
  rw [show 335 = 40 + 295 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_229_73_73_34_81_1]
  rw [show 295 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_229_73_73_34_81_2]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_229_73_73_34_81_3]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_229_73_73_34_81_4]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_229_73_73_34_81_5]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_229_73_73_34_81_6]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_229_73_73_34_81_7]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_229_73_73_34_81_8]
  exact hPK_m168_229_73_73_34_81_9

private def cML_m163_222_71_71_32_53 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 726, 759, 792, 824, 855, 885, 914, 942, 969, 995, 1020, 1044, 1067, 1089, 1110, 1130, 1149, 1167, 1184, 1200, 1215, 1229, 1242, 1254, 1265, 1275, 1284, 1292, 1299, 1305, 1310, 1314, 1317, 1319]
private def rIL_m163_222_71_71_32_53 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1141, 1200, 1261]
private theorem hMF_m163_222_71_71_32_53 : cFastB 71 71 32 293 71 71 = 1320 := by decide +kernel
private theorem hsB_m163_222_71_71_32_53 : Nat.sqrt 1320 = 36 := by decide +kernel
private theorem hML_m163_222_71_71_32_53 : buildCMid 71 71 32 293 (nmin (222 + 1) 71) 0 = cML_m163_222_71_71_32_53 := by decide +kernel
private theorem hRL_m163_222_71_71_32_53 : buildRInf 53 1320 200 1 = rIL_m163_222_71_71_32_53 := by decide +kernel
theorem hTS_m163_222_71_71_32_53 : triStatsFast 222 71 71 32 = (247500, 31717840, 11328680) := by decide +kernel
private theorem hTR_m163_222_71_71_32_53_0 : triRankChunk 163 71 71 32 80 143 0 = 904742 := by decide +kernel
private theorem hTR_m163_222_71_71_32_53_1 : triRankChunk 163 71 71 32 80 63 904742 = 7385529 := by decide +kernel
private theorem hTR_m163_222_71_71_32_53_2 : triRankChunk 163 71 71 32 63 0 7385529 = 11692379 := by decide +kernel
theorem hTR_m163_222_71_71_32_53 : triRankFastB 163 222 71 71 32 = 11692379 := by
  apply triRankFastB_of_chunk
  rw [show 222 + 1 = 80 + 143 by decide, triRankChunk_add, Nat.zero_add, hTR_m163_222_71_71_32_53_0]
  rw [show 143 = 80 + 63 by decide, triRankChunk_add, Nat.zero_add, hTR_m163_222_71_71_32_53_1]
  exact hTR_m163_222_71_71_32_53_2
private theorem hPK_m163_222_71_71_32_53_0 : pluckerChunk 222 71 71 32 293 53 36 cML_m163_222_71_71_32_53 rIL_m163_222_71_71_32_53 1320 40 324 0 0 = (901201, 51383428) := by decide +kernel
private theorem hPK_m163_222_71_71_32_53_1 : pluckerChunk 222 71 71 32 293 53 36 cML_m163_222_71_71_32_53 rIL_m163_222_71_71_32_53 1320 40 284 901201 51383428 = (5798180, 355890609) := by decide +kernel
private theorem hPK_m163_222_71_71_32_53_2 : pluckerChunk 222 71 71 32 293 53 36 cML_m163_222_71_71_32_53 rIL_m163_222_71_71_32_53 1320 40 244 5798180 355890609 = (10917740, 815700569) := by decide +kernel
private theorem hPK_m163_222_71_71_32_53_3 : pluckerChunk 222 71 71 32 293 53 36 cML_m163_222_71_71_32_53 rIL_m163_222_71_71_32_53 1320 40 204 10917740 815700569 = (13925300, 1204595329) := by decide +kernel
private theorem hPK_m163_222_71_71_32_53_4 : pluckerChunk 222 71 71 32 293 53 36 cML_m163_222_71_71_32_53 rIL_m163_222_71_71_32_53 1320 40 164 13925300 1204595329 = (14878580, 1363748036) := by decide +kernel
private theorem hPK_m163_222_71_71_32_53_5 : pluckerChunk 222 71 71 32 293 53 36 cML_m163_222_71_71_32_53 rIL_m163_222_71_71_32_53 1320 40 124 14878580 1363748036 = (14891360, 1366359209) := by decide +kernel
private theorem hPK_m163_222_71_71_32_53_6 : pluckerChunk 222 71 71 32 293 53 36 cML_m163_222_71_71_32_53 rIL_m163_222_71_71_32_53 1320 40 84 14891360 1366359209 = (14891360, 1366359209) := by decide +kernel
private theorem hPK_m163_222_71_71_32_53_7 : pluckerChunk 222 71 71 32 293 53 36 cML_m163_222_71_71_32_53 rIL_m163_222_71_71_32_53 1320 40 44 14891360 1366359209 = (14891360, 1366359209) := by decide +kernel
private theorem hPK_m163_222_71_71_32_53_8 : pluckerChunk 222 71 71 32 293 53 36 cML_m163_222_71_71_32_53 rIL_m163_222_71_71_32_53 1320 40 4 14891360 1366359209 = (14891360, 1366359209) := by decide +kernel
private theorem hPK_m163_222_71_71_32_53_9 : pluckerChunk 222 71 71 32 293 53 36 cML_m163_222_71_71_32_53 rIL_m163_222_71_71_32_53 1320 4 0 14891360 1366359209 = (14891360, 1366359209) := by decide +kernel
theorem hPK_m163_222_71_71_32_53 : pluckerUGFast 222 71 71 32 293 53 = (14891360, 1366359209) := by
  apply pluckerUGFast_of_chunk hMF_m163_222_71_71_32_53 hsB_m163_222_71_71_32_53 hML_m163_222_71_71_32_53 hRL_m163_222_71_71_32_53
  rw [show 71 + 293 = 40 + 324 by decide, pluckerChunk_add, Nat.zero_add, hPK_m163_222_71_71_32_53_0]
  rw [show 324 = 40 + 284 by decide, pluckerChunk_add, Nat.zero_add, hPK_m163_222_71_71_32_53_1]
  rw [show 284 = 40 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_m163_222_71_71_32_53_2]
  rw [show 244 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_m163_222_71_71_32_53_3]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_m163_222_71_71_32_53_4]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_m163_222_71_71_32_53_5]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_m163_222_71_71_32_53_6]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_m163_222_71_71_32_53_7]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_m163_222_71_71_32_53_8]
  exact hPK_m163_222_71_71_32_53_9

private def cML_m154_210_67_67_30_50 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 682, 713, 743, 772, 800, 827, 853, 878, 902, 925, 947, 968, 988, 1007, 1025, 1042, 1058, 1073, 1087, 1100, 1112, 1123, 1133, 1142, 1150, 1157, 1163, 1168, 1172, 1175, 1177]
private def rIL_m154_210_67_67_30_50 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1141]
private theorem hMF_m154_210_67_67_30_50 : cFastB 67 67 30 277 67 67 = 1178 := by decide +kernel
private theorem hsB_m154_210_67_67_30_50 : Nat.sqrt 1178 = 34 := by decide +kernel
private theorem hML_m154_210_67_67_30_50 : buildCMid 67 67 30 277 (nmin (210 + 1) 67) 0 = cML_m154_210_67_67_30_50 := by decide +kernel
private theorem hRL_m154_210_67_67_30_50 : buildRInf 50 1178 200 1 = rIL_m154_210_67_67_30_50 := by decide +kernel
theorem hTS_m154_210_67_67_30_50 : triStatsFast 210 67 67 30 = (209095, 25339369, 9024813) := by decide +kernel
private theorem hTR_m154_210_67_67_30_50_0 : triRankChunk 154 67 67 30 80 131 0 = 849300 := by decide +kernel
private theorem hTR_m154_210_67_67_30_50_1 : triRankChunk 154 67 67 30 80 51 849300 = 6811444 := by decide +kernel
private theorem hTR_m154_210_67_67_30_50_2 : triRankChunk 154 67 67 30 51 0 6811444 = 9324413 := by decide +kernel
theorem hTR_m154_210_67_67_30_50 : triRankFastB 154 210 67 67 30 = 9324413 := by
  apply triRankFastB_of_chunk
  rw [show 210 + 1 = 80 + 131 by decide, triRankChunk_add, Nat.zero_add, hTR_m154_210_67_67_30_50_0]
  rw [show 131 = 80 + 51 by decide, triRankChunk_add, Nat.zero_add, hTR_m154_210_67_67_30_50_1]
  exact hTR_m154_210_67_67_30_50_2
private theorem hPK_m154_210_67_67_30_50_0 : pluckerChunk 210 67 67 30 277 50 34 cML_m154_210_67_67_30_50 rIL_m154_210_67_67_30_50 1178 40 304 0 0 = (847651, 45789574) := by decide +kernel
private theorem hPK_m154_210_67_67_30_50_1 : pluckerChunk 210 67 67 30 277 50 34 cML_m154_210_67_67_30_50 rIL_m154_210_67_67_30_50 1178 40 264 847651 45789574 = (5210155, 308458033) := by decide +kernel
private theorem hPK_m154_210_67_67_30_50_2 : pluckerChunk 210 67 67 30 277 50 34 cML_m154_210_67_67_30_50 rIL_m154_210_67_67_30_50 1178 40 224 5210155 308458033 = (9282195, 675718853) := by decide +kernel
private theorem hPK_m154_210_67_67_30_50_3 : pluckerChunk 210 67 67 30 277 50 34 cML_m154_210_67_67_30_50 rIL_m154_210_67_67_30_50 1178 40 184 9282195 675718853 = (11469435, 958798621) := by decide +kernel
private theorem hPK_m154_210_67_67_30_50_4 : pluckerChunk 210 67 67 30 277 50 34 cML_m154_210_67_67_30_50 rIL_m154_210_67_67_30_50 1178 40 144 11469435 958798621 = (11931875, 1035223060) := by decide +kernel
private theorem hPK_m154_210_67_67_30_50_5 : pluckerChunk 210 67 67 30 277 50 34 cML_m154_210_67_67_30_50 rIL_m154_210_67_67_30_50 1178 40 104 11931875 1035223060 = (11931875, 1035223060) := by decide +kernel
private theorem hPK_m154_210_67_67_30_50_6 : pluckerChunk 210 67 67 30 277 50 34 cML_m154_210_67_67_30_50 rIL_m154_210_67_67_30_50 1178 40 64 11931875 1035223060 = (11931875, 1035223060) := by decide +kernel
private theorem hPK_m154_210_67_67_30_50_7 : pluckerChunk 210 67 67 30 277 50 34 cML_m154_210_67_67_30_50 rIL_m154_210_67_67_30_50 1178 40 24 11931875 1035223060 = (11931875, 1035223060) := by decide +kernel
private theorem hPK_m154_210_67_67_30_50_8 : pluckerChunk 210 67 67 30 277 50 34 cML_m154_210_67_67_30_50 rIL_m154_210_67_67_30_50 1178 24 0 11931875 1035223060 = (11931875, 1035223060) := by decide +kernel
theorem hPK_m154_210_67_67_30_50 : pluckerUGFast 210 67 67 30 277 50 = (11931875, 1035223060) := by
  apply pluckerUGFast_of_chunk hMF_m154_210_67_67_30_50 hsB_m154_210_67_67_30_50 hML_m154_210_67_67_30_50 hRL_m154_210_67_67_30_50
  rw [show 67 + 277 = 40 + 304 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_210_67_67_30_50_0]
  rw [show 304 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_210_67_67_30_50_1]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_210_67_67_30_50_2]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_210_67_67_30_50_3]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_210_67_67_30_50_4]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_210_67_67_30_50_5]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_210_67_67_30_50_6]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_m154_210_67_67_30_50_7]
  exact hPK_m154_210_67_67_30_50_8

private def cML_m148_202_63_63_28_14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 666, 693, 719, 744, 768, 791, 813, 834, 854, 873, 891, 908, 924, 939, 953, 966, 978, 989, 999, 1008, 1016, 1023, 1029, 1034, 1038, 1041, 1043]
private def rIL_m148_202_63_63_28_14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741, 774, 807, 841, 875, 910, 945, 981, 1017]
private theorem hMF_m148_202_63_63_28_14 : cFastB 63 63 28 265 63 63 = 1044 := by decide +kernel
private theorem hsB_m148_202_63_63_28_14 : Nat.sqrt 1044 = 32 := by decide +kernel
private theorem hML_m148_202_63_63_28_14 : buildCMid 63 63 28 265 (nmin (202 + 1) 63) 0 = cML_m148_202_63_63_28_14 := by decide +kernel
private theorem hRL_m148_202_63_63_28_14 : buildRInf 14 1044 200 1 = rIL_m148_202_63_63_28_14 := by decide +kernel
theorem hTS_m148_202_63_63_28_14 : triStatsFast 202 63 63 28 = (179046, 20810748, 7264558) := by decide +kernel
private theorem hTR_m148_202_63_63_28_14_0 : triRankChunk 148 63 63 28 80 123 0 = 764371 := by decide +kernel
private theorem hTR_m148_202_63_63_28_14_1 : triRankChunk 148 63 63 28 80 43 764371 = 6114096 := by decide +kernel
private theorem hTR_m148_202_63_63_28_14_2 : triRankChunk 148 63 63 28 43 0 6114096 = 7697021 := by decide +kernel
theorem hTR_m148_202_63_63_28_14 : triRankFastB 148 202 63 63 28 = 7697021 := by
  apply triRankFastB_of_chunk
  rw [show 202 + 1 = 80 + 123 by decide, triRankChunk_add, Nat.zero_add, hTR_m148_202_63_63_28_14_0]
  rw [show 123 = 80 + 43 by decide, triRankChunk_add, Nat.zero_add, hTR_m148_202_63_63_28_14_1]
  exact hTR_m148_202_63_63_28_14_2
private theorem hPK_m148_202_63_63_28_14_0 : pluckerChunk 202 63 63 28 265 14 32 cML_m148_202_63_63_28_14 rIL_m148_202_63_63_28_14 1044 40 288 0 0 = (1014251, 18268430) := by decide +kernel
private theorem hPK_m148_202_63_63_28_14_1 : pluckerChunk 202 63 63 28 265 14 32 cML_m148_202_63_63_28_14 rIL_m148_202_63_63_28_14 1044 40 248 1014251 18268430 = (6107618, 144289020) := by decide +kernel
private theorem hPK_m148_202_63_63_28_14_2 : pluckerChunk 202 63 63 28 265 14 32 cML_m148_202_63_63_28_14 rIL_m148_202_63_63_28_14 1044 40 208 6107618 144289020 = (10938106, 409595696) := by decide +kernel
private theorem hPK_m148_202_63_63_28_14_3 : pluckerChunk 202 63 63 28 265 14 32 cML_m148_202_63_63_28_14 rIL_m148_202_63_63_28_14 1044 40 168 10938106 409595696 = (14099386, 708018656) := by decide +kernel
private theorem hPK_m148_202_63_63_28_14_4 : pluckerChunk 202 63 63 28 265 14 32 cML_m148_202_63_63_28_14 rIL_m148_202_63_63_28_14 1044 40 128 14099386 708018656 = (15591562, 906244964) := by decide +kernel
private theorem hPK_m148_202_63_63_28_14_5 : pluckerChunk 202 63 63 28 265 14 32 cML_m148_202_63_63_28_14 rIL_m148_202_63_63_28_14 1044 40 88 15591562 906244964 = (15783073, 938178826) := by decide +kernel
private theorem hPK_m148_202_63_63_28_14_6 : pluckerChunk 202 63 63 28 265 14 32 cML_m148_202_63_63_28_14 rIL_m148_202_63_63_28_14 1044 40 48 15783073 938178826 = (15783073, 938178826) := by decide +kernel
private theorem hPK_m148_202_63_63_28_14_7 : pluckerChunk 202 63 63 28 265 14 32 cML_m148_202_63_63_28_14 rIL_m148_202_63_63_28_14 1044 40 8 15783073 938178826 = (15783073, 938178826) := by decide +kernel
private theorem hPK_m148_202_63_63_28_14_8 : pluckerChunk 202 63 63 28 265 14 32 cML_m148_202_63_63_28_14 rIL_m148_202_63_63_28_14 1044 8 0 15783073 938178826 = (15783073, 938178826) := by decide +kernel
theorem hPK_m148_202_63_63_28_14 : pluckerUGFast 202 63 63 28 265 14 = (15783073, 938178826) := by
  apply pluckerUGFast_of_chunk hMF_m148_202_63_63_28_14 hsB_m148_202_63_63_28_14 hML_m148_202_63_63_28_14 hRL_m148_202_63_63_28_14
  rw [show 63 + 265 = 40 + 288 by decide, pluckerChunk_add, Nat.zero_add, hPK_m148_202_63_63_28_14_0]
  rw [show 288 = 40 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_m148_202_63_63_28_14_1]
  rw [show 248 = 40 + 208 by decide, pluckerChunk_add, Nat.zero_add, hPK_m148_202_63_63_28_14_2]
  rw [show 208 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_m148_202_63_63_28_14_3]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_m148_202_63_63_28_14_4]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_m148_202_63_63_28_14_5]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_m148_202_63_63_28_14_6]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_m148_202_63_63_28_14_7]
  exact hPK_m148_202_63_63_28_14_8

private def cML_m140_190_60_60_28_13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 579, 606, 632, 657, 681, 704, 726, 747, 767, 786, 804, 821, 837, 852, 866, 879, 891, 902, 912, 921, 929, 936, 942, 947, 951, 954, 956]
private def rIL_m140_190_60_60_28_13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539, 568, 597, 627, 657, 688, 719, 751, 783, 816, 849, 883, 917, 952]
private theorem hMF_m140_190_60_60_28_13 : cFastB 60 60 28 250 60 60 = 957 := by decide +kernel
private theorem hsB_m140_190_60_60_28_13 : Nat.sqrt 957 = 30 := by decide +kernel
private theorem hML_m140_190_60_60_28_13 : buildCMid 60 60 28 250 (nmin (190 + 1) 60) 0 = cML_m140_190_60_60_28_13 := by decide +kernel
private theorem hRL_m140_190_60_60_28_13 : buildRInf 13 957 200 1 = rIL_m140_190_60_60_28_13 := by decide +kernel
theorem hTS_m140_190_60_60_28_13 : triStatsFast 190 60 60 28 = (154077, 16871591, 5971970) := by decide +kernel
private theorem hTR_m140_190_60_60_28_13_0 : triRankChunk 140 60 60 28 80 111 0 = 783291 := by decide +kernel
private theorem hTR_m140_190_60_60_28_13_1 : triRankChunk 140 60 60 28 80 31 783291 = 5661120 := by decide +kernel
private theorem hTR_m140_190_60_60_28_13_2 : triRankChunk 140 60 60 28 31 0 5661120 = 6301759 := by decide +kernel
theorem hTR_m140_190_60_60_28_13 : triRankFastB 140 190 60 60 28 = 6301759 := by
  apply triRankFastB_of_chunk
  rw [show 190 + 1 = 80 + 111 by decide, triRankChunk_add, Nat.zero_add, hTR_m140_190_60_60_28_13_0]
  rw [show 111 = 80 + 31 by decide, triRankChunk_add, Nat.zero_add, hTR_m140_190_60_60_28_13_1]
  exact hTR_m140_190_60_60_28_13_2
private theorem hPK_m140_190_60_60_28_13_0 : pluckerChunk 190 60 60 28 250 13 30 cML_m140_190_60_60_28_13 rIL_m140_190_60_60_28_13 957 40 270 0 0 = (948801, 16143300) := by decide +kernel
private theorem hPK_m140_190_60_60_28_13_1 : pluckerChunk 190 60 60 28 250 13 30 cML_m140_190_60_60_28_13 rIL_m140_190_60_60_28_13 957 40 230 948801 16143300 = (5449109, 126820363) := by decide +kernel
private theorem hPK_m140_190_60_60_28_13_2 : pluckerChunk 190 60 60 28 250 13 30 cML_m140_190_60_60_28_13 rIL_m140_190_60_60_28_13 957 40 190 5449109 126820363 = (9418044, 350100335) := by decide +kernel
private theorem hPK_m140_190_60_60_28_13_3 : pluckerChunk 190 60 60 28 250 13 30 cML_m140_190_60_60_28_13 rIL_m140_190_60_60_28_13 957 40 150 9418044 350100335 = (11856144, 583117855) := by decide +kernel
private theorem hPK_m140_190_60_60_28_13_4 : pluckerChunk 190 60 60 28 250 13 30 cML_m140_190_60_60_28_13 rIL_m140_190_60_60_28_13 957 40 110 11856144 583117855 = (12780204, 705984439) := by decide +kernel
private theorem hPK_m140_190_60_60_28_13_5 : pluckerChunk 190 60 60 28 250 13 30 cML_m140_190_60_60_28_13 rIL_m140_190_60_60_28_13 957 40 70 12780204 705984439 = (12824504, 713340364) := by decide +kernel
private theorem hPK_m140_190_60_60_28_13_6 : pluckerChunk 190 60 60 28 250 13 30 cML_m140_190_60_60_28_13 rIL_m140_190_60_60_28_13 957 40 30 12824504 713340364 = (12824504, 713340364) := by decide +kernel
private theorem hPK_m140_190_60_60_28_13_7 : pluckerChunk 190 60 60 28 250 13 30 cML_m140_190_60_60_28_13 rIL_m140_190_60_60_28_13 957 30 0 12824504 713340364 = (12824504, 713340364) := by decide +kernel
theorem hPK_m140_190_60_60_28_13 : pluckerUGFast 190 60 60 28 250 13 = (12824504, 713340364) := by
  apply pluckerUGFast_of_chunk hMF_m140_190_60_60_28_13 hsB_m140_190_60_60_28_13 hML_m140_190_60_60_28_13 hRL_m140_190_60_60_28_13
  rw [show 60 + 250 = 40 + 270 by decide, pluckerChunk_add, Nat.zero_add, hPK_m140_190_60_60_28_13_0]
  rw [show 270 = 40 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_m140_190_60_60_28_13_1]
  rw [show 230 = 40 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_m140_190_60_60_28_13_2]
  rw [show 190 = 40 + 150 by decide, pluckerChunk_add, Nat.zero_add, hPK_m140_190_60_60_28_13_3]
  rw [show 150 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_m140_190_60_60_28_13_4]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_m140_190_60_60_28_13_5]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_m140_190_60_60_28_13_6]
  exact hPK_m140_190_60_60_28_13_7

private def cML_m135_184_58_58_27_27 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_m135_184_58_58_27_27 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 630, 672, 715, 758, 802, 846, 891]
private theorem hMF_m135_184_58_58_27_27 : cFastB 58 58 27 242 58 58 = 896 := by decide +kernel
private theorem hsB_m135_184_58_58_27_27 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem hML_m135_184_58_58_27_27 : buildCMid 58 58 27 242 (nmin (184 + 1) 58) 0 = cML_m135_184_58_58_27_27 := by decide +kernel
private theorem hRL_m135_184_58_58_27_27 : buildRInf 27 896 200 1 = rIL_m135_184_58_58_27_27 := by decide +kernel
theorem hTS_m135_184_58_58_27_27 : triStatsFast 184 58 58 27 = (139776, 14818720, 5235608) := by decide +kernel
private theorem hTR_m135_184_58_58_27_27_0 : triRankChunk 135 58 58 27 80 105 0 = 741509 := by decide +kernel
private theorem hTR_m135_184_58_58_27_27_1 : triRankChunk 135 58 58 27 80 25 741509 = 5141724 := by decide +kernel
private theorem hTR_m135_184_58_58_27_27_2 : triRankChunk 135 58 58 27 25 0 5141724 = 5483949 := by decide +kernel
theorem hTR_m135_184_58_58_27_27 : triRankFastB 135 184 58 58 27 = 5483949 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 80 + 105 by decide, triRankChunk_add, Nat.zero_add, hTR_m135_184_58_58_27_27_0]
  rw [show 105 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_m135_184_58_58_27_27_1]
  exact hTR_m135_184_58_58_27_27_2
private theorem hPK_m135_184_58_58_27_27_0 : pluckerChunk 184 58 58 27 242 27 29 cML_m135_184_58_58_27_27 rIL_m135_184_58_58_27_27 896 40 260 0 0 = (829801, 25740734) := by decide +kernel
private theorem hPK_m135_184_58_58_27_27_1 : pluckerChunk 184 58 58 27 242 27 29 cML_m135_184_58_58_27_27 rIL_m135_184_58_58_27_27 896 40 220 829801 25740734 = (4492392, 173280472) := by decide +kernel
private theorem hPK_m135_184_58_58_27_27_2 : pluckerChunk 184 58 58 27 242 27 29 cML_m135_184_58_58_27_27 rIL_m135_184_58_58_27_27 896 40 180 4492392 173280472 = (7363472, 387871872) := by decide +kernel
private theorem hPK_m135_184_58_58_27_27_3 : pluckerChunk 184 58 58 27 242 27 29 cML_m135_184_58_58_27_27 rIL_m135_184_58_58_27_27 896 40 140 7363472 387871872 = (8800957, 551163960) := by decide +kernel
private theorem hPK_m135_184_58_58_27_27_4 : pluckerChunk 184 58 58 27 242 27 29 cML_m135_184_58_58_27_27 rIL_m135_184_58_58_27_27 896 40 100 8800957 551163960 = (9012407, 582385097) := by decide +kernel
private theorem hPK_m135_184_58_58_27_27_5 : pluckerChunk 184 58 58 27 242 27 29 cML_m135_184_58_58_27_27 rIL_m135_184_58_58_27_27 896 40 60 9012407 582385097 = (9012407, 582385097) := by decide +kernel
private theorem hPK_m135_184_58_58_27_27_6 : pluckerChunk 184 58 58 27 242 27 29 cML_m135_184_58_58_27_27 rIL_m135_184_58_58_27_27 896 40 20 9012407 582385097 = (9012407, 582385097) := by decide +kernel
private theorem hPK_m135_184_58_58_27_27_7 : pluckerChunk 184 58 58 27 242 27 29 cML_m135_184_58_58_27_27 rIL_m135_184_58_58_27_27 896 20 0 9012407 582385097 = (9012407, 582385097) := by decide +kernel
theorem hPK_m135_184_58_58_27_27 : pluckerUGFast 184 58 58 27 242 27 = (9012407, 582385097) := by
  apply pluckerUGFast_of_chunk hMF_m135_184_58_58_27_27 hsB_m135_184_58_58_27_27 hML_m135_184_58_58_27_27 hRL_m135_184_58_58_27_27
  rw [show 58 + 242 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_58_58_27_27_0]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_58_58_27_27_1]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_58_58_27_27_2]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_58_58_27_27_3]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_58_58_27_27_4]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_58_58_27_27_5]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_58_58_27_27_6]
  exact hPK_m135_184_58_58_27_27_7

private def cML_m134_183_55_55_22_22 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 506, 529, 551, 572, 592, 611, 629, 646, 662, 677, 691, 704, 716, 727, 737, 746, 754, 761, 767, 772, 776, 779, 781]
private def rIL_m134_183_55_55_22_22 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723, 762]
private theorem hMF_m134_183_55_55_22_22 : cFastB 55 55 22 238 55 55 = 782 := by decide +kernel
private theorem hsB_m134_183_55_55_22_22 : Nat.sqrt 782 = 27 := by decide +kernel
private theorem hML_m134_183_55_55_22_22 : buildCMid 55 55 22 238 (nmin (183 + 1) 55) 0 = cML_m134_183_55_55_22_22 := by decide +kernel
private theorem hRL_m134_183_55_55_22_22 : buildRInf 22 782 200 1 = rIL_m134_183_55_55_22_22 := by decide +kernel
theorem hTS_m134_183_55_55_22_22 : triStatsFast 183 55 55 22 = (122383, 12825973, 4285314) := by decide +kernel
private theorem hTR_m134_183_55_55_22_22_0 : triRankChunk 134 55 55 22 80 104 0 = 621697 := by decide +kernel
private theorem hTR_m134_183_55_55_22_22_1 : triRankChunk 134 55 55 22 80 24 621697 = 4492712 := by decide +kernel
private theorem hTR_m134_183_55_55_22_22_2 : triRankChunk 134 55 55 22 24 0 4492712 = 4796151 := by decide +kernel
theorem hTR_m134_183_55_55_22_22 : triRankFastB 134 183 55 55 22 = 4796151 := by
  apply triRankFastB_of_chunk
  rw [show 183 + 1 = 80 + 104 by decide, triRankChunk_add, Nat.zero_add, hTR_m134_183_55_55_22_22_0]
  rw [show 104 = 80 + 24 by decide, triRankChunk_add, Nat.zero_add, hTR_m134_183_55_55_22_22_1]
  exact hTR_m134_183_55_55_22_22_2
private theorem hPK_m134_183_55_55_22_22_0 : pluckerChunk 183 55 55 22 238 22 27 cML_m134_183_55_55_22_22 rIL_m134_183_55_55_22_22 782 40 253 0 0 = (853601, 22209885) := by decide +kernel
private theorem hPK_m134_183_55_55_22_22_1 : pluckerChunk 183 55 55 22 238 22 27 cML_m134_183_55_55_22_22 rIL_m134_183_55_55_22_22 782 40 213 853601 22209885 = (4291310, 148527127) := by decide +kernel
private theorem hPK_m134_183_55_55_22_22_2 : pluckerChunk 183 55 55 22 238 22 27 cML_m134_183_55_55_22_22 rIL_m134_183_55_55_22_22 782 40 173 4291310 148527127 = (6880030, 336470147) := by decide +kernel
private theorem hPK_m134_183_55_55_22_22_3 : pluckerChunk 183 55 55 22 238 22 27 cML_m134_183_55_55_22_22 rIL_m134_183_55_55_22_22 782 40 133 6880030 336470147 = (8217550, 485649911) := by decide +kernel
private theorem hPK_m134_183_55_55_22_22_4 : pluckerChunk 183 55 55 22 238 22 27 cML_m134_183_55_55_22_22 rIL_m134_183_55_55_22_22 782 40 93 8217550 485649911 = (8444311, 518695821) := by decide +kernel
private theorem hPK_m134_183_55_55_22_22_5 : pluckerChunk 183 55 55 22 238 22 27 cML_m134_183_55_55_22_22 rIL_m134_183_55_55_22_22 782 40 53 8444311 518695821 = (8444311, 518695821) := by decide +kernel
private theorem hPK_m134_183_55_55_22_22_6 : pluckerChunk 183 55 55 22 238 22 27 cML_m134_183_55_55_22_22 rIL_m134_183_55_55_22_22 782 40 13 8444311 518695821 = (8444311, 518695821) := by decide +kernel
private theorem hPK_m134_183_55_55_22_22_7 : pluckerChunk 183 55 55 22 238 22 27 cML_m134_183_55_55_22_22 rIL_m134_183_55_55_22_22 782 13 0 8444311 518695821 = (8444311, 518695821) := by decide +kernel
theorem hPK_m134_183_55_55_22_22 : pluckerUGFast 183 55 55 22 238 22 = (8444311, 518695821) := by
  apply pluckerUGFast_of_chunk hMF_m134_183_55_55_22_22 hsB_m134_183_55_55_22_22 hML_m134_183_55_55_22_22 hRL_m134_183_55_55_22_22
  rw [show 55 + 238 = 40 + 253 by decide, pluckerChunk_add, Nat.zero_add, hPK_m134_183_55_55_22_22_0]
  rw [show 253 = 40 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_m134_183_55_55_22_22_1]
  rw [show 213 = 40 + 173 by decide, pluckerChunk_add, Nat.zero_add, hPK_m134_183_55_55_22_22_2]
  rw [show 173 = 40 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_m134_183_55_55_22_22_3]
  rw [show 133 = 40 + 93 by decide, pluckerChunk_add, Nat.zero_add, hPK_m134_183_55_55_22_22_4]
  rw [show 93 = 40 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_m134_183_55_55_22_22_5]
  rw [show 53 = 40 + 13 by decide, pluckerChunk_add, Nat.zero_add, hPK_m134_183_55_55_22_22_6]
  exact hPK_m134_183_55_55_22_22_7

private def cML_m128_175_53_53_22_23 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 483, 505, 526, 546, 565, 583, 600, 616, 631, 645, 658, 670, 681, 691, 700, 708, 715, 721, 726, 730, 733, 735]
private def rIL_m128_175_53_53_22_23 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693, 732]
private theorem hMF_m128_175_53_53_22_23 : cFastB 53 53 22 228 53 53 = 736 := by decide +kernel
private theorem hsB_m128_175_53_53_22_23 : Nat.sqrt 736 = 27 := by decide +kernel
private theorem hML_m128_175_53_53_22_23 : buildCMid 53 53 22 228 (nmin (175 + 1) 53) 0 = cML_m128_175_53_53_22_23 := by decide +kernel
private theorem hRL_m128_175_53_53_22_23 : buildRInf 23 736 200 1 = rIL_m128_175_53_53_22_23 := by decide +kernel
theorem hTS_m128_175_53_53_22_23 : triStatsFast 175 53 53 22 = (110032, 11038160, 3728484) := by decide +kernel
private theorem hTR_m128_175_53_53_22_23_0 : triRankChunk 128 53 53 22 80 96 0 = 616803 := by decide +kernel
private theorem hTR_m128_175_53_53_22_23_1 : triRankChunk 128 53 53 22 80 16 616803 = 4012585 := by decide +kernel
private theorem hTR_m128_175_53_53_22_23_2 : triRankChunk 128 53 53 22 16 0 4012585 = 4107853 := by decide +kernel
theorem hTR_m128_175_53_53_22_23 : triRankFastB 128 175 53 53 22 = 4107853 := by
  apply triRankFastB_of_chunk
  rw [show 175 + 1 = 80 + 96 by decide, triRankChunk_add, Nat.zero_add, hTR_m128_175_53_53_22_23_0]
  rw [show 96 = 80 + 16 by decide, triRankChunk_add, Nat.zero_add, hTR_m128_175_53_53_22_23_1]
  exact hTR_m128_175_53_53_22_23_2
private theorem hPK_m128_175_53_53_22_23_0 : pluckerChunk 175 53 53 22 228 23 27 cML_m128_175_53_53_22_23 rIL_m128_175_53_53_22_23 736 40 241 0 0 = (800051, 21619085) := by decide +kernel
private theorem hPK_m128_175_53_53_22_23_1 : pluckerChunk 175 53 53 22 228 23 27 cML_m128_175_53_53_22_23 rIL_m128_175_53_53_22_23 736 40 201 800051 21619085 = (3842241, 139157143) := by decide +kernel
private theorem hPK_m128_175_53_53_22_23_2 : pluckerChunk 175 53 53 22 228 23 27 cML_m128_175_53_53_22_23 rIL_m128_175_53_53_22_23 736 40 161 3842241 139157143 = (5991361, 300708903) := by decide +kernel
private theorem hPK_m128_175_53_53_22_23_3 : pluckerChunk 175 53 53 22 228 23 27 cML_m128_175_53_53_22_23 rIL_m128_175_53_53_22_23 736 40 121 5991361 300708903 = (6963137, 411063947) := by decide +kernel
private theorem hPK_m128_175_53_53_22_23_4 : pluckerChunk 175 53 53 22 228 23 27 cML_m128_175_53_53_22_23 rIL_m128_175_53_53_22_23 736 40 81 6963137 411063947 = (7045871, 423194744) := by decide +kernel
private theorem hPK_m128_175_53_53_22_23_5 : pluckerChunk 175 53 53 22 228 23 27 cML_m128_175_53_53_22_23 rIL_m128_175_53_53_22_23 736 40 41 7045871 423194744 = (7045871, 423194744) := by decide +kernel
private theorem hPK_m128_175_53_53_22_23_6 : pluckerChunk 175 53 53 22 228 23 27 cML_m128_175_53_53_22_23 rIL_m128_175_53_53_22_23 736 40 1 7045871 423194744 = (7045871, 423194744) := by decide +kernel
private theorem hPK_m128_175_53_53_22_23_7 : pluckerChunk 175 53 53 22 228 23 27 cML_m128_175_53_53_22_23 rIL_m128_175_53_53_22_23 736 1 0 7045871 423194744 = (7045871, 423194744) := by decide +kernel
theorem hPK_m128_175_53_53_22_23 : pluckerUGFast 175 53 53 22 228 23 = (7045871, 423194744) := by
  apply pluckerUGFast_of_chunk hMF_m128_175_53_53_22_23 hsB_m128_175_53_53_22_23 hML_m128_175_53_53_22_23 hRL_m128_175_53_53_22_23
  rw [show 53 + 228 = 40 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_m128_175_53_53_22_23_0]
  rw [show 241 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_m128_175_53_53_22_23_1]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_m128_175_53_53_22_23_2]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_m128_175_53_53_22_23_3]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_m128_175_53_53_22_23_4]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_m128_175_53_53_22_23_5]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_m128_175_53_53_22_23_6]
  exact hPK_m128_175_53_53_22_23_7

private def cML_m117_159_51_51_24_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 424, 447, 469, 490, 510, 529, 547, 564, 580, 595, 609, 622, 634, 645, 655, 664, 672, 679, 685, 690, 694, 697, 699]
private def rIL_m117_159_51_51_24_5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684]
private theorem hMF_m117_159_51_51_24_5 : cFastB 51 51 24 210 51 51 = 700 := by decide +kernel
private theorem hsB_m117_159_51_51_24_5 : Nat.sqrt 700 = 26 := by decide +kernel
private theorem hML_m117_159_51_51_24_5 : buildCMid 51 51 24 210 (nmin (159 + 1) 51) 0 = cML_m117_159_51_51_24_5 := by decide +kernel
private theorem hRL_m117_159_51_51_24_5 : buildRInf 5 700 200 1 = rIL_m117_159_51_51_24_5 := by decide +kernel
theorem hTS_m117_159_51_51_24_5 : triStatsFast 159 51 51 24 = (94150, 8644300, 3098850) := by decide +kernel
private theorem hTR_m117_159_51_51_24_5_0 : triRankChunk 117 51 51 24 80 80 0 = 695611 := by decide +kernel
private theorem hTR_m117_159_51_51_24_5_1 : triRankChunk 117 51 51 24 80 0 695611 = 3207641 := by decide +kernel
theorem hTR_m117_159_51_51_24_5 : triRankFastB 117 159 51 51 24 = 3207641 := by
  apply triRankFastB_of_chunk
  rw [show 159 + 1 = 80 + 80 by decide, triRankChunk_add, Nat.zero_add, hTR_m117_159_51_51_24_5_0]
  exact hTR_m117_159_51_51_24_5_1
private theorem hPK_m117_159_51_51_24_5_0 : pluckerChunk 159 51 51 24 210 5 26 cML_m117_159_51_51_24_5 rIL_m117_159_51_51_24_5 700 40 221 0 0 = (811951, 7324945) := by decide +kernel
private theorem hPK_m117_159_51_51_24_5_1 : pluckerChunk 159 51 51 24 210 5 26 cML_m117_159_51_51_24_5 rIL_m117_159_51_51_24_5 700 40 181 811951 7324945 = (3882030, 64108190) := by decide +kernel
private theorem hPK_m117_159_51_51_24_5_2 : pluckerChunk 159 51 51 24 210 5 26 cML_m117_159_51_51_24_5 rIL_m117_159_51_51_24_5 700 40 141 3882030 64108190 = (6154062, 181512724) := by decide +kernel
private theorem hPK_m117_159_51_51_24_5_3 : pluckerChunk 159 51 51 24 210 5 26 cML_m117_159_51_51_24_5 rIL_m117_159_51_51_24_5 700 40 101 6154062 181512724 = (7306463, 285249416) := by decide +kernel
private theorem hPK_m117_159_51_51_24_5_4 : pluckerChunk 159 51 51 24 210 5 26 cML_m117_159_51_51_24_5 rIL_m117_159_51_51_24_5 700 40 61 7306463 285249416 = (7506552, 309894341) := by decide +kernel
private theorem hPK_m117_159_51_51_24_5_5 : pluckerChunk 159 51 51 24 210 5 26 cML_m117_159_51_51_24_5 rIL_m117_159_51_51_24_5 700 40 21 7506552 309894341 = (7506552, 309894341) := by decide +kernel
private theorem hPK_m117_159_51_51_24_5_6 : pluckerChunk 159 51 51 24 210 5 26 cML_m117_159_51_51_24_5 rIL_m117_159_51_51_24_5 700 21 0 7506552 309894341 = (7506552, 309894341) := by decide +kernel
theorem hPK_m117_159_51_51_24_5 : pluckerUGFast 159 51 51 24 210 5 = (7506552, 309894341) := by
  apply pluckerUGFast_of_chunk hMF_m117_159_51_51_24_5 hsB_m117_159_51_51_24_5 hML_m117_159_51_51_24_5 hRL_m117_159_51_51_24_5
  rw [show 51 + 210 = 40 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_m117_159_51_51_24_5_0]
  rw [show 221 = 40 + 181 by decide, pluckerChunk_add, Nat.zero_add, hPK_m117_159_51_51_24_5_1]
  rw [show 181 = 40 + 141 by decide, pluckerChunk_add, Nat.zero_add, hPK_m117_159_51_51_24_5_2]
  rw [show 141 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_m117_159_51_51_24_5_3]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_m117_159_51_51_24_5_4]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_m117_159_51_51_24_5_5]
  exact hPK_m117_159_51_51_24_5_6

private def cML_m97_132_42_42_19_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 309, 327, 344, 360, 375, 389, 402, 414, 425, 435, 444, 452, 459, 465, 470, 474, 477, 479]
private def rIL_m97_132_42_42_19_5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461]
private theorem hMF_m97_132_42_42_19_5 : cFastB 42 42 19 174 42 42 = 480 := by decide +kernel
private theorem hsB_m97_132_42_42_19_5 : Nat.sqrt 480 = 21 := by decide +kernel
private theorem hML_m97_132_42_42_19_5 : buildCMid 42 42 19 174 (nmin (132 + 1) 42) 0 = cML_m97_132_42_42_19_5 := by decide +kernel
private theorem hRL_m97_132_42_42_19_5 : buildRInf 5 480 200 1 = rIL_m97_132_42_42_19_5 := by decide +kernel
theorem hTS_m97_132_42_42_19_5 : triStatsFast 132 42 42 19 = (53760, 4093160, 1451760) := by decide +kernel
private theorem hTR_m97_132_42_42_19_5_0 : triRankChunk 97 42 42 19 80 53 0 = 571674 := by decide +kernel
private theorem hTR_m97_132_42_42_19_5_1 : triRankChunk 97 42 42 19 53 0 571674 = 1520434 := by decide +kernel
theorem hTR_m97_132_42_42_19_5 : triRankFastB 97 132 42 42 19 = 1520434 := by
  apply triRankFastB_of_chunk
  rw [show 132 + 1 = 80 + 53 by decide, triRankChunk_add, Nat.zero_add, hTR_m97_132_42_42_19_5_0]
  exact hTR_m97_132_42_42_19_5_1
private theorem hPK_m97_132_42_42_19_5_0 : pluckerChunk 132 42 42 19 174 5 21 cML_m97_132_42_42_19_5 rIL_m97_132_42_42_19_5 480 40 176 0 0 = (651301, 5883442) := by decide +kernel
private theorem hPK_m97_132_42_42_19_5_1 : pluckerChunk 132 42 42 19 174 5 21 cML_m97_132_42_42_19_5 rIL_m97_132_42_42_19_5 480 40 136 651301 5883442 = (2322288, 45387757) := by decide +kernel
private theorem hPK_m97_132_42_42_19_5_2 : pluckerChunk 132 42 42 19 174 5 21 cML_m97_132_42_42_19_5 rIL_m97_132_42_42_19_5 480 40 96 2322288 45387757 = (3254768, 101995277) := by decide +kernel
private theorem hPK_m97_132_42_42_19_5_3 : pluckerChunk 132 42 42 19 174 5 21 cML_m97_132_42_42_19_5 rIL_m97_132_42_42_19_5 480 40 56 3254768 101995277 = (3469617, 122337963) := by decide +kernel
private theorem hPK_m97_132_42_42_19_5_4 : pluckerChunk 132 42 42 19 174 5 21 cML_m97_132_42_42_19_5 rIL_m97_132_42_42_19_5 480 40 16 3469617 122337963 = (3469636, 122340429) := by decide +kernel
private theorem hPK_m97_132_42_42_19_5_5 : pluckerChunk 132 42 42 19 174 5 21 cML_m97_132_42_42_19_5 rIL_m97_132_42_42_19_5 480 16 0 3469636 122340429 = (3469636, 122340429) := by decide +kernel
theorem hPK_m97_132_42_42_19_5 : pluckerUGFast 132 42 42 19 174 5 = (3469636, 122340429) := by
  apply pluckerUGFast_of_chunk hMF_m97_132_42_42_19_5 hsB_m97_132_42_42_19_5 hML_m97_132_42_42_19_5 hRL_m97_132_42_42_19_5
  rw [show 42 + 174 = 40 + 176 by decide, pluckerChunk_add, Nat.zero_add, hPK_m97_132_42_42_19_5_0]
  rw [show 176 = 40 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_m97_132_42_42_19_5_1]
  rw [show 136 = 40 + 96 by decide, pluckerChunk_add, Nat.zero_add, hPK_m97_132_42_42_19_5_2]
  rw [show 96 = 40 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_m97_132_42_42_19_5_3]
  rw [show 56 = 40 + 16 by decide, pluckerChunk_add, Nat.zero_add, hPK_m97_132_42_42_19_5_4]
  exact hPK_m97_132_42_42_19_5_5

private def cML_m93_127_38_38_15_15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 279, 293, 306, 318, 329, 339, 348, 356, 363, 369, 374, 378, 381, 383]
private def rIL_m93_127_38_38_15_15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369]
private theorem hMF_m93_127_38_38_15_15 : cFastB 38 38 15 165 38 38 = 384 := by decide +kernel
private theorem hsB_m93_127_38_38_15_15 : Nat.sqrt 384 = 19 := by decide +kernel
private theorem hML_m93_127_38_38_15_15 : buildCMid 38 38 15 165 (nmin (127 + 1) 38) 0 = cML_m93_127_38_38_15_15 := by decide +kernel
private theorem hRL_m93_127_38_38_15_15 : buildRInf 15 384 200 1 = rIL_m93_127_38_38_15_15 := by decide +kernel
theorem hTS_m93_127_38_38_15_15 : triStatsFast 127 38 38 15 = (41856, 3042208, 1008504) := by decide +kernel
private theorem hTR_m93_127_38_38_15_15_0 : triRankChunk 93 38 38 15 80 48 0 = 461430 := by decide +kernel
private theorem hTR_m93_127_38_38_15_15_1 : triRankChunk 93 38 38 15 48 0 461430 = 1142870 := by decide +kernel
theorem hTR_m93_127_38_38_15_15 : triRankFastB 93 127 38 38 15 = 1142870 := by
  apply triRankFastB_of_chunk
  rw [show 127 + 1 = 80 + 48 by decide, triRankChunk_add, Nat.zero_add, hTR_m93_127_38_38_15_15_0]
  exact hTR_m93_127_38_38_15_15_1
private theorem hPK_m93_127_38_38_15_15_0 : pluckerChunk 127 38 38 15 165 15 19 cML_m93_127_38_38_15_15 rIL_m93_127_38_38_15_15 384 40 163 0 0 = (553618, 10620836) := by decide +kernel
private theorem hPK_m93_127_38_38_15_15_1 : pluckerChunk 127 38 38 15 165 15 19 cML_m93_127_38_38_15_15 rIL_m93_127_38_38_15_15 384 40 123 553618 10620836 = (1586775, 51989802) := by decide +kernel
private theorem hPK_m93_127_38_38_15_15_2 : pluckerChunk 127 38 38 15 165 15 19 cML_m93_127_38_38_15_15 rIL_m93_127_38_38_15_15 384 40 83 1586775 51989802 = (2005831, 84489311) := by decide +kernel
private theorem hPK_m93_127_38_38_15_15_3 : pluckerChunk 127 38 38 15 165 15 19 cML_m93_127_38_38_15_15 rIL_m93_127_38_38_15_15 384 40 43 2005831 84489311 = (2021589, 86205349) := by decide +kernel
private theorem hPK_m93_127_38_38_15_15_4 : pluckerChunk 127 38 38 15 165 15 19 cML_m93_127_38_38_15_15 rIL_m93_127_38_38_15_15 384 40 3 2021589 86205349 = (2021589, 86205349) := by decide +kernel
private theorem hPK_m93_127_38_38_15_15_5 : pluckerChunk 127 38 38 15 165 15 19 cML_m93_127_38_38_15_15 rIL_m93_127_38_38_15_15 384 3 0 2021589 86205349 = (2021589, 86205349) := by decide +kernel
theorem hPK_m93_127_38_38_15_15 : pluckerUGFast 127 38 38 15 165 15 = (2021589, 86205349) := by
  apply pluckerUGFast_of_chunk hMF_m93_127_38_38_15_15 hsB_m93_127_38_38_15_15 hML_m93_127_38_38_15_15 hRL_m93_127_38_38_15_15
  rw [show 38 + 165 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_m93_127_38_38_15_15_0]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_m93_127_38_38_15_15_1]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_m93_127_38_38_15_15_2]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_m93_127_38_38_15_15_3]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_m93_127_38_38_15_15_4]
  exact hPK_m93_127_38_38_15_15_5

private def cML_m80_109_33_33_15_15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 199, 213, 226, 238, 249, 259, 268, 276, 283, 289, 294, 298, 301, 303]
private def rIL_m80_109_33_33_15_15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290]
private theorem hMF_m80_109_33_33_15_15 : cFastB 33 33 15 142 33 33 = 304 := by decide +kernel
private theorem hsB_m80_109_33_33_15_15 : Nat.sqrt 304 = 17 := by decide +kernel
private theorem hML_m80_109_33_33_15_15 : buildCMid 33 33 15 142 (nmin (109 + 1) 33) 0 = cML_m80_109_33_33_15_15 := by decide +kernel
private theorem hRL_m80_109_33_33_15_15 : buildRInf 15 304 200 1 = rIL_m80_109_33_33_15_15 := by decide +kernel
theorem hTS_m80_109_33_33_15_15 : triStatsFast 109 33 33 15 = (28424, 1775816, 603016) := by decide +kernel
private theorem hTR_m80_109_33_33_15_15_0 : triRankChunk 80 33 33 15 80 30 0 = 425735 := by decide +kernel
private theorem hTR_m80_109_33_33_15_15_1 : triRankChunk 80 33 33 15 30 0 425735 = 668974 := by decide +kernel
theorem hTR_m80_109_33_33_15_15 : triRankFastB 80 109 33 33 15 = 668974 := by
  apply triRankFastB_of_chunk
  rw [show 109 + 1 = 80 + 30 by decide, triRankChunk_add, Nat.zero_add, hTR_m80_109_33_33_15_15_0]
  exact hTR_m80_109_33_33_15_15_1
private theorem hPK_m80_109_33_33_15_15_0 : pluckerChunk 109 33 33 15 142 15 17 cML_m80_109_33_33_15_15 rIL_m80_109_33_33_15_15 304 40 135 0 0 = (423215, 8441906) := by decide +kernel
private theorem hPK_m80_109_33_33_15_15_1 : pluckerChunk 109 33 33 15 142 15 17 cML_m80_109_33_33_15_15 rIL_m80_109_33_33_15_15 304 40 95 423215 8441906 = (1000535, 33559466) := by decide +kernel
private theorem hPK_m80_109_33_33_15_15_2 : pluckerChunk 109 33 33 15 142 15 17 cML_m80_109_33_33_15_15 rIL_m80_109_33_33_15_15 304 40 55 1000535 33559466 = (1118810, 42626842) := by decide +kernel
private theorem hPK_m80_109_33_33_15_15_3 : pluckerChunk 109 33 33 15 142 15 17 cML_m80_109_33_33_15_15 rIL_m80_109_33_33_15_15 304 40 15 1118810 42626842 = (1118810, 42626842) := by decide +kernel
private theorem hPK_m80_109_33_33_15_15_4 : pluckerChunk 109 33 33 15 142 15 17 cML_m80_109_33_33_15_15 rIL_m80_109_33_33_15_15 304 15 0 1118810 42626842 = (1118810, 42626842) := by decide +kernel
theorem hPK_m80_109_33_33_15_15 : pluckerUGFast 109 33 33 15 142 15 = (1118810, 42626842) := by
  apply pluckerUGFast_of_chunk hMF_m80_109_33_33_15_15 hsB_m80_109_33_33_15_15 hML_m80_109_33_33_15_15 hRL_m80_109_33_33_15_15
  rw [show 33 + 142 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_m80_109_33_33_15_15_0]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_m80_109_33_33_15_15_1]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_m80_109_33_33_15_15_2]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_m80_109_33_33_15_15_3]
  exact hPK_m80_109_33_33_15_15_4

private def cML_m72_99_29_29_12_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_m72_99_29_29_12_7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222]
private theorem hMF_m72_99_29_29_12_7 : cFastB 29 29 12 128 29 29 = 234 := by decide +kernel
private theorem hsB_m72_99_29_29_12_7 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem hML_m72_99_29_29_12_7 : buildCMid 29 29 12 128 (nmin (99 + 1) 29) 0 = cML_m72_99_29_29_12_7 := by decide +kernel
private theorem hRL_m72_99_29_29_12_7 : buildRInf 7 234 200 1 = rIL_m72_99_29_29_12_7 := by decide +kernel
theorem hTS_m72_99_29_29_12_7 : triStatsFast 99 29 29 12 = (20007, 1130610, 369447) := by decide +kernel
private theorem hTR_m72_99_29_29_12_7_0 : triRankChunk 72 29 29 12 80 20 0 = 337536 := by decide +kernel
private theorem hTR_m72_99_29_29_12_7_1 : triRankChunk 72 29 29 12 20 0 337536 = 421680 := by decide +kernel
theorem hTR_m72_99_29_29_12_7 : triRankFastB 72 99 29 29 12 = 421680 := by
  apply triRankFastB_of_chunk
  rw [show 99 + 1 = 80 + 20 by decide, triRankChunk_add, Nat.zero_add, hTR_m72_99_29_29_12_7_0]
  exact hTR_m72_99_29_29_12_7_1
private theorem hPK_m72_99_29_29_12_7_0 : pluckerChunk 99 29 29 12 128 7 15 cML_m72_99_29_29_12_7 rIL_m72_99_29_29_12_7 234 40 117 0 0 = (367151, 4692325) := by decide +kernel
private theorem hPK_m72_99_29_29_12_7_1 : pluckerChunk 99 29 29 12 128 7 15 cML_m72_99_29_29_12_7 rIL_m72_99_29_29_12_7 234 40 77 367151 4692325 = (786910, 20579275) := by decide +kernel
private theorem hPK_m72_99_29_29_12_7_2 : pluckerChunk 99 29 29 12 128 7 15 cML_m72_99_29_29_12_7 rIL_m72_99_29_29_12_7 234 40 37 786910 20579275 = (862149, 25857852) := by decide +kernel
private theorem hPK_m72_99_29_29_12_7_3 : pluckerChunk 99 29 29 12 128 7 15 cML_m72_99_29_29_12_7 rIL_m72_99_29_29_12_7 234 37 0 862149 25857852 = (862149, 25857852) := by decide +kernel
theorem hPK_m72_99_29_29_12_7 : pluckerUGFast 99 29 29 12 128 7 = (862149, 25857852) := by
  apply pluckerUGFast_of_chunk hMF_m72_99_29_29_12_7 hsB_m72_99_29_29_12_7 hML_m72_99_29_29_12_7 hRL_m72_99_29_29_12_7
  rw [show 29 + 128 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_m72_99_29_29_12_7_0]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_m72_99_29_29_12_7_1]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_m72_99_29_29_12_7_2]
  exact hPK_m72_99_29_29_12_7_3

private def cML_m69_94_28_28_13_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 146, 158, 169, 179, 188, 196, 203, 209, 214, 218, 221, 223]
private def rIL_m69_94_28_28_13_5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211]
private theorem hMF_m69_94_28_28_13_5 : cFastB 28 28 13 122 28 28 = 224 := by decide +kernel
private theorem hsB_m69_94_28_28_13_5 : Nat.sqrt 224 = 14 := by decide +kernel
private theorem hML_m69_94_28_28_13_5 : buildCMid 28 28 13 122 (nmin (94 + 1) 28) 0 = cML_m69_94_28_28_13_5 := by decide +kernel
private theorem hRL_m69_94_28_28_13_5 : buildRInf 5 224 200 1 = rIL_m69_94_28_28_13_5 := by decide +kernel
theorem hTS_m69_94_28_28_13_5 : triStatsFast 94 28 28 13 = (18144, 975576, 326697) := by decide +kernel
private theorem hTR_m69_94_28_28_13_5_0 : triRankChunk 69 28 28 13 80 15 0 = 330326 := by decide +kernel
private theorem hTR_m69_94_28_28_13_5_1 : triRankChunk 69 28 28 13 15 0 330326 = 370051 := by decide +kernel
theorem hTR_m69_94_28_28_13_5 : triRankFastB 69 94 28 28 13 = 370051 := by
  apply triRankFastB_of_chunk
  rw [show 94 + 1 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_m69_94_28_28_13_5_0]
  exact hTR_m69_94_28_28_13_5_1
private theorem hPK_m69_94_28_28_13_5_0 : pluckerChunk 94 28 28 13 122 5 14 cML_m69_94_28_28_13_5 rIL_m69_94_28_28_13_5 224 40 110 0 0 = (346277, 3733164) := by decide +kernel
private theorem hPK_m69_94_28_28_13_5_1 : pluckerChunk 94 28 28 13 122 5 14 cML_m69_94_28_28_13_5 rIL_m69_94_28_28_13_5 224 40 70 346277 3733164 = (726502, 17234816) := by decide +kernel
private theorem hPK_m69_94_28_28_13_5_2 : pluckerChunk 94 28 28 13 122 5 14 cML_m69_94_28_28_13_5 rIL_m69_94_28_28_13_5 224 40 30 726502 17234816 = (786257, 21249155) := by decide +kernel
private theorem hPK_m69_94_28_28_13_5_3 : pluckerChunk 94 28 28 13 122 5 14 cML_m69_94_28_28_13_5 rIL_m69_94_28_28_13_5 224 30 0 786257 21249155 = (786257, 21249155) := by decide +kernel
theorem hPK_m69_94_28_28_13_5 : pluckerUGFast 94 28 28 13 122 5 = (786257, 21249155) := by
  apply pluckerUGFast_of_chunk hMF_m69_94_28_28_13_5 hsB_m69_94_28_28_13_5 hML_m69_94_28_28_13_5 hRL_m69_94_28_28_13_5
  rw [show 28 + 122 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_m69_94_28_28_13_5_0]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_m69_94_28_28_13_5_1]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_m69_94_28_28_13_5_2]
  exact hPK_m69_94_28_28_13_5_3

private def cML_m59_81_23_23_11_4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 101, 111, 120, 128, 135, 141, 146, 150, 153, 155]
private def rIL_m59_81_23_23_11_4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152]
private theorem hMF_m59_81_23_23_11_4 : cFastB 23 23 11 104 23 23 = 156 := by decide +kernel
private theorem hsB_m59_81_23_23_11_4 : Nat.sqrt 156 = 12 := by decide +kernel
private theorem hML_m59_81_23_23_11_4 : buildCMid 23 23 11 104 (nmin (81 + 1) 23) 0 = cML_m59_81_23_23_11_4 := by decide +kernel
private theorem hRL_m59_81_23_23_11_4 : buildRInf 4 156 200 1 = rIL_m59_81_23_23_11_4 := by decide +kernel
theorem hTS_m59_81_23_23_11_4 : triStatsFast 81 23 23 11 = (10998, 506636, 162760) := by decide +kernel
private theorem hTR_m59_81_23_23_11_4_0 : triRankChunk 59 23 23 11 80 2 0 = 191569 := by decide +kernel
private theorem hTR_m59_81_23_23_11_4_1 : triRankChunk 59 23 23 11 2 0 191569 = 191802 := by decide +kernel
theorem hTR_m59_81_23_23_11_4 : triRankFastB 59 81 23 23 11 = 191802 := by
  apply triRankFastB_of_chunk
  rw [show 81 + 1 = 80 + 2 by decide, triRankChunk_add, Nat.zero_add, hTR_m59_81_23_23_11_4_0]
  exact hTR_m59_81_23_23_11_4_1
private theorem hPK_m59_81_23_23_11_4_0 : pluckerChunk 81 23 23 11 104 4 12 cML_m59_81_23_23_11_4 rIL_m59_81_23_23_11_4 156 40 87 0 0 = (231670, 2610676) := by decide +kernel
private theorem hPK_m59_81_23_23_11_4_1 : pluckerChunk 81 23 23 11 104 4 12 cML_m59_81_23_23_11_4 rIL_m59_81_23_23_11_4 156 40 47 231670 2610676 = (408035, 9241700) := by decide +kernel
private theorem hPK_m59_81_23_23_11_4_2 : pluckerChunk 81 23 23 11 104 4 12 cML_m59_81_23_23_11_4 rIL_m59_81_23_23_11_4 156 40 7 408035 9241700 = (415011, 9706898) := by decide +kernel
private theorem hPK_m59_81_23_23_11_4_3 : pluckerChunk 81 23 23 11 104 4 12 cML_m59_81_23_23_11_4 rIL_m59_81_23_23_11_4 156 7 0 415011 9706898 = (415011, 9706898) := by decide +kernel
theorem hPK_m59_81_23_23_11_4 : pluckerUGFast 81 23 23 11 104 4 = (415011, 9706898) := by
  apply pluckerUGFast_of_chunk hMF_m59_81_23_23_11_4 hsB_m59_81_23_23_11_4 hML_m59_81_23_23_11_4 hRL_m59_81_23_23_11_4
  rw [show 23 + 104 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_m59_81_23_23_11_4_0]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_m59_81_23_23_11_4_1]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_m59_81_23_23_11_4_2]
  exact hPK_m59_81_23_23_11_4_3

end Koala7039
