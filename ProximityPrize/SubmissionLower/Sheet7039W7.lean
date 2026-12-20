import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks
def cell7 : WindowCert :=
  { lo := 1761, hi := 2030
    ones := ![
    ⟨186, 253, 82, 82, 38, 3, 120164⟩,
    ⟨186, 253, 82, 82, 38, 3, 120164⟩,
    ⟨186, 253, 82, 82, 38, 3, 120164⟩,
    ⟨186, 253, 82, 82, 38, 3, 120164⟩,
    ⟨186, 253, 82, 82, 38, 3, 120164⟩,
    ⟨186, 253, 82, 82, 38, 3, 120164⟩,
    ⟨240, 326, 106, 106, 51, 8, 65290⟩,
    ⟨240, 326, 106, 106, 50, 8, 66519⟩,
    ⟨260, 354, 114, 114, 54, 10, 315116⟩,
    ⟨233, 317, 104, 104, 49, 1, 796⟩]
    h0 := ⟨70, 95, 30, 30, 14, 2, 99⟩
    h1 := ⟨70, 95, 30, 30, 14, 2, 99⟩
    mI := 0
    skI := ⟨70, 202, 69, 69, 32, 300, 1⟩
    mT := 0
    skT := ⟨70, 202, 69, 69, 32, 300, 1⟩
    mU := 0
    skU := ⟨70, 202, 69, 69, 32, 300, 1⟩
  }

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 819, 858, 897, 936, 975, 1014, 1052, 1089, 1125, 1160, 1194, 1227, 1259, 1290, 1320, 1349, 1377, 1404, 1430, 1455, 1479, 1502, 1524, 1545, 1565, 1584, 1602, 1619, 1635, 1650, 1664, 1677, 1689, 1700, 1710, 1719, 1727, 1734, 1740, 1745, 1749, 1752, 1754]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663, 1704, 1746]
private theorem hMF_o4 : cFastB 82 82 38 335 82 82 = 1755 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 1755 = 41 := by decide +kernel
private theorem hML_o4 : buildCMid 82 82 38 335 (nmin (253 + 1) 82) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 3 1755 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 253 82 82 38 = (373815, 54691650, 19806150) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 186 82 82 38 80 174 0 = 1074079 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 186 82 82 38 80 94 1074079 = 8795445 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 186 82 82 38 80 14 8795445 = 20024685 := by decide +kernel
private theorem hTR_o4_3 : triRankChunk 186 82 82 38 14 0 20024685 = 20123385 := by decide +kernel
private theorem hTR_o4 : triRankFastB 186 253 82 82 38 = 20123385 := by
  apply triRankFastB_of_chunk
  rw [show 253 + 1 = 80 + 174 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 174 = 80 + 94 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  rw [show 94 = 80 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_2]
  exact hTR_o4_3
private theorem hPK_o4_0 : pluckerChunk 253 82 82 38 335 3 41 cML_o4 rIL_o4 1755 40 377 0 0 = (1383151, 9683987) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 253 82 82 38 335 3 41 cML_o4 rIL_o4 1755 40 337 1383151 9683987 = (9656947, 100635423) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 253 82 82 38 335 3 41 cML_o4 rIL_o4 1755 40 297 9656947 100635423 = (23014935, 400110769) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 253 82 82 38 335 3 41 cML_o4 rIL_o4 1755 40 257 23014935 400110769 = (34184055, 991687394) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 253 82 82 38 335 3 41 cML_o4 rIL_o4 1755 40 217 34184055 991687394 = (42584515, 1763708354) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 253 82 82 38 335 3 41 cML_o4 rIL_o4 1755 40 177 42584515 1763708354 = (48176975, 2497342114) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 253 82 82 38 335 3 41 cML_o4 rIL_o4 1755 40 137 48176975 2497342114 = (50991585, 2973723654) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 253 82 82 38 335 3 41 cML_o4 rIL_o4 1755 40 97 50991585 2973723654 = (51624135, 3103187023) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 253 82 82 38 335 3 41 cML_o4 rIL_o4 1755 40 57 51624135 3103187023 = (51626693, 3103805485) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 253 82 82 38 335 3 41 cML_o4 rIL_o4 1755 40 17 51626693 3103805485 = (51626693, 3103805485) := by decide +kernel
private theorem hPK_o4_10 : pluckerChunk 253 82 82 38 335 3 41 cML_o4 rIL_o4 1755 17 0 51626693 3103805485 = (51626693, 3103805485) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 253 82 82 38 335 3 = (51626693, 3103805485) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 82 + 335 = 40 + 377 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 377 = 40 + 337 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 337 = 40 + 297 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 297 = 40 + 257 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 257 = 40 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 217 = 40 + 177 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 177 = 40 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 137 = 40 + 97 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 97 = 40 + 57 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  rw [show 57 = 40 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_9]
  exact hPK_o4_10
private theorem row_o4_ok : rowCheck cell7.lo cell7.hi 1 (cell7.ones 4) = true := by
  change rowCheck 1761 2030 1 ⟨186, 253, 82, 82, 38, 3, 120164⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1430, 1482, 1534, 1586, 1637, 1687, 1736, 1784, 1831, 1877, 1922, 1966, 2009, 2051, 2092, 2132, 2171, 2209, 2246, 2282, 2317, 2351, 2384, 2416, 2447, 2477, 2506, 2534, 2561, 2587, 2612, 2636, 2659, 2681, 2702, 2722, 2741, 2759, 2776, 2792, 2807, 2821, 2834, 2846, 2857, 2867, 2876, 2884, 2891, 2897, 2902, 2906, 2909, 2911]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862]
private theorem hMF_o6 : cFastB 106 106 51 432 106 106 = 2912 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 2912 = 53 := by decide +kernel
private theorem hML_o6 : buildCMid 106 106 51 432 (nmin (326 + 1) 106) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 8 2912 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 326 106 106 51 = (797888, 150491432, 54798796) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 240 106 106 51 50 277 0 = 358059 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 240 106 106 51 50 227 358059 = 2730159 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 240 106 106 51 50 177 2730159 = 9349537 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 240 106 106 51 50 127 9349537 = 22289422 := by decide +kernel
private theorem hTR_o6_4 : triRankChunk 240 106 106 51 50 77 22289422 = 41753802 := by decide +kernel
private theorem hTR_o6_5 : triRankChunk 240 106 106 51 50 27 41753802 = 54623003 := by decide +kernel
private theorem hTR_o6_6 : triRankChunk 240 106 106 51 27 0 54623003 = 55428710 := by decide +kernel
private theorem hTR_o6 : triRankFastB 240 326 106 106 51 = 55428710 := by
  apply triRankFastB_of_chunk
  rw [show 326 + 1 = 50 + 277 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 277 = 50 + 227 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 227 = 50 + 177 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  rw [show 177 = 50 + 127 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_3]
  rw [show 127 = 50 + 77 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_4]
  rw [show 77 = 50 + 27 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_5]
  exact hTR_o6_6
private theorem hPK_o6_0 : pluckerChunk 326 106 106 51 432 8 53 cML_o6 rIL_o6 2912 28 510 0 0 = (653215, 7178536) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 326 106 106 51 432 8 53 cML_o6 rIL_o6 2912 28 482 653215 7178536 = (4641479, 61945188) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 326 106 106 51 432 8 53 cML_o6 rIL_o6 2912 28 454 4641479 61945188 = (14596288, 229659537) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 326 106 106 51 432 8 53 cML_o6 rIL_o6 2912 28 426 14596288 229659537 = (32376183, 591315577) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 326 106 106 51 432 8 53 cML_o6 rIL_o6 2912 28 398 32376183 591315577 = (52114243, 1225438269) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 326 106 106 51 432 8 53 cML_o6 rIL_o6 2912 28 370 52114243 1225438269 = (70098978, 2182442693) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 326 106 106 51 432 8 53 cML_o6 rIL_o6 2912 28 342 70098978 2182442693 = (85946597, 3436558888) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 326 106 106 51 432 8 53 cML_o6 rIL_o6 2912 28 314 85946597 3436558888 = (99519793, 4887766100) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 326 106 106 51 432 8 53 cML_o6 rIL_o6 2912 28 286 99519793 4887766100 = (110809981, 6409603872) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 326 106 106 51 432 8 53 cML_o6 rIL_o6 2912 28 258 110809981 6409603872 = (119817161, 7874223756) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 326 106 106 51 432 8 53 cML_o6 rIL_o6 2912 28 230 119817161 7874223756 = (126541333, 9153777304) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 326 106 106 51 432 8 53 cML_o6 rIL_o6 2912 28 202 126541333 9153777304 = (130988728, 10121866038) := by decide +kernel
private theorem hPK_o6_12 : pluckerChunk 326 106 106 51 432 8 53 cML_o6 rIL_o6 2912 28 174 130988728 10121866038 = (133338243, 10696892483) := by decide +kernel
private theorem hPK_o6_13 : pluckerChunk 326 106 106 51 432 8 53 cML_o6 rIL_o6 2912 28 146 133338243 10696892483 = (134123482, 10910636938) := by decide +kernel
private theorem hPK_o6_14 : pluckerChunk 326 106 106 51 432 8 53 cML_o6 rIL_o6 2912 28 118 134123482 10910636938 = (134182642, 10928370073) := by decide +kernel
private theorem hPK_o6_15 : pluckerChunk 326 106 106 51 432 8 53 cML_o6 rIL_o6 2912 28 90 134182642 10928370073 = (134182642, 10928370073) := by decide +kernel
private theorem hPK_o6_16 : pluckerChunk 326 106 106 51 432 8 53 cML_o6 rIL_o6 2912 28 62 134182642 10928370073 = (134182642, 10928370073) := by decide +kernel
private theorem hPK_o6_17 : pluckerChunk 326 106 106 51 432 8 53 cML_o6 rIL_o6 2912 28 34 134182642 10928370073 = (134182642, 10928370073) := by decide +kernel
private theorem hPK_o6_18 : pluckerChunk 326 106 106 51 432 8 53 cML_o6 rIL_o6 2912 28 6 134182642 10928370073 = (134182642, 10928370073) := by decide +kernel
private theorem hPK_o6_19 : pluckerChunk 326 106 106 51 432 8 53 cML_o6 rIL_o6 2912 6 0 134182642 10928370073 = (134182642, 10928370073) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 326 106 106 51 432 8 = (134182642, 10928370073) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 106 + 432 = 28 + 510 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 510 = 28 + 482 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 482 = 28 + 454 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 454 = 28 + 426 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 426 = 28 + 398 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 398 = 28 + 370 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 370 = 28 + 342 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 342 = 28 + 314 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 314 = 28 + 286 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 286 = 28 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 258 = 28 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  rw [show 230 = 28 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_11]
  rw [show 202 = 28 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_12]
  rw [show 174 = 28 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_13]
  rw [show 146 = 28 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_14]
  rw [show 118 = 28 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_15]
  rw [show 90 = 28 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_16]
  rw [show 62 = 28 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_17]
  rw [show 34 = 28 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_18]
  exact hPK_o6_19
private theorem row_o6_ok : rowCheck cell7.lo cell7.hi 1 (cell7.ones 6) = true := by
  change rowCheck 1761 2030 1 ⟨240, 326, 106, 106, 51, 8, 65290⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1377, 1428, 1479, 1530, 1581, 1632, 1682, 1731, 1779, 1826, 1872, 1917, 1961, 2004, 2046, 2087, 2127, 2166, 2204, 2241, 2277, 2312, 2346, 2379, 2411, 2442, 2472, 2501, 2529, 2556, 2582, 2607, 2631, 2654, 2676, 2697, 2717, 2736, 2754, 2771, 2787, 2802, 2816, 2829, 2841, 2852, 2862, 2871, 2879, 2886, 2892, 2897, 2901, 2904, 2906]
private def rIL_o7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862]
private theorem hMF_o7 : cFastB 106 106 50 432 106 106 = 2907 := by decide +kernel
private theorem hsB_o7 : Nat.sqrt 2907 = 53 := by decide +kernel
private theorem hML_o7 : buildCMid 106 106 50 432 (nmin (326 + 1) 106) 0 = cML_o7 := by decide +kernel
private theorem hRL_o7 : buildRInf 8 2907 200 1 = rIL_o7 := by decide +kernel
private theorem hTS_o7 : triStatsFast 326 106 106 50 = (796518, 150231822, 54656326) := by decide +kernel
private theorem hTR_o7_0 : triRankChunk 240 106 106 50 50 277 0 = 357769 := by decide +kernel
private theorem hTR_o7_1 : triRankChunk 240 106 106 50 50 227 357769 = 2724869 := by decide +kernel
private theorem hTR_o7_2 : triRankChunk 240 106 106 50 50 177 2724869 = 9332807 := by decide +kernel
private theorem hTR_o7_3 : triRankChunk 240 106 106 50 50 127 9332807 = 22250567 := by decide +kernel
private theorem hTR_o7_4 : triRankChunk 240 106 106 50 50 77 22250567 = 41680322 := by decide +kernel
private theorem hTR_o7_5 : triRankChunk 240 106 106 50 50 27 41680322 = 54528458 := by decide +kernel
private theorem hTR_o7_6 : triRankChunk 240 106 106 50 27 0 54528458 = 55334165 := by decide +kernel
private theorem hTR_o7 : triRankFastB 240 326 106 106 50 = 55334165 := by
  apply triRankFastB_of_chunk
  rw [show 326 + 1 = 50 + 277 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_0]
  rw [show 277 = 50 + 227 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_1]
  rw [show 227 = 50 + 177 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_2]
  rw [show 177 = 50 + 127 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_3]
  rw [show 127 = 50 + 77 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_4]
  rw [show 77 = 50 + 27 by decide, triRankChunk_add, Nat.zero_add, hTR_o7_5]
  exact hTR_o7_6
private theorem hPK_o7_0 : pluckerChunk 326 106 106 50 432 8 53 cML_o7 rIL_o7 2907 28 510 0 0 = (653215, 7178536) := by decide +kernel
private theorem hPK_o7_1 : pluckerChunk 326 106 106 50 432 8 53 cML_o7 rIL_o7 2907 28 482 653215 7178536 = (4641479, 61945188) := by decide +kernel
private theorem hPK_o7_2 : pluckerChunk 326 106 106 50 432 8 53 cML_o7 rIL_o7 2907 28 454 4641479 61945188 = (14596288, 229659537) := by decide +kernel
private theorem hPK_o7_3 : pluckerChunk 326 106 106 50 432 8 53 cML_o7 rIL_o7 2907 28 426 14596288 229659537 = (32365213, 591306207) := by decide +kernel
private theorem hPK_o7_4 : pluckerChunk 326 106 106 50 432 8 53 cML_o7 rIL_o7 2907 28 398 32365213 591306207 = (52065042, 1225325323) := by decide +kernel
private theorem hPK_o7_5 : pluckerChunk 326 106 106 50 432 8 53 cML_o7 rIL_o7 2907 28 370 52065042 1225325323 = (70014150, 2181562583) := by decide +kernel
private theorem hPK_o7_6 : pluckerChunk 326 106 106 50 432 8 53 cML_o7 rIL_o7 2907 28 342 70014150 2181562583 = (85829840, 3434138872) := by decide +kernel
private theorem hPK_o7_7 : pluckerChunk 326 106 106 50 432 8 53 cML_o7 rIL_o7 2907 28 314 85829840 3434138872 = (99374966, 4883208634) := by decide +kernel
private theorem hPK_o7_8 : pluckerChunk 326 106 106 50 432 8 53 cML_o7 rIL_o7 2907 28 286 99374966 4883208634 = (110641004, 6402520876) := by decide +kernel
private theorem hPK_o7_9 : pluckerChunk 326 106 106 50 432 8 53 cML_o7 rIL_o7 2907 28 258 110641004 6402520876 = (119627954, 7864446670) := by decide +kernel
private theorem hPK_o7_10 : pluckerChunk 326 106 106 50 432 8 53 cML_o7 rIL_o7 2907 28 230 119627954 7864446670 = (126335816, 9141357088) := by decide +kernel
private theorem hPK_o7_11 : pluckerChunk 326 106 106 50 432 8 53 cML_o7 rIL_o7 2907 28 202 126335816 9141357088 = (130770821, 10107074693) := by decide +kernel
private theorem hPK_o7_12 : pluckerChunk 326 106 106 50 432 8 53 cML_o7 rIL_o7 2907 28 174 130770821 10107074693 = (133111866, 10680225377) := by decide +kernel
private theorem hPK_o7_13 : pluckerChunk 326 106 106 50 432 8 53 cML_o7 rIL_o7 2907 28 146 133111866 10680225377 = (133892555, 10892807662) := by decide +kernel
private theorem hPK_o7_14 : pluckerChunk 326 106 106 50 432 8 53 cML_o7 rIL_o7 2907 28 118 133892555 10892807662 = (133950860, 10910290366) := by decide +kernel
private theorem hPK_o7_15 : pluckerChunk 326 106 106 50 432 8 53 cML_o7 rIL_o7 2907 28 90 133950860 10910290366 = (133950860, 10910290366) := by decide +kernel
private theorem hPK_o7_16 : pluckerChunk 326 106 106 50 432 8 53 cML_o7 rIL_o7 2907 28 62 133950860 10910290366 = (133950860, 10910290366) := by decide +kernel
private theorem hPK_o7_17 : pluckerChunk 326 106 106 50 432 8 53 cML_o7 rIL_o7 2907 28 34 133950860 10910290366 = (133950860, 10910290366) := by decide +kernel
private theorem hPK_o7_18 : pluckerChunk 326 106 106 50 432 8 53 cML_o7 rIL_o7 2907 28 6 133950860 10910290366 = (133950860, 10910290366) := by decide +kernel
private theorem hPK_o7_19 : pluckerChunk 326 106 106 50 432 8 53 cML_o7 rIL_o7 2907 6 0 133950860 10910290366 = (133950860, 10910290366) := by decide +kernel
private theorem hPK_o7 : pluckerUGFast 326 106 106 50 432 8 = (133950860, 10910290366) := by
  apply pluckerUGFast_of_chunk hMF_o7 hsB_o7 hML_o7 hRL_o7
  rw [show 106 + 432 = 28 + 510 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_0]
  rw [show 510 = 28 + 482 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_1]
  rw [show 482 = 28 + 454 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_2]
  rw [show 454 = 28 + 426 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_3]
  rw [show 426 = 28 + 398 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_4]
  rw [show 398 = 28 + 370 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_5]
  rw [show 370 = 28 + 342 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_6]
  rw [show 342 = 28 + 314 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_7]
  rw [show 314 = 28 + 286 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_8]
  rw [show 286 = 28 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_9]
  rw [show 258 = 28 + 230 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_10]
  rw [show 230 = 28 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_11]
  rw [show 202 = 28 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_12]
  rw [show 174 = 28 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_13]
  rw [show 146 = 28 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_14]
  rw [show 118 = 28 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_15]
  rw [show 90 = 28 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_16]
  rw [show 62 = 28 + 34 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_17]
  rw [show 34 = 28 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_o7_18]
  exact hPK_o7_19
private theorem row_o7_ok : rowCheck cell7.lo cell7.hi 1 (cell7.ones 7) = true := by
  change rowCheck 1761 2030 1 ⟨240, 326, 106, 106, 50, 8, 66519⟩ = true
  exact rowCheck_of_vals hTS_o7 hTR_o7 hPK_o7 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1595, 1650, 1705, 1760, 1815, 1870, 1924, 1977, 2029, 2080, 2130, 2179, 2227, 2274, 2320, 2365, 2409, 2452, 2494, 2535, 2575, 2614, 2652, 2689, 2725, 2760, 2794, 2827, 2859, 2890, 2920, 2949, 2977, 3004, 3030, 3055, 3079, 3102, 3124, 3145, 3165, 3184, 3202, 3219, 3235, 3250, 3264, 3277, 3289, 3300, 3310, 3319, 3327, 3334, 3340, 3345, 3349, 3352, 3354]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060, 1095, 1131, 1167, 1204, 1241, 1279, 1317, 1356, 1395, 1435, 1475, 1516, 1557, 1599, 1641, 1684, 1727, 1771, 1815, 1860, 1905, 1951, 1997, 2044, 2091, 2139, 2187, 2236, 2285, 2335, 2385, 2436, 2487, 2539, 2591, 2644, 2697, 2751, 2805, 2860, 2915, 2971, 3027, 3084, 3141, 3199, 3257, 3316]
private theorem hMF_o8 : cFastB 114 114 54 468 114 114 = 3355 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 3355 = 57 := by decide +kernel
private theorem hML_o8 : buildCMid 114 114 54 468 (nmin (354 + 1) 114) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 10 3355 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 354 114 114 54 = (999790, 204514090, 73836290) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 260 114 114 54 50 305 0 = 358843 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 260 114 114 54 50 255 358843 = 2788471 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 260 114 114 54 50 205 2788471 = 9677677 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 260 114 114 54 50 155 9677677 = 23367130 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 260 114 114 54 50 105 23367130 = 45233419 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 260 114 114 54 50 55 45233419 = 68685529 := by decide +kernel
private theorem hTR_o8_6 : triRankChunk 260 114 114 54 50 5 68685529 = 75099104 := by decide +kernel
private theorem hTR_o8_7 : triRankChunk 260 114 114 54 5 0 75099104 = 75108099 := by decide +kernel
private theorem hTR_o8 : triRankFastB 260 354 114 114 54 = 75108099 := by
  apply triRankFastB_of_chunk
  rw [show 354 + 1 = 50 + 305 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 305 = 50 + 255 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 255 = 50 + 205 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 205 = 50 + 155 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 155 = 50 + 105 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  rw [show 105 = 50 + 55 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_5]
  rw [show 55 = 50 + 5 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_6]
  exact hTR_o8_7
private theorem hPK_o8_0 : pluckerChunk 354 114 114 54 468 10 57 cML_o8 rIL_o8 3355 28 554 0 0 = (708725, 9205426) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 354 114 114 54 468 10 57 cML_o8 rIL_o8 3355 28 526 708725 9205426 = (5053163, 77527816) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 354 114 114 54 468 10 57 cML_o8 rIL_o8 3355 28 498 5053163 77527816 = (15950186, 282724143) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 354 114 114 54 468 10 57 cML_o8 rIL_o8 3355 28 470 15950186 282724143 = (35752332, 719920345) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 354 114 114 54 468 10 57 cML_o8 rIL_o8 3355 28 442 35752332 719920345 = (60870817, 1487010401) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 354 114 114 54 468 10 57 cML_o8 rIL_o8 3355 28 414 60870817 1487010401 = (84152533, 2654139709) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 354 114 114 54 468 10 57 cML_o8 rIL_o8 3355 28 386 84152533 2654139709 = (105076950, 4221433468) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 354 114 114 54 468 10 57 cML_o8 rIL_o8 3355 28 358 105076950 4221433468 = (123408445, 6098014160) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 354 114 114 54 468 10 57 cML_o8 rIL_o8 3355 28 330 123408445 6098014160 = (139109655, 8143670850) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 354 114 114 54 468 10 57 cML_o8 rIL_o8 3355 28 302 139109655 8143670850 = (152180545, 10211110980) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 354 114 114 54 468 10 57 cML_o8 rIL_o8 3355 28 274 152180545 10211110980 = (162621115, 12153036630) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 354 114 114 54 468 10 57 cML_o8 rIL_o8 3355 28 246 162621115 12153036630 = (170431365, 13822149880) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 354 114 114 54 468 10 57 cML_o8 rIL_o8 3355 28 218 170431365 13822149880 = (175620965, 15073626372) := by decide +kernel
private theorem hPK_o8_13 : pluckerChunk 354 114 114 54 468 10 57 cML_o8 rIL_o8 3355 28 190 175620965 15073626372 = (178410430, 15822280305) := by decide +kernel
private theorem hPK_o8_14 : pluckerChunk 354 114 114 54 468 10 57 cML_o8 rIL_o8 3355 28 162 178410430 15822280305 = (179398851, 16115019394) := by decide +kernel
private theorem hPK_o8_15 : pluckerChunk 354 114 114 54 468 10 57 cML_o8 rIL_o8 3355 28 134 179398851 16115019394 = (179494705, 16146094267) := by decide +kernel
private theorem hPK_o8_16 : pluckerChunk 354 114 114 54 468 10 57 cML_o8 rIL_o8 3355 28 106 179494705 16146094267 = (179494705, 16146094267) := by decide +kernel
private theorem hPK_o8_17 : pluckerChunk 354 114 114 54 468 10 57 cML_o8 rIL_o8 3355 28 78 179494705 16146094267 = (179494705, 16146094267) := by decide +kernel
private theorem hPK_o8_18 : pluckerChunk 354 114 114 54 468 10 57 cML_o8 rIL_o8 3355 28 50 179494705 16146094267 = (179494705, 16146094267) := by decide +kernel
private theorem hPK_o8_19 : pluckerChunk 354 114 114 54 468 10 57 cML_o8 rIL_o8 3355 28 22 179494705 16146094267 = (179494705, 16146094267) := by decide +kernel
private theorem hPK_o8_20 : pluckerChunk 354 114 114 54 468 10 57 cML_o8 rIL_o8 3355 22 0 179494705 16146094267 = (179494705, 16146094267) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 354 114 114 54 468 10 = (179494705, 16146094267) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 114 + 468 = 28 + 554 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 554 = 28 + 526 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 526 = 28 + 498 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 498 = 28 + 470 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 470 = 28 + 442 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 442 = 28 + 414 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 414 = 28 + 386 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 386 = 28 + 358 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 358 = 28 + 330 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 330 = 28 + 302 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 302 = 28 + 274 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 274 = 28 + 246 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  rw [show 246 = 28 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_12]
  rw [show 218 = 28 + 190 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_13]
  rw [show 190 = 28 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_14]
  rw [show 162 = 28 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_15]
  rw [show 134 = 28 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_16]
  rw [show 106 = 28 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_17]
  rw [show 78 = 28 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_18]
  rw [show 50 = 28 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_19]
  exact hPK_o8_20
private theorem row_o8_ok : rowCheck cell7.lo cell7.hi 1 (cell7.ones 8) = true := by
  change rowCheck 1761 2030 1 ⟨260, 354, 114, 114, 54, 10, 315116⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1325, 1375, 1425, 1475, 1525, 1575, 1624, 1672, 1719, 1765, 1810, 1854, 1897, 1939, 1980, 2020, 2059, 2097, 2134, 2170, 2205, 2239, 2272, 2304, 2335, 2365, 2394, 2422, 2449, 2475, 2500, 2524, 2547, 2569, 2590, 2610, 2629, 2647, 2664, 2680, 2695, 2709, 2722, 2734, 2745, 2755, 2764, 2772, 2779, 2785, 2790, 2794, 2797, 2799]
private def rIL_o9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479, 1518, 1557, 1597, 1637, 1678, 1719, 1761, 1803, 1846, 1889, 1933, 1977, 2022, 2067, 2113, 2159, 2206, 2253, 2301, 2349, 2398, 2447, 2497, 2547, 2598, 2649, 2701, 2753]
private theorem hMF_o9 : cFastB 104 104 49 421 104 104 = 2800 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 2800 = 52 := by decide +kernel
private theorem hML_o9 : buildCMid 104 104 49 421 (nmin (317 + 1) 104) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 1 2800 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 317 104 104 49 = (744800, 136758300, 50123150) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 233 104 104 49 50 268 0 = 357375 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 233 104 104 49 50 218 357375 = 2707114 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 233 104 104 49 50 168 2707114 = 9240630 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 233 104 104 49 50 118 9240630 = 21947849 := by decide +kernel
private theorem hTR_o9_4 : triRankChunk 233 104 104 49 50 68 21947849 = 40299724 := by decide +kernel
private theorem hTR_o9_5 : triRankChunk 233 104 104 49 50 18 40299724 = 49796864 := by decide +kernel
private theorem hTR_o9_6 : triRankChunk 233 104 104 49 18 0 49796864 = 50047949 := by decide +kernel
private theorem hTR_o9 : triRankFastB 233 317 104 104 49 = 50047949 := by
  apply triRankFastB_of_chunk
  rw [show 317 + 1 = 50 + 268 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 268 = 50 + 218 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 218 = 50 + 168 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  rw [show 168 = 50 + 118 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_3]
  rw [show 118 = 50 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_4]
  rw [show 68 = 50 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_5]
  exact hTR_o9_6
private theorem hPK_o9_0 : pluckerChunk 317 104 104 49 421 1 52 cML_o9 rIL_o9 2800 28 497 0 0 = (648945, 2589041) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 317 104 104 49 421 1 52 cML_o9 rIL_o9 2800 28 469 648945 2589041 = (4609811, 29255257) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 317 104 104 49 421 1 52 cML_o9 rIL_o9 2800 28 441 4609811 29255257 = (14492142, 126586525) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 317 104 104 49 421 1 52 cML_o9 rIL_o9 2800 28 413 14492142 126586525 = (31958769, 360574678) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 317 104 104 49 421 1 52 cML_o9 rIL_o9 2800 28 385 31958769 360574678 = (51010011, 804243024) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 317 104 104 49 421 1 52 cML_o9 rIL_o9 2800 28 357 51010011 804243024 = (68663855, 1522184244) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 317 104 104 49 421 1 52 cML_o9 rIL_o9 2800 28 329 68663855 1522184244 = (84430641, 2536005138) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 317 104 104 49 421 1 52 cML_o9 rIL_o9 2800 28 301 84430641 2536005138 = (98045992, 3782229332) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 317 104 104 49 421 1 52 cML_o9 rIL_o9 2800 28 273 98045992 3782229332 = (109466380, 5145504924) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 317 104 104 49 421 1 52 cML_o9 rIL_o9 2800 28 245 109466380 5145504924 = (118691568, 6502933444) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 317 104 104 49 421 1 52 cML_o9 rIL_o9 2800 28 217 118691568 6502933444 = (125721556, 7731583692) := by decide +kernel
private theorem hPK_o9_11 : pluckerChunk 317 104 104 49 421 1 52 cML_o9 rIL_o9 2800 28 189 125721556 7731583692 = (130561499, 8709648237) := by decide +kernel
private theorem hPK_o9_12 : pluckerChunk 317 104 104 49 421 1 52 cML_o9 rIL_o9 2800 28 161 130561499 8709648237 = (133333128, 9344221652) := by decide +kernel
private theorem hPK_o9_13 : pluckerChunk 317 104 104 49 421 1 52 cML_o9 rIL_o9 2800 28 133 133333128 9344221652 = (134442481, 9628157506) := by decide +kernel
private theorem hPK_o9_14 : pluckerChunk 317 104 104 49 421 1 52 cML_o9 rIL_o9 2800 28 105 134442481 9628157506 = (134602992, 9673600973) := by decide +kernel
private theorem hPK_o9_15 : pluckerChunk 317 104 104 49 421 1 52 cML_o9 rIL_o9 2800 28 77 134602992 9673600973 = (134602992, 9673600973) := by decide +kernel
private theorem hPK_o9_16 : pluckerChunk 317 104 104 49 421 1 52 cML_o9 rIL_o9 2800 28 49 134602992 9673600973 = (134602992, 9673600973) := by decide +kernel
private theorem hPK_o9_17 : pluckerChunk 317 104 104 49 421 1 52 cML_o9 rIL_o9 2800 28 21 134602992 9673600973 = (134602992, 9673600973) := by decide +kernel
private theorem hPK_o9_18 : pluckerChunk 317 104 104 49 421 1 52 cML_o9 rIL_o9 2800 21 0 134602992 9673600973 = (134602992, 9673600973) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 317 104 104 49 421 1 = (134602992, 9673600973) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 104 + 421 = 28 + 497 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 497 = 28 + 469 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 469 = 28 + 441 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 441 = 28 + 413 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 413 = 28 + 385 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 385 = 28 + 357 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 357 = 28 + 329 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 329 = 28 + 301 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 301 = 28 + 273 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 273 = 28 + 245 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  rw [show 245 = 28 + 217 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_10]
  rw [show 217 = 28 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_11]
  rw [show 189 = 28 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_12]
  rw [show 161 = 28 + 133 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_13]
  rw [show 133 = 28 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_14]
  rw [show 105 = 28 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_15]
  rw [show 77 = 28 + 49 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_16]
  rw [show 49 = 28 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_17]
  exact hPK_o9_18
private theorem row_o9_ok : rowCheck cell7.lo cell7.hi 1 (cell7.ones 9) = true := by
  change rowCheck 1761 2030 1 ⟨233, 317, 104, 104, 49, 1, 796⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 164, 177, 189, 200, 210, 219, 227, 234, 240, 245, 249, 252, 254]
private def rIL_h0 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247]
private theorem hMF_h0 : cFastB 30 30 14 125 30 30 = 255 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 255 = 15 := by decide +kernel
private theorem hML_h0 : buildCMid 30 30 14 125 (nmin (95 + 1) 30) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 2 255 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 95 30 30 14 = (20655, 1130585, 398170) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 70 30 30 14 80 16 0 = 377314 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 70 30 30 14 16 0 377314 = 425199 := by decide +kernel
private theorem hTR_h0 : triRankFastB 70 95 30 30 14 = 425199 := by
  apply triRankFastB_of_chunk
  rw [show 95 + 1 = 80 + 16 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 95 30 30 14 125 2 15 cML_h0 rIL_h0 255 40 115 0 0 = (392492, 2694345) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 95 30 30 14 125 2 15 cML_h0 rIL_h0 255 40 75 392492 2694345 = (904160, 17132249) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 95 30 30 14 125 2 15 cML_h0 rIL_h0 255 40 35 904160 17132249 = (1027485, 24730585) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 95 30 30 14 125 2 15 cML_h0 rIL_h0 255 35 0 1027485 24730585 = (1027485, 24730585) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 95 30 30 14 125 2 = (1027485, 24730585) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 30 + 125 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck cell7.lo cell7.hi 2 (cell7.h0) = true := by
  change rowCheck 1761 2030 2 ⟨70, 95, 30, 30, 14, 2, 99⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

theorem window7_ok : windowCheck cell7 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o6_ok row_o7_ok row_o8_ok row_o9_ok
    row_h0_ok row_h0_ok

private def cML_z0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 650, 679, 707, 734, 760, 785, 809, 832, 854, 875, 895, 914, 932, 949, 965, 980, 994, 1007, 1019, 1030, 1040, 1049, 1057, 1064, 1070, 1075, 1079, 1082, 1084]
private def rIL_z0 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059]
private theorem hMF_z0 : cFastB 64 64 30 263 64 64 = 1085 := by decide +kernel
private theorem hsB_z0 : Nat.sqrt 1085 = 32 := by decide +kernel
private theorem hML_z0 : buildCMid 64 64 30 263 (nmin (199 + 1) 64) 0 = cML_z0 := by decide +kernel
private theorem hRL_z0 : buildRInf 4 1085 200 1 = rIL_z0 := by decide +kernel
private theorem hPK_z0_0 : pluckerChunk 199 64 64 30 263 4 32 cML_z0 rIL_z0 1085 40 287 0 0 = (1055901, 8457993) := by decide +kernel
private theorem hPK_z0_1 : pluckerChunk 199 64 64 30 263 4 32 cML_z0 rIL_z0 1085 40 247 1055901 8457993 = (6536401, 81770038) := by decide +kernel
private theorem hPK_z0_2 : pluckerChunk 199 64 64 30 263 4 32 cML_z0 rIL_z0 1085 40 207 6536401 81770038 = (12199299, 289317662) := by decide +kernel
private theorem hPK_z0_3 : pluckerChunk 199 64 64 30 263 4 32 cML_z0 rIL_z0 1085 40 167 12199299 289317662 = (16172719, 586563682) := by decide +kernel
private theorem hPK_z0_4 : pluckerChunk 199 64 64 30 263 4 32 cML_z0 rIL_z0 1085 40 127 16172719 586563682 = (18410178, 840600606) := by decide +kernel
private theorem hPK_z0_5 : pluckerChunk 199 64 64 30 263 4 32 cML_z0 rIL_z0 1085 40 87 18410178 840600606 = (19055918, 936975149) := by decide +kernel
private theorem hPK_z0_6 : pluckerChunk 199 64 64 30 263 4 32 cML_z0 rIL_z0 1085 40 47 19055918 936975149 = (19066964, 938990673) := by decide +kernel
private theorem hPK_z0_7 : pluckerChunk 199 64 64 30 263 4 32 cML_z0 rIL_z0 1085 40 7 19066964 938990673 = (19066964, 938990673) := by decide +kernel
private theorem hPK_z0_8 : pluckerChunk 199 64 64 30 263 4 32 cML_z0 rIL_z0 1085 7 0 19066964 938990673 = (19066964, 938990673) := by decide +kernel
private theorem hPK_z0 : pluckerUGFast 199 64 64 30 263 4 = (19066964, 938990673) := by
  apply pluckerUGFast_of_chunk hMF_z0 hsB_z0 hML_z0 hRL_z0
  rw [show 64 + 263 = 40 + 287 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_0]
  rw [show 287 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_1]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_2]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_3]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_4]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_5]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_6]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_7]
  exact hPK_z0_8
private def cML_v0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 650, 679, 707, 734, 760, 785, 809, 832, 854, 875, 895, 914, 932, 949, 965, 980, 994, 1007, 1019, 1030, 1040, 1049, 1057, 1064, 1070, 1075, 1079, 1082, 1084]
private def rIL_v0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083]
private theorem hMF_v0 : cFastB 64 64 30 263 64 64 = 1085 := by decide +kernel
private theorem hsB_v0 : Nat.sqrt 1085 = 32 := by decide +kernel
private theorem hML_v0 : buildCMid 64 64 30 263 (nmin (199 + 1) 64) 0 = cML_v0 := by decide +kernel
private theorem hRL_v0 : buildRInf 64 1085 200 1 = rIL_v0 := by decide +kernel
private theorem hTS_v0 : triStatsFast 199 64 64 30 = (182280, 20954605, 7536410) := by decide +kernel
private theorem hTR_v0_0 : triRankChunk 146 64 64 30 80 120 0 = 838550 := by decide +kernel
private theorem hTR_v0_1 : triRankChunk 146 64 64 30 80 40 838550 = 6383720 := by decide +kernel
private theorem hTR_v0_2 : triRankChunk 146 64 64 30 40 0 6383720 = 7702245 := by decide +kernel
private theorem hTR_v0 : triRankFastB 146 199 64 64 30 = 7702245 := by
  apply triRankFastB_of_chunk
  rw [show 199 + 1 = 80 + 120 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_0]
  rw [show 120 = 80 + 40 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_1]
  exact hTR_v0_2
private theorem hPK_v0_0 : pluckerChunk 199 64 64 30 263 64 32 cML_v0 rIL_v0 1085 40 287 0 0 = (698901, 47545713) := by decide +kernel
private theorem hPK_v0_1 : pluckerChunk 199 64 64 30 263 64 32 cML_v0 rIL_v0 1085 40 247 698901 47545713 = (4026324, 297398266) := by decide +kernel
private theorem hPK_v0_2 : pluckerChunk 199 64 64 30 263 64 32 cML_v0 rIL_v0 1085 40 207 4026324 297398266 = (6645464, 575770126) := by decide +kernel
private theorem hPK_v0_3 : pluckerChunk 199 64 64 30 263 64 32 cML_v0 rIL_v0 1085 40 167 6645464 575770126 = (7553018, 706348263) := by decide +kernel
private theorem hPK_v0_4 : pluckerChunk 199 64 64 30 263 64 32 cML_v0 rIL_v0 1085 40 127 7553018 706348263 = (7572163, 709784144) := by decide +kernel
private theorem hPK_v0_5 : pluckerChunk 199 64 64 30 263 64 32 cML_v0 rIL_v0 1085 40 87 7572163 709784144 = (7572163, 709784144) := by decide +kernel
private theorem hPK_v0_6 : pluckerChunk 199 64 64 30 263 64 32 cML_v0 rIL_v0 1085 40 47 7572163 709784144 = (7572163, 709784144) := by decide +kernel
private theorem hPK_v0_7 : pluckerChunk 199 64 64 30 263 64 32 cML_v0 rIL_v0 1085 40 7 7572163 709784144 = (7572163, 709784144) := by decide +kernel
private theorem hPK_v0_8 : pluckerChunk 199 64 64 30 263 64 32 cML_v0 rIL_v0 1085 7 0 7572163 709784144 = (7572163, 709784144) := by decide +kernel
private theorem hPK_v0 : pluckerUGFast 199 64 64 30 263 64 = (7572163, 709784144) := by
  apply pluckerUGFast_of_chunk hMF_v0 hsB_v0 hML_v0 hRL_v0
  rw [show 64 + 263 = 40 + 287 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_0]
  rw [show 287 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_1]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_2]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_3]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_4]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_5]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_6]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_7]
  exact hPK_v0_8

theorem proof7stage0 :
    skewCheck cell7.lo cell7.hi 25000 4 ⟨146, 199, 64, 64, 30, 64, 129⟩ = true := by
  change skewCheck 1761 2030 25000 4 ⟨146, 199, 64, 64, 30, 64, 129⟩ = true
  exact skewCheck_of_vals hTS_v0 hTR_v0 hPK_z0 hPK_v0 (by decide +kernel)

private def cML_z1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 637, 664, 690, 715, 739, 762, 784, 805, 825, 844, 862, 879, 895, 910, 924, 937, 949, 960, 970, 979, 987, 994, 1000, 1005, 1009, 1012, 1014]
private def rIL_z1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987]
private theorem hMF_z1 : cFastB 62 62 28 255 62 62 = 1015 := by decide +kernel
private theorem hsB_z1 : Nat.sqrt 1015 = 31 := by decide +kernel
private theorem hML_z1 : buildCMid 62 62 28 255 (nmin (193 + 1) 62) 0 = cML_z1 := by decide +kernel
private theorem hRL_z1 : buildRInf 9 1015 200 1 = rIL_z1 := by decide +kernel
private theorem hPK_z1_0 : pluckerChunk 193 62 62 28 255 9 31 cML_z1 rIL_z1 1015 40 277 0 0 = (990451, 12888419) := by decide +kernel
private theorem hPK_z1_1 : pluckerChunk 193 62 62 28 255 9 31 cML_z1 rIL_z1 1015 40 237 990451 12888419 = (5893752, 108556722) := by decide +kernel
private theorem hPK_z1_2 : pluckerChunk 193 62 62 28 255 9 31 cML_z1 rIL_z1 1015 40 197 5893752 108556722 = (10520853, 330661250) := by decide +kernel
private theorem hPK_z1_3 : pluckerChunk 193 62 62 28 255 9 31 cML_z1 rIL_z1 1015 40 157 10520853 330661250 = (13530593, 593070090) := by decide +kernel
private theorem hPK_z1_4 : pluckerChunk 193 62 62 28 255 9 31 cML_z1 rIL_z1 1015 40 117 13530593 593070090 = (14920359, 767170500) := by decide +kernel
private theorem hPK_z1_5 : pluckerChunk 193 62 62 28 255 9 31 cML_z1 rIL_z1 1015 40 77 14920359 767170500 = (15096031, 795029745) := by decide +kernel
private theorem hPK_z1_6 : pluckerChunk 193 62 62 28 255 9 31 cML_z1 rIL_z1 1015 40 37 15096031 795029745 = (15096031, 795029745) := by decide +kernel
private theorem hPK_z1_7 : pluckerChunk 193 62 62 28 255 9 31 cML_z1 rIL_z1 1015 37 0 15096031 795029745 = (15096031, 795029745) := by decide +kernel
private theorem hPK_z1 : pluckerUGFast 193 62 62 28 255 9 = (15096031, 795029745) := by
  apply pluckerUGFast_of_chunk hMF_z1 hsB_z1 hML_z1 hRL_z1
  rw [show 62 + 255 = 40 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_0]
  rw [show 277 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_1]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_2]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_3]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_4]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_5]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_6]
  exact hPK_z1_7
private def cML_v1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 637, 664, 690, 715, 739, 762, 784, 805, 825, 844, 862, 879, 895, 910, 924, 937, 949, 960, 970, 979, 987, 994, 1000, 1005, 1009, 1012, 1014]
private def rIL_v1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972]
private theorem hMF_v1 : cFastB 62 62 28 255 62 62 = 1015 := by decide +kernel
private theorem hsB_v1 : Nat.sqrt 1015 = 31 := by decide +kernel
private theorem hML_v1 : buildCMid 62 62 28 255 (nmin (193 + 1) 62) 0 = cML_v1 := by decide +kernel
private theorem hRL_v1 : buildRInf 45 1015 200 1 = rIL_v1 := by decide +kernel
private theorem hTS_v1 : triStatsFast 193 62 62 28 = (165445, 18442550, 6608665) := by decide +kernel
private theorem hTR_v1_0 : triRankChunk 142 62 62 28 80 114 0 = 822226 := by decide +kernel
private theorem hTR_v1_1 : triRankChunk 142 62 62 28 80 34 822226 = 5995280 := by decide +kernel
private theorem hTR_v1_2 : triRankChunk 142 62 62 28 34 0 5995280 = 6828595 := by decide +kernel
private theorem hTR_v1 : triRankFastB 142 193 62 62 28 = 6828595 := by
  apply triRankFastB_of_chunk
  rw [show 193 + 1 = 80 + 114 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_0]
  rw [show 114 = 80 + 34 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_1]
  exact hTR_v1_2
private theorem hPK_v1_0 : pluckerChunk 193 62 62 28 255 45 31 cML_v1 rIL_v1 1015 40 277 0 0 = (776251, 38054651) := by decide +kernel
private theorem hPK_v1_1 : pluckerChunk 193 62 62 28 255 45 31 cML_v1 rIL_v1 1015 40 237 776251 38054651 = (4421233, 245094133) := by decide +kernel
private theorem hPK_v1_2 : pluckerChunk 193 62 62 28 255 45 31 cML_v1 rIL_v1 1015 40 197 4421233 245094133 = (7365573, 508048133) := by decide +kernel
private theorem hPK_v1_3 : pluckerChunk 193 62 62 28 255 45 31 cML_v1 rIL_v1 1015 40 157 7365573 508048133 = (8687209, 677047024) := by decide +kernel
private theorem hPK_v1_4 : pluckerChunk 193 62 62 28 255 45 31 cML_v1 rIL_v1 1015 40 117 8687209 677047024 = (8803573, 695886057) := by decide +kernel
private theorem hPK_v1_5 : pluckerChunk 193 62 62 28 255 45 31 cML_v1 rIL_v1 1015 40 77 8803573 695886057 = (8803573, 695886057) := by decide +kernel
private theorem hPK_v1_6 : pluckerChunk 193 62 62 28 255 45 31 cML_v1 rIL_v1 1015 40 37 8803573 695886057 = (8803573, 695886057) := by decide +kernel
private theorem hPK_v1_7 : pluckerChunk 193 62 62 28 255 45 31 cML_v1 rIL_v1 1015 37 0 8803573 695886057 = (8803573, 695886057) := by decide +kernel
private theorem hPK_v1 : pluckerUGFast 193 62 62 28 255 45 = (8803573, 695886057) := by
  apply pluckerUGFast_of_chunk hMF_v1 hsB_v1 hML_v1 hRL_v1
  rw [show 62 + 255 = 40 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_0]
  rw [show 277 = 40 + 237 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_1]
  rw [show 237 = 40 + 197 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_2]
  rw [show 197 = 40 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_3]
  rw [show 157 = 40 + 117 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_4]
  rw [show 117 = 40 + 77 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_5]
  rw [show 77 = 40 + 37 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_6]
  exact hPK_v1_7

theorem proof7stage1 :
    skewCheck cell7.lo cell7.hi 25000 9 ⟨142, 193, 62, 62, 28, 45, 137⟩ = true := by
  change skewCheck 1761 2030 25000 9 ⟨142, 193, 62, 62, 28, 45, 137⟩ = true
  exact skewCheck_of_vals hTS_v1 hTR_v1 hPK_z1 hPK_v1 (by decide +kernel)

private def cML_z2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_z2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539, 568, 597, 627, 657, 688, 719, 751, 783, 816, 849, 883, 917]
private theorem hMF_z2 : cFastB 59 59 27 247 59 59 = 924 := by decide +kernel
private theorem hsB_z2 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem hML_z2 : buildCMid 59 59 27 247 (nmin (188 + 1) 59) 0 = cML_z2 := by decide +kernel
private theorem hRL_z2 : buildRInf 13 924 200 1 = rIL_z2 := by decide +kernel
private theorem hPK_z2_0 : pluckerChunk 188 59 59 27 247 13 30 cML_z2 rIL_z2 924 40 266 0 0 = (936901, 15941322) := by decide +kernel
private theorem hPK_z2_1 : pluckerChunk 188 59 59 27 247 13 30 cML_z2 rIL_z2 924 40 226 936901 15941322 = (5277658, 124387697) := by decide +kernel
private theorem hPK_z2_2 : pluckerChunk 188 59 59 27 247 13 30 cML_z2 rIL_z2 924 40 186 5277658 124387697 = (9014934, 338516571) := by decide +kernel
private theorem hPK_z2_3 : pluckerChunk 188 59 59 27 247 13 30 cML_z2 rIL_z2 924 40 146 9014934 338516571 = (11273974, 556684451) := by decide +kernel
private theorem hPK_z2_4 : pluckerChunk 188 59 59 27 247 13 30 cML_z2 rIL_z2 924 40 106 11273974 556684451 = (12078313, 664204027) := by decide +kernel
private theorem hPK_z2_5 : pluckerChunk 188 59 59 27 247 13 30 cML_z2 rIL_z2 924 40 66 12078313 664204027 = (12105784, 668788762) := by decide +kernel
private theorem hPK_z2_6 : pluckerChunk 188 59 59 27 247 13 30 cML_z2 rIL_z2 924 40 26 12105784 668788762 = (12105784, 668788762) := by decide +kernel
private theorem hPK_z2_7 : pluckerChunk 188 59 59 27 247 13 30 cML_z2 rIL_z2 924 26 0 12105784 668788762 = (12105784, 668788762) := by decide +kernel
private theorem hPK_z2 : pluckerUGFast 188 59 59 27 247 13 = (12105784, 668788762) := by
  apply pluckerUGFast_of_chunk hMF_z2 hsB_z2 hML_z2 hRL_z2
  rw [show 59 + 247 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_0]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_1]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_2]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_3]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_4]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_5]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_6]
  exact hPK_z2_7
private def cML_v2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 573, 599, 624, 648, 671, 693, 714, 734, 753, 771, 788, 804, 819, 833, 846, 858, 869, 879, 888, 896, 903, 909, 914, 918, 921, 923]
private def rIL_v2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem hMF_v2 : cFastB 59 59 27 247 59 59 = 924 := by decide +kernel
private theorem hsB_v2 : Nat.sqrt 924 = 30 := by decide +kernel
private theorem hML_v2 : buildCMid 59 59 27 247 (nmin (188 + 1) 59) 0 = cML_v2 := by decide +kernel
private theorem hRL_v2 : buildRInf 37 924 200 1 = rIL_v2 := by decide +kernel
private theorem hTS_v2 : triStatsFast 188 59 59 27 = (147378, 15955324, 5610374) := by decide +kernel
private theorem hTR_v2_0 : triRankChunk 138 59 59 27 80 109 0 = 745757 := by decide +kernel
private theorem hTR_v2_1 : triRankChunk 138 59 59 27 80 29 745757 = 5392536 := by decide +kernel
private theorem hTR_v2_2 : triRankChunk 138 59 59 27 29 0 5392536 = 5918341 := by decide +kernel
private theorem hTR_v2 : triRankFastB 138 188 59 59 27 = 5918341 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 80 + 109 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_0]
  rw [show 109 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_1]
  exact hTR_v2_2
private theorem hPK_v2_0 : pluckerChunk 188 59 59 27 247 37 30 cML_v2 rIL_v2 924 40 266 0 0 = (794101, 32576010) := by decide +kernel
private theorem hPK_v2_1 : pluckerChunk 188 59 59 27 247 37 30 cML_v2 rIL_v2 924 40 226 794101 32576010 = (4336100, 209393532) := by decide +kernel
private theorem hPK_v2_2 : pluckerChunk 188 59 59 27 247 37 30 cML_v2 rIL_v2 924 40 186 4336100 209393532 = (7085660, 440086292) := by decide +kernel
private theorem hPK_v2_3 : pluckerChunk 188 59 59 27 247 37 30 cML_v2 rIL_v2 924 40 146 7085660 440086292 = (8357230, 595853657) := by decide +kernel
private theorem hPK_v2_4 : pluckerChunk 188 59 59 27 247 37 30 cML_v2 rIL_v2 924 40 106 8357230 595853657 = (8484071, 615669403) := by decide +kernel
private theorem hPK_v2_5 : pluckerChunk 188 59 59 27 247 37 30 cML_v2 rIL_v2 924 40 66 8484071 615669403 = (8484071, 615669403) := by decide +kernel
private theorem hPK_v2_6 : pluckerChunk 188 59 59 27 247 37 30 cML_v2 rIL_v2 924 40 26 8484071 615669403 = (8484071, 615669403) := by decide +kernel
private theorem hPK_v2_7 : pluckerChunk 188 59 59 27 247 37 30 cML_v2 rIL_v2 924 26 0 8484071 615669403 = (8484071, 615669403) := by decide +kernel
private theorem hPK_v2 : pluckerUGFast 188 59 59 27 247 37 = (8484071, 615669403) := by
  apply pluckerUGFast_of_chunk hMF_v2 hsB_v2 hML_v2 hRL_v2
  rw [show 59 + 247 = 40 + 266 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_0]
  rw [show 266 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_1]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_2]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_3]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_4]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_5]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_6]
  exact hPK_v2_7

theorem proof7stage2 :
    skewCheck cell7.lo cell7.hi 25000 13 ⟨138, 188, 59, 59, 27, 37, 151⟩ = true := by
  change skewCheck 1761 2030 25000 13 ⟨138, 188, 59, 59, 27, 37, 151⟩ = true
  exact skewCheck_of_vals hTS_v2 hTR_v2 hPK_z2 hPK_v2 (by decide +kernel)

private def cML_z3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 485, 510, 534, 557, 579, 600, 620, 639, 657, 674, 690, 705, 719, 732, 744, 755, 765, 774, 782, 789, 795, 800, 804, 807, 809]
private def rIL_z3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741, 774, 807]
private theorem hMF_z3 : cFastB 55 55 26 228 55 55 = 810 := by decide +kernel
private theorem hsB_z3 : Nat.sqrt 810 = 28 := by decide +kernel
private theorem hML_z3 : buildCMid 55 55 26 228 (nmin (173 + 1) 55) 0 = cML_z3 := by decide +kernel
private theorem hRL_z3 : buildRInf 14 810 200 1 = rIL_z3 := by decide +kernel
private theorem hPK_z3_0 : pluckerChunk 173 55 55 26 228 14 28 cML_z3 rIL_z3 810 40 243 0 0 = (841701, 15167199) := by decide +kernel
private theorem hPK_z3_1 : pluckerChunk 173 55 55 26 228 14 28 cML_z3 rIL_z3 810 40 203 841701 15167199 = (4345973, 112411864) := by decide +kernel
private theorem hPK_z3_2 : pluckerChunk 173 55 55 26 228 14 28 cML_z3 rIL_z3 810 40 163 4345973 112411864 = (7026213, 279815204) := by decide +kernel
private theorem hPK_z3_3 : pluckerChunk 173 55 55 26 228 14 28 cML_z3 rIL_z3 810 40 123 7026213 279815204 = (8410453, 419933688) := by decide +kernel
private theorem hPK_z3_4 : pluckerChunk 173 55 55 26 228 14 28 cML_z3 rIL_z3 810 40 83 8410453 419933688 = (8654701, 452966446) := by decide +kernel
private theorem hPK_z3_5 : pluckerChunk 173 55 55 26 228 14 28 cML_z3 rIL_z3 810 40 43 8654701 452966446 = (8654701, 452966446) := by decide +kernel
private theorem hPK_z3_6 : pluckerChunk 173 55 55 26 228 14 28 cML_z3 rIL_z3 810 40 3 8654701 452966446 = (8654701, 452966446) := by decide +kernel
private theorem hPK_z3_7 : pluckerChunk 173 55 55 26 228 14 28 cML_z3 rIL_z3 810 3 0 8654701 452966446 = (8654701, 452966446) := by decide +kernel
private theorem hPK_z3 : pluckerUGFast 173 55 55 26 228 14 = (8654701, 452966446) := by
  apply pluckerUGFast_of_chunk hMF_z3 hsB_z3 hML_z3 hRL_z3
  rw [show 55 + 228 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_0]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_1]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_2]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_3]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_4]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_5]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_6]
  exact hPK_z3_7
private def cML_v3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 485, 510, 534, 557, 579, 600, 620, 639, 657, 674, 690, 705, 719, 732, 744, 755, 765, 774, 782, 789, 795, 800, 804, 807, 809]
private def rIL_v3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 720, 765]
private theorem hMF_v3 : cFastB 55 55 26 228 55 55 = 810 := by decide +kernel
private theorem hsB_v3 : Nat.sqrt 810 = 28 := by decide +kernel
private theorem hML_v3 : buildCMid 55 55 26 228 (nmin (173 + 1) 55) 0 = cML_v3 := by decide +kernel
private theorem hRL_v3 : buildRInf 29 810 200 1 = rIL_v3 := by decide +kernel
private theorem hTS_v3 : triStatsFast 173 55 55 26 = (118665, 11841255, 4216176) := by decide +kernel
private theorem hTR_v3_0 : triRankChunk 127 55 55 26 80 94 0 = 723764 := by decide +kernel
private theorem hTR_v3_1 : triRankChunk 127 55 55 26 80 14 723764 = 4312690 := by decide +kernel
private theorem hTR_v3_2 : triRankChunk 127 55 55 26 14 0 4312690 = 4378350 := by decide +kernel
private theorem hTR_v3 : triRankFastB 127 173 55 55 26 = 4378350 := by
  apply triRankFastB_of_chunk
  rw [show 173 + 1 = 80 + 94 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_0]
  rw [show 94 = 80 + 14 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_1]
  exact hTR_v3_2
private theorem hPK_v3_0 : pluckerChunk 173 55 55 26 228 29 28 cML_v3 rIL_v3 810 40 243 0 0 = (752451, 24849879) := by decide +kernel
private theorem hPK_v3_1 : pluckerChunk 173 55 55 26 228 29 28 cML_v3 rIL_v3 810 40 203 752451 24849879 = (3789579, 157167170) := by decide +kernel
private theorem hPK_v3_2 : pluckerChunk 173 55 55 26 228 29 28 cML_v3 rIL_v3 810 40 163 3789579 157167170 = (5924979, 326167070) := by decide +kernel
private theorem hPK_v3_3 : pluckerChunk 173 55 55 26 228 29 28 cML_v3 rIL_v3 810 40 123 5924979 326167070 = (6768475, 424818427) := by decide +kernel
private theorem hPK_v3_4 : pluckerChunk 173 55 55 26 228 29 28 cML_v3 rIL_v3 810 40 83 6768475 424818427 = (6802794, 429981326) := by decide +kernel
private theorem hPK_v3_5 : pluckerChunk 173 55 55 26 228 29 28 cML_v3 rIL_v3 810 40 43 6802794 429981326 = (6802794, 429981326) := by decide +kernel
private theorem hPK_v3_6 : pluckerChunk 173 55 55 26 228 29 28 cML_v3 rIL_v3 810 40 3 6802794 429981326 = (6802794, 429981326) := by decide +kernel
private theorem hPK_v3_7 : pluckerChunk 173 55 55 26 228 29 28 cML_v3 rIL_v3 810 3 0 6802794 429981326 = (6802794, 429981326) := by decide +kernel
private theorem hPK_v3 : pluckerUGFast 173 55 55 26 228 29 = (6802794, 429981326) := by
  apply pluckerUGFast_of_chunk hMF_v3 hsB_v3 hML_v3 hRL_v3
  rw [show 55 + 228 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_0]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_1]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_2]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_3]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_4]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_5]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_6]
  exact hPK_v3_7

theorem proof7stage3 :
    skewCheck cell7.lo cell7.hi 25000 14 ⟨127, 173, 55, 55, 26, 29, 149⟩ = true := by
  change skewCheck 1761 2030 25000 14 ⟨127, 173, 55, 55, 26, 29, 149⟩ = true
  exact skewCheck_of_vals hTS_v3 hTR_v3 hPK_z3 hPK_v3 (by decide +kernel)

private def cML_z4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_z4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748]
private theorem hMF_z4 : cFastB 53 53 24 222 53 53 = 750 := by decide +kernel
private theorem hsB_z4 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem hML_z4 : buildCMid 53 53 24 222 (nmin (169 + 1) 53) 0 = cML_z4 := by decide +kernel
private theorem hRL_z4 : buildRInf 16 750 200 1 = rIL_z4 := by decide +kernel
private theorem hPK_z4_0 : pluckerChunk 169 53 53 24 222 16 27 cML_z4 rIL_z4 750 40 235 0 0 = (806001, 16137567) := by decide +kernel
private theorem hPK_z4_1 : pluckerChunk 169 53 53 24 222 16 27 cML_z4 rIL_z4 750 40 195 806001 16137567 = (3940799, 113336330) := by decide +kernel
private theorem hPK_z4_2 : pluckerChunk 169 53 53 24 222 16 27 cML_z4 rIL_z4 750 40 155 3940799 113336330 = (6193919, 264278670) := by decide +kernel
private theorem hPK_z4_3 : pluckerChunk 169 53 53 24 222 16 27 cML_z4 rIL_z4 750 40 115 6193919 264278670 = (7247189, 375287472) := by decide +kernel
private theorem hPK_z4_4 : pluckerChunk 169 53 53 24 222 16 27 cML_z4 rIL_z4 750 40 75 7247189 375287472 = (7359167, 390781781) := by decide +kernel
private theorem hPK_z4_5 : pluckerChunk 169 53 53 24 222 16 27 cML_z4 rIL_z4 750 40 35 7359167 390781781 = (7359167, 390781781) := by decide +kernel
private theorem hPK_z4_6 : pluckerChunk 169 53 53 24 222 16 27 cML_z4 rIL_z4 750 35 0 7359167 390781781 = (7359167, 390781781) := by decide +kernel
private theorem hPK_z4 : pluckerUGFast 169 53 53 24 222 16 = (7359167, 390781781) := by
  apply pluckerUGFast_of_chunk hMF_z4 hsB_z4 hML_z4 hRL_z4
  rw [show 53 + 222 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_0]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_1]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_2]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_3]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_4]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_5]
  exact hPK_z4_6
private def cML_v4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_v4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 506, 544, 582, 621, 660, 700, 740]
private theorem hMF_v4 : cFastB 53 53 24 222 53 53 = 750 := by decide +kernel
private theorem hsB_v4 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem hML_v4 : buildCMid 53 53 24 222 (nmin (169 + 1) 53) 0 = cML_v4 := by decide +kernel
private theorem hRL_v4 : buildRInf 24 750 200 1 = rIL_v4 := by decide +kernel
private theorem hTS_v4 : triStatsFast 169 53 53 24 = (107625, 10472750, 3675275) := by decide +kernel
private theorem hTR_v4_0 : triRankChunk 124 53 53 24 80 90 0 = 679605 := by decide +kernel
private theorem hTR_v4_1 : triRankChunk 124 53 53 24 80 10 679605 = 3858975 := by decide +kernel
private theorem hTR_v4_2 : triRankChunk 124 53 53 24 10 0 3858975 = 3884770 := by decide +kernel
private theorem hTR_v4 : triRankFastB 124 169 53 53 24 = 3884770 := by
  apply triRankFastB_of_chunk
  rw [show 169 + 1 = 80 + 90 by decide, triRankChunk_add, Nat.zero_add, hTR_v4_0]
  rw [show 90 = 80 + 10 by decide, triRankChunk_add, Nat.zero_add, hTR_v4_1]
  exact hTR_v4_2
private theorem hPK_v4_0 : pluckerChunk 169 53 53 24 222 24 27 cML_v4 rIL_v4 750 40 235 0 0 = (758401, 21254063) := by decide +kernel
private theorem hPK_v4_1 : pluckerChunk 169 53 53 24 222 24 27 cML_v4 rIL_v4 750 40 195 758401 21254063 = (3655752, 135654364) := by decide +kernel
private theorem hPK_v4_2 : pluckerChunk 169 53 53 24 222 24 27 cML_v4 rIL_v4 750 40 155 3655752 135654364 = (5640752, 286205464) := by decide +kernel
private theorem hPK_v4_3 : pluckerChunk 169 53 53 24 222 24 27 cML_v4 rIL_v4 750 40 115 5640752 286205464 = (6428916, 375752335) := by decide +kernel
private theorem hPK_v4_4 : pluckerChunk 169 53 53 24 222 24 27 cML_v4 rIL_v4 750 40 75 6428916 375752335 = (6461412, 380523536) := by decide +kernel
private theorem hPK_v4_5 : pluckerChunk 169 53 53 24 222 24 27 cML_v4 rIL_v4 750 40 35 6461412 380523536 = (6461412, 380523536) := by decide +kernel
private theorem hPK_v4_6 : pluckerChunk 169 53 53 24 222 24 27 cML_v4 rIL_v4 750 35 0 6461412 380523536 = (6461412, 380523536) := by decide +kernel
private theorem hPK_v4 : pluckerUGFast 169 53 53 24 222 24 = (6461412, 380523536) := by
  apply pluckerUGFast_of_chunk hMF_v4 hsB_v4 hML_v4 hRL_v4
  rw [show 53 + 222 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_0]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_1]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_2]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_3]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_4]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_5]
  exact hPK_v4_6

theorem proof7stage4 :
    skewCheck cell7.lo cell7.hi 25000 16 ⟨124, 169, 53, 53, 24, 24, 149⟩ = true := by
  change skewCheck 1761 2030 25000 16 ⟨124, 169, 53, 53, 24, 24, 149⟩ = true
  exact skewCheck_of_vals hTS_v4 hTR_v4 hPK_z4 hPK_v4 (by decide +kernel)

private def cML_z5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 454, 478, 501, 523, 544, 564, 583, 601, 618, 634, 649, 663, 676, 688, 699, 709, 718, 726, 733, 739, 744, 748, 751, 753]
private def rIL_z5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655, 690, 726]
private theorem hMF_z5 : cFastB 53 53 25 222 53 53 = 754 := by decide +kernel
private theorem hsB_z5 : Nat.sqrt 754 = 27 := by decide +kernel
private theorem hML_z5 : buildCMid 53 53 25 222 (nmin (169 + 1) 53) 0 = cML_z5 := by decide +kernel
private theorem hRL_z5 : buildRInf 19 754 200 1 = rIL_z5 := by decide +kernel
private theorem hPK_z5_0 : pluckerChunk 169 53 53 25 222 19 27 cML_z5 rIL_z5 754 40 235 0 0 = (788151, 18145503) := by decide +kernel
private theorem hPK_z5_1 : pluckerChunk 169 53 53 25 222 19 27 cML_z5 rIL_z5 754 40 195 788151 18145503 = (3844761, 122784547) := by decide +kernel
private theorem hPK_z5_2 : pluckerChunk 169 53 53 25 222 19 27 cML_z5 rIL_z5 754 40 155 3844761 122784547 = (6005281, 274964967) := by decide +kernel
private theorem hPK_z5_3 : pluckerChunk 169 53 53 25 222 19 27 cML_z5 rIL_z5 754 40 115 6005281 274964967 = (6960026, 378686519) := by decide +kernel
private theorem hPK_z5_4 : pluckerChunk 169 53 53 25 222 19 27 cML_z5 rIL_z5 754 40 75 6960026 378686519 = (7034502, 389224628) := by decide +kernel
private theorem hPK_z5_5 : pluckerChunk 169 53 53 25 222 19 27 cML_z5 rIL_z5 754 40 35 7034502 389224628 = (7034502, 389224628) := by decide +kernel
private theorem hPK_z5_6 : pluckerChunk 169 53 53 25 222 19 27 cML_z5 rIL_z5 754 35 0 7034502 389224628 = (7034502, 389224628) := by decide +kernel
private theorem hPK_z5 : pluckerUGFast 169 53 53 25 222 19 = (7034502, 389224628) := by
  apply pluckerUGFast_of_chunk hMF_z5 hsB_z5 hML_z5 hRL_z5
  rw [show 53 + 222 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_0]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_1]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_2]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_3]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_4]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_5]
  exact hPK_z5_6
private def cML_v5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 454, 478, 501, 523, 544, 564, 583, 601, 618, 634, 649, 663, 676, 688, 699, 709, 718, 726, 733, 739, 744, 748, 751, 753]
private def rIL_v5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713, 751]
private theorem hMF_v5 : cFastB 53 53 25 222 53 53 = 754 := by decide +kernel
private theorem hsB_v5 : Nat.sqrt 754 = 27 := by decide +kernel
private theorem hML_v5 : buildCMid 53 53 25 222 (nmin (169 + 1) 53) 0 = cML_v5 := by decide +kernel
private theorem hRL_v5 : buildRInf 21 754 200 1 = rIL_v5 := by decide +kernel
private theorem hTS_v5 : triStatsFast 169 53 53 25 = (108199, 10528856, 3704831) := by decide +kernel
private theorem hTR_v5_0 : triRankChunk 124 53 53 25 80 90 0 = 683295 := by decide +kernel
private theorem hTR_v5_1 : triRankChunk 124 53 53 25 80 10 683295 = 3879495 := by decide +kernel
private theorem hTR_v5_2 : triRankChunk 124 53 53 25 10 0 3879495 = 3905290 := by decide +kernel
private theorem hTR_v5 : triRankFastB 124 169 53 53 25 = 3905290 := by
  apply triRankFastB_of_chunk
  rw [show 169 + 1 = 80 + 90 by decide, triRankChunk_add, Nat.zero_add, hTR_v5_0]
  rw [show 90 = 80 + 10 by decide, triRankChunk_add, Nat.zero_add, hTR_v5_1]
  exact hTR_v5_2
private theorem hPK_v5_0 : pluckerChunk 169 53 53 25 222 21 27 cML_v5 rIL_v5 754 40 235 0 0 = (776251, 19424627) := by decide +kernel
private theorem hPK_v5_1 : pluckerChunk 169 53 53 25 222 21 27 cML_v5 rIL_v5 754 40 195 776251 19424627 = (3773332, 128372048) := by decide +kernel
private theorem hPK_v5_2 : pluckerChunk 169 53 53 25 222 21 27 cML_v5 rIL_v5 754 40 155 3773332 128372048 = (5866772, 280439308) := by decide +kernel
private theorem hPK_v5_3 : pluckerChunk 169 53 53 25 222 21 27 cML_v5 rIL_v5 754 40 115 5866772 280439308 = (6755108, 378764744) := by decide +kernel
private theorem hPK_v5_4 : pluckerChunk 169 53 53 25 222 21 27 cML_v5 rIL_v5 754 40 75 6755108 378764744 = (6809976, 386643700) := by decide +kernel
private theorem hPK_v5_5 : pluckerChunk 169 53 53 25 222 21 27 cML_v5 rIL_v5 754 40 35 6809976 386643700 = (6809976, 386643700) := by decide +kernel
private theorem hPK_v5_6 : pluckerChunk 169 53 53 25 222 21 27 cML_v5 rIL_v5 754 35 0 6809976 386643700 = (6809976, 386643700) := by decide +kernel
private theorem hPK_v5 : pluckerUGFast 169 53 53 25 222 21 = (6809976, 386643700) := by
  apply pluckerUGFast_of_chunk hMF_v5 hsB_v5 hML_v5 hRL_v5
  rw [show 53 + 222 = 40 + 235 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_0]
  rw [show 235 = 40 + 195 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_1]
  rw [show 195 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_2]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_3]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_4]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_5]
  exact hPK_v5_6

theorem proof7stage5 :
    skewCheck cell7.lo cell7.hi 25000 19 ⟨124, 169, 53, 53, 25, 21, 153⟩ = true := by
  change skewCheck 1761 2030 25000 19 ⟨124, 169, 53, 53, 25, 21, 153⟩ = true
  exact skewCheck_of_vals hTS_v5 hTR_v5 hPK_z5 hPK_v5 (by decide +kernel)

private def cML_z6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 472, 492, 511, 529, 546, 562, 577, 591, 604, 616, 627, 637, 646, 654, 661, 667, 672, 676, 679, 681]
private def rIL_z6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676]
private theorem hMF_z6 : cFastB 51 51 21 215 51 51 = 682 := by decide +kernel
private theorem hsB_z6 : Nat.sqrt 682 = 26 := by decide +kernel
private theorem hML_z6 : buildCMid 51 51 21 215 (nmin (164 + 1) 51) 0 = cML_z6 := by decide +kernel
private theorem hRL_z6 : buildRInf 21 682 200 1 = rIL_z6 := by decide +kernel
private theorem hPK_z6_0 : pluckerChunk 164 51 51 21 215 21 26 cML_z6 rIL_z6 682 40 226 0 0 = (746501, 18681682) := by decide +kernel
private theorem hPK_z6_1 : pluckerChunk 164 51 51 21 215 21 26 cML_z6 rIL_z6 682 40 186 746501 18681682 = (3378726, 117562532) := by decide +kernel
private theorem hPK_z6_2 : pluckerChunk 164 51 51 21 215 21 26 cML_z6 rIL_z6 682 40 146 3378726 117562532 = (5105046, 246410432) := by decide +kernel
private theorem hPK_z6_3 : pluckerChunk 164 51 51 21 215 21 26 cML_z6 rIL_z6 682 40 106 5105046 246410432 = (5745386, 318145164) := by decide +kernel
private theorem hPK_z6_4 : pluckerChunk 164 51 51 21 215 21 26 cML_z6 rIL_z6 682 40 66 5745386 318145164 = (5762052, 320569487) := by decide +kernel
private theorem hPK_z6_5 : pluckerChunk 164 51 51 21 215 21 26 cML_z6 rIL_z6 682 40 26 5762052 320569487 = (5762052, 320569487) := by decide +kernel
private theorem hPK_z6_6 : pluckerChunk 164 51 51 21 215 21 26 cML_z6 rIL_z6 682 26 0 5762052 320569487 = (5762052, 320569487) := by decide +kernel
private theorem hPK_z6 : pluckerUGFast 164 51 51 21 215 21 = (5762052, 320569487) := by
  apply pluckerUGFast_of_chunk hMF_z6 hsB_z6 hML_z6 hRL_z6
  rw [show 51 + 215 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_0]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_1]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_2]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_3]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_4]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_5]
  exact hPK_z6_6
private def cML_v6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 472, 492, 511, 529, 546, 562, 577, 591, 604, 616, 627, 637, 646, 654, 661, 667, 672, 676, 679, 681]
private def rIL_v6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597, 630, 663]
private theorem hMF_v6 : cFastB 51 51 21 215 51 51 = 682 := by decide +kernel
private theorem hsB_v6 : Nat.sqrt 682 = 26 := by decide +kernel
private theorem hML_v6 : buildCMid 51 51 21 215 (nmin (164 + 1) 51) 0 = cML_v6 := by decide +kernel
private theorem hRL_v6 : buildRInf 17 682 200 1 = rIL_v6 := by decide +kernel
private theorem hTS_v6 : triStatsFast 164 51 51 21 = (95139, 8973415, 3095939) := by decide +kernel
private theorem hTR_v6_0 : triRankChunk 120 51 51 21 80 85 0 = 627760 := by decide +kernel
private theorem hTR_v6_1 : triRankChunk 120 51 51 21 80 5 627760 = 3313725 := by decide +kernel
private theorem hTR_v6_2 : triRankChunk 120 51 51 21 5 0 3313725 = 3317820 := by decide +kernel
private theorem hTR_v6 : triRankFastB 120 164 51 51 21 = 3317820 := by
  apply triRankFastB_of_chunk
  rw [show 164 + 1 = 80 + 85 by decide, triRankChunk_add, Nat.zero_add, hTR_v6_0]
  rw [show 85 = 80 + 5 by decide, triRankChunk_add, Nat.zero_add, hTR_v6_1]
  exact hTR_v6_2
private theorem hPK_v6_0 : pluckerChunk 164 51 51 21 215 17 26 cML_v6 rIL_v6 682 40 226 0 0 = (770301, 16194834) := by decide +kernel
private theorem hPK_v6_1 : pluckerChunk 164 51 51 21 215 17 26 cML_v6 rIL_v6 682 40 186 770301 16194834 = (3513294, 107585446) := by decide +kernel
private theorem hPK_v6_2 : pluckerChunk 164 51 51 21 215 17 26 cML_v6 rIL_v6 682 40 146 3513294 107585446 = (5361094, 237375026) := by decide +kernel
private theorem hPK_v6_3 : pluckerChunk 164 51 51 21 215 17 26 cML_v6 rIL_v6 682 40 106 5361094 237375026 = (6119479, 319333215) := by decide +kernel
private theorem hPK_v6_4 : pluckerChunk 164 51 51 21 215 17 26 cML_v6 rIL_v6 682 40 66 6119479 319333215 = (6158534, 324833277) := by decide +kernel
private theorem hPK_v6_5 : pluckerChunk 164 51 51 21 215 17 26 cML_v6 rIL_v6 682 40 26 6158534 324833277 = (6158534, 324833277) := by decide +kernel
private theorem hPK_v6_6 : pluckerChunk 164 51 51 21 215 17 26 cML_v6 rIL_v6 682 26 0 6158534 324833277 = (6158534, 324833277) := by decide +kernel
private theorem hPK_v6 : pluckerUGFast 164 51 51 21 215 17 = (6158534, 324833277) := by
  apply pluckerUGFast_of_chunk hMF_v6 hsB_v6 hML_v6 hRL_v6
  rw [show 51 + 215 = 40 + 226 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_0]
  rw [show 226 = 40 + 186 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_1]
  rw [show 186 = 40 + 146 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_2]
  rw [show 146 = 40 + 106 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_3]
  rw [show 106 = 40 + 66 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_4]
  rw [show 66 = 40 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_5]
  exact hPK_v6_6

theorem proof7stage6 :
    skewCheck cell7.lo cell7.hi 25000 21 ⟨120, 164, 51, 51, 21, 17, 161⟩ = true := by
  change skewCheck 1761 2030 25000 21 ⟨120, 164, 51, 51, 21, 17, 161⟩ = true
  exact skewCheck_of_vals hTS_v6 hTR_v6 hPK_z6 hPK_v6 (by decide +kernel)

private def cML_z7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 419, 438, 456, 473, 489, 504, 518, 531, 543, 554, 564, 573, 581, 588, 594, 599, 603, 606, 608]
private def rIL_z7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595]
private theorem hMF_z7 : cFastB 48 48 20 204 48 48 = 609 := by decide +kernel
private theorem hsB_z7 : Nat.sqrt 609 = 24 := by decide +kernel
private theorem hML_z7 : buildCMid 48 48 20 204 (nmin (156 + 1) 48) 0 = cML_z7 := by decide +kernel
private theorem hRL_z7 : buildRInf 20 609 200 1 = rIL_z7 := by decide +kernel
private theorem hPK_z7_0 : pluckerChunk 156 48 48 20 204 20 24 cML_z7 rIL_z7 609 40 212 0 0 = (704851, 16936708) := by decide +kernel
private theorem hPK_z7_1 : pluckerChunk 156 48 48 20 204 20 24 cML_z7 rIL_z7 609 40 172 704851 16936708 = (2931737, 101852539) := by decide +kernel
private theorem hPK_z7_2 : pluckerChunk 156 48 48 20 204 20 24 cML_z7 rIL_z7 609 40 132 2931737 101852539 = (4275317, 203911419) := by decide +kernel
private theorem hPK_z7_3 : pluckerChunk 156 48 48 20 204 20 24 cML_z7 rIL_z7 609 40 92 4275317 203911419 = (4665228, 247533460) := by decide +kernel
private theorem hPK_z7_4 : pluckerChunk 156 48 48 20 204 20 24 cML_z7 rIL_z7 609 40 52 4665228 247533460 = (4666127, 247666281) := by decide +kernel
private theorem hPK_z7_5 : pluckerChunk 156 48 48 20 204 20 24 cML_z7 rIL_z7 609 40 12 4666127 247666281 = (4666127, 247666281) := by decide +kernel
private theorem hPK_z7_6 : pluckerChunk 156 48 48 20 204 20 24 cML_z7 rIL_z7 609 12 0 4666127 247666281 = (4666127, 247666281) := by decide +kernel
private theorem hPK_z7 : pluckerUGFast 156 48 48 20 204 20 = (4666127, 247666281) := by
  apply pluckerUGFast_of_chunk hMF_z7 hsB_z7 hML_z7 hRL_z7
  rw [show 48 + 204 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_0]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_1]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_2]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_3]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_4]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_z7_5]
  exact hPK_z7_6
private def cML_v7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 419, 438, 456, 473, 489, 504, 518, 531, 543, 554, 564, 573, 581, 588, 594, 599, 603, 606, 608]
private def rIL_v7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601]
private theorem hMF_v7 : cFastB 48 48 20 204 48 48 = 609 := by decide +kernel
private theorem hsB_v7 : Nat.sqrt 609 = 24 := by decide +kernel
private theorem hML_v7 : buildCMid 48 48 20 204 (nmin (156 + 1) 48) 0 = cML_v7 := by decide +kernel
private theorem hRL_v7 : buildRInf 15 609 200 1 = rIL_v7 := by decide +kernel
private theorem hTS_v7 : triStatsFast 156 48 48 20 = (80997, 7257250, 2484118) := by decide +kernel
private theorem hTR_v7_0 : triRankChunk 114 48 48 20 80 77 0 = 586173 := by decide +kernel
private theorem hTR_v7_1 : triRankChunk 114 48 48 20 77 0 586173 = 2684706 := by decide +kernel
private theorem hTR_v7 : triRankFastB 114 156 48 48 20 = 2684706 := by
  apply triRankFastB_of_chunk
  rw [show 156 + 1 = 80 + 77 by decide, triRankChunk_add, Nat.zero_add, hTR_v7_0]
  exact hTR_v7_1
private theorem hPK_v7_0 : pluckerChunk 156 48 48 20 204 15 24 cML_v7 rIL_v7 609 40 212 0 0 = (734601, 13976898) := by decide +kernel
private theorem hPK_v7_1 : pluckerChunk 156 48 48 20 204 15 24 cML_v7 rIL_v7 609 40 172 734601 13976898 = (3089852, 91135109) := by decide +kernel
private theorem hPK_v7_2 : pluckerChunk 156 48 48 20 204 15 24 cML_v7 rIL_v7 609 40 132 3089852 91135109 = (4570512, 195431549) := by decide +kernel
private theorem hPK_v7_3 : pluckerChunk 156 48 48 20 204 15 24 cML_v7 rIL_v7 609 40 92 4570512 195431549 = (5084912, 250613769) := by decide +kernel
private theorem hPK_v7_4 : pluckerChunk 156 48 48 20 204 15 24 cML_v7 rIL_v7 609 40 52 5084912 250613769 = (5093982, 251886933) := by decide +kernel
private theorem hPK_v7_5 : pluckerChunk 156 48 48 20 204 15 24 cML_v7 rIL_v7 609 40 12 5093982 251886933 = (5093982, 251886933) := by decide +kernel
private theorem hPK_v7_6 : pluckerChunk 156 48 48 20 204 15 24 cML_v7 rIL_v7 609 12 0 5093982 251886933 = (5093982, 251886933) := by decide +kernel
private theorem hPK_v7 : pluckerUGFast 156 48 48 20 204 15 = (5093982, 251886933) := by
  apply pluckerUGFast_of_chunk hMF_v7 hsB_v7 hML_v7 hRL_v7
  rw [show 48 + 204 = 40 + 212 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_0]
  rw [show 212 = 40 + 172 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_1]
  rw [show 172 = 40 + 132 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_2]
  rw [show 132 = 40 + 92 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_3]
  rw [show 92 = 40 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_4]
  rw [show 52 = 40 + 12 by decide, pluckerChunk_add, Nat.zero_add, hPK_v7_5]
  exact hPK_v7_6

theorem proof7stage7 :
    skewCheck cell7.lo cell7.hi 25000 20 ⟨114, 156, 48, 48, 20, 15, 159⟩ = true := by
  change skewCheck 1761 2030 25000 20 ⟨114, 156, 48, 48, 20, 15, 159⟩ = true
  exact skewCheck_of_vals hTS_v7 hTR_v7 hPK_z7 hPK_v7 (by decide +kernel)

private def cML_z8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 377, 396, 414, 431, 447, 462, 476, 489, 501, 512, 522, 531, 539, 546, 552, 557, 561, 564, 566]
private def rIL_z8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560]
private theorem hMF_z8 : cFastB 46 46 20 196 46 46 = 567 := by decide +kernel
private theorem hsB_z8 : Nat.sqrt 567 = 23 := by decide +kernel
private theorem hML_z8 : buildCMid 46 46 20 196 (nmin (150 + 1) 46) 0 = cML_z8 := by decide +kernel
private theorem hRL_z8 : buildRInf 20 567 200 1 = rIL_z8 := by decide +kernel
private theorem hPK_z8_0 : pluckerChunk 150 46 46 20 196 20 23 cML_z8 rIL_z8 567 40 202 0 0 = (669151, 16080874) := by decide +kernel
private theorem hPK_z8_1 : pluckerChunk 150 46 46 20 196 20 23 cML_z8 rIL_z8 567 40 162 669151 16080874 = (2624730, 92772603) := by decide +kernel
private theorem hPK_z8_2 : pluckerChunk 150 46 46 20 196 20 23 cML_z8 rIL_z8 567 40 122 2624730 92772603 = (3723310, 177760863) := by decide +kernel
private theorem hPK_z8_3 : pluckerChunk 150 46 46 20 196 20 23 cML_z8 rIL_z8 567 40 82 3723310 177760863 = (3964957, 204749518) := by decide +kernel
private theorem hPK_z8_4 : pluckerChunk 150 46 46 20 196 20 23 cML_z8 rIL_z8 567 40 42 3964957 204749518 = (3964957, 204749518) := by decide +kernel
private theorem hPK_z8_5 : pluckerChunk 150 46 46 20 196 20 23 cML_z8 rIL_z8 567 40 2 3964957 204749518 = (3964957, 204749518) := by decide +kernel
private theorem hPK_z8_6 : pluckerChunk 150 46 46 20 196 20 23 cML_z8 rIL_z8 567 2 0 3964957 204749518 = (3964957, 204749518) := by decide +kernel
private theorem hPK_z8 : pluckerUGFast 150 46 46 20 196 20 = (3964957, 204749518) := by
  apply pluckerUGFast_of_chunk hMF_z8 hsB_z8 hML_z8 hRL_z8
  rw [show 46 + 196 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_0]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_1]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_2]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_3]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_4]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_z8_5]
  exact hPK_z8_6
private def cML_v8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 377, 396, 414, 431, 447, 462, 476, 489, 501, 512, 522, 531, 539, 546, 552, 557, 561, 564, 566]
private def rIL_v8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555]
private theorem hMF_v8 : cFastB 46 46 20 196 46 46 = 567 := by decide +kernel
private theorem hsB_v8 : Nat.sqrt 567 = 23 := by decide +kernel
private theorem hML_v8 : buildCMid 46 46 20 196 (nmin (150 + 1) 46) 0 = cML_v8 := by decide +kernel
private theorem hRL_v8 : buildRInf 14 567 200 1 = rIL_v8 := by decide +kernel
private theorem hTS_v8 : triStatsFast 150 46 46 20 = (72576, 6250230, 2142700) := by decide +kernel
private theorem hTR_v8_0 : triRankChunk 110 46 46 20 80 71 0 = 577941 := by decide +kernel
private theorem hTR_v8_1 : triRankChunk 110 46 46 20 71 0 577941 = 2333817 := by decide +kernel
private theorem hTR_v8 : triRankFastB 110 150 46 46 20 = 2333817 := by
  apply triRankFastB_of_chunk
  rw [show 150 + 1 = 80 + 71 by decide, triRankChunk_add, Nat.zero_add, hTR_v8_0]
  exact hTR_v8_1
private theorem hPK_v8_0 : pluckerChunk 150 46 46 20 196 14 23 cML_v8 rIL_v8 567 40 202 0 0 = (704851, 12707602) := by decide +kernel
private theorem hPK_v8_1 : pluckerChunk 150 46 46 20 196 14 23 cML_v8 rIL_v8 567 40 162 704851 12707602 = (2806233, 81529989) := by decide +kernel
private theorem hPK_v8_2 : pluckerChunk 150 46 46 20 196 14 23 cML_v8 rIL_v8 567 40 122 2806233 81529989 = (4057853, 170138049) := by decide +kernel
private theorem hPK_v8_3 : pluckerChunk 150 46 46 20 196 14 23 cML_v8 rIL_v8 567 40 82 4057853 170138049 = (4422679, 209005463) := by decide +kernel
private theorem hPK_v8_4 : pluckerChunk 150 46 46 20 196 14 23 cML_v8 rIL_v8 567 40 42 4422679 209005463 = (4423935, 209182572) := by decide +kernel
private theorem hPK_v8_5 : pluckerChunk 150 46 46 20 196 14 23 cML_v8 rIL_v8 567 40 2 4423935 209182572 = (4423935, 209182572) := by decide +kernel
private theorem hPK_v8_6 : pluckerChunk 150 46 46 20 196 14 23 cML_v8 rIL_v8 567 2 0 4423935 209182572 = (4423935, 209182572) := by decide +kernel
private theorem hPK_v8 : pluckerUGFast 150 46 46 20 196 14 = (4423935, 209182572) := by
  apply pluckerUGFast_of_chunk hMF_v8 hsB_v8 hML_v8 hRL_v8
  rw [show 46 + 196 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_0]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_1]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_2]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_3]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_4]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_v8_5]
  exact hPK_v8_6

theorem proof7stage8 :
    skewCheck cell7.lo cell7.hi 25000 20 ⟨110, 150, 46, 46, 20, 14, 164⟩ = true := by
  change skewCheck 1761 2030 25000 20 ⟨110, 150, 46, 46, 20, 14, 164⟩ = true
  exact skewCheck_of_vals hTS_v8 hTR_v8 hPK_z8 hPK_v8 (by decide +kernel)


end Koala7039
