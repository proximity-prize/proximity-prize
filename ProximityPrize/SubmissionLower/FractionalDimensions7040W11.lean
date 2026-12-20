import ProximityPrize.SubmissionLower.FractionalDimensions7040W10
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704011 : WindowCert :=
  { lo := 2751, hi := 2900
    ones := ![
    ⟨206,280,91,91,43,3,228088⟩,
    ⟨206,280,91,91,43,3,228088⟩,
    ⟨206,280,91,91,43,3,228088⟩,
    ⟨206,280,91,91,43,3,228088⟩,
    ⟨206,280,91,91,43,3,228088⟩,
    ⟨206,280,91,91,43,3,228088⟩,
    ⟨223,303,99,99,46,4,120386⟩,
    ⟨288,391,130,130,62,8,95411⟩,
    ⟨304,414,133,133,63,9,409264⟩,
    ⟨293,398,130,130,62,3,1508⟩]
    h0 := ⟨60,82,26,26,12,1,66⟩
    h1 := ⟨60,82,26,26,12,1,66⟩
    mI := 0
    skI := ⟨128,184,60,60,29,175,2⟩
    mT := 0
    skT := ⟨66,202,69,69,32,190,2⟩
    mU := 0
    skU := ⟨66,202,69,69,32,190,2⟩
  }

private theorem stats_r0 : triStatsFast 280 91 91 43 = (507738, 82244932, 29897846) := by decide +kernel
private theorem rank_r0_0 : triRankChunk 206 91 91 43 70 211 0 = 804085 := by decide +kernel
private theorem rank_r0_1 : triRankChunk 206 91 91 43 70 141 804085 = 6555989 := by decide +kernel
private theorem rank_r0_2 : triRankChunk 206 91 91 43 70 71 6555989 = 21530739 := by decide +kernel
private theorem rank_r0_3 : triRankChunk 206 91 91 43 70 1 21530739 = 30271034 := by decide +kernel
private theorem rank_r0_4 : triRankChunk 206 91 91 43 1 0 30271034 = 30271240 := by decide +kernel
private theorem rank_r0 : triRankFastB 206 280 91 91 43 = 30271240 := by
  apply triRankFastB_of_chunk
  rw [show 280 + 1 = 70 + 211 by decide, triRankChunk_add, Nat.zero_add, rank_r0_0]
  rw [show 211 = 70 + 141 by decide, triRankChunk_add, Nat.zero_add, rank_r0_1]
  rw [show 141 = 70 + 71 by decide, triRankChunk_add, Nat.zero_add, rank_r0_2]
  rw [show 71 = 70 + 1 by decide, triRankChunk_add, Nat.zero_add, rank_r0_3]
  exact rank_r0_4
private def cML_ug_r0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1253, 1295, 1336, 1376, 1415, 1453, 1490, 1526, 1561, 1595, 1628, 1660, 1691, 1721, 1750, 1778, 1805, 1831, 1856, 1880, 1903, 1925, 1946, 1966, 1985, 2003, 2020, 2036, 2051, 2065, 2078, 2090, 2101, 2111, 2120, 2128, 2135, 2141, 2146, 2150, 2153, 2155]
private def rIL_ug_r0 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663, 1704, 1746, 1788, 1831, 1874, 1918, 1962, 2007, 2052, 2098, 2144]
private theorem cMF_ug_r0 : cFastB 91 91 43 371 91 91 = 2156 := by decide +kernel
private theorem root_ug_r0 : Nat.sqrt 2156 = 46 := by decide +kernel
private theorem cm_ug_r0 : buildCMid 91 91 43 371 (nmin (280 + 1) 91) 0 = cML_ug_r0 := by decide +kernel
private theorem rl_ug_r0 : buildRInf 3 2156 200 1 = rIL_ug_r0 := by decide +kernel
private theorem ug_r0_0 : pluckerChunk 280 91 91 43 371 3 46 cML_ug_r0 rIL_ug_r0 2156 26 436 0 0 = (459690, 2677380) := by decide +kernel
private theorem ug_r0_1 : pluckerChunk 280 91 91 43 371 3 46 cML_ug_r0 rIL_ug_r0 2156 26 410 459690 2677380 = (3238830, 25953873) := by decide +kernel
private theorem ug_r0_2 : pluckerChunk 280 91 91 43 371 3 46 cML_ug_r0 rIL_ug_r0 2156 26 384 3238830 25953873 = (10132369, 103701515) := by decide +kernel
private theorem ug_r0_3 : pluckerChunk 280 91 91 43 371 3 46 cML_ug_r0 rIL_ug_r0 2156 26 358 10132369 103701515 = (21703753, 280657298) := by decide +kernel
private theorem ug_r0_4 : pluckerChunk 280 91 91 43 371 3 46 cML_ug_r0 rIL_ug_r0 2156 26 332 21703753 280657298 = (33367783, 601562143) := by decide +kernel
private theorem ug_r0_5 : pluckerChunk 280 91 91 43 371 3 46 cML_ug_r0 rIL_ug_r0 2156 26 306 33367783 601562143 = (43916480, 1096994822) := by decide +kernel
private theorem ug_r0_6 : pluckerChunk 280 91 91 43 371 3 46 cML_ug_r0 rIL_ug_r0 2156 26 280 43916480 1096994822 = (53086684, 1750620643) := by decide +kernel
private theorem ug_r0_7 : pluckerChunk 280 91 91 43 371 3 46 cML_ug_r0 rIL_ug_r0 2156 26 254 53086684 1750620643 = (60802470, 2499718421) := by decide +kernel
private theorem ug_r0_8 : pluckerChunk 280 91 91 43 371 3 46 cML_ug_r0 rIL_ug_r0 2156 26 228 60802470 2499718421 = (67060800, 3268912327) := by decide +kernel
private theorem ug_r0_9 : pluckerChunk 280 91 91 43 371 3 46 cML_ug_r0 rIL_ug_r0 2156 26 202 67060800 3268912327 = (71861674, 3982414649) := by decide +kernel
private theorem ug_r0_10 : pluckerChunk 280 91 91 43 371 3 46 cML_ug_r0 rIL_ug_r0 2156 26 176 71861674 3982414649 = (75205467, 4564508550) := by decide +kernel
private theorem ug_r0_11 : pluckerChunk 280 91 91 43 371 3 46 cML_ug_r0 rIL_ug_r0 2156 26 150 75205467 4564508550 = (77143923, 4950444379) := by decide +kernel
private theorem ug_r0_12 : pluckerChunk 280 91 91 43 371 3 46 cML_ug_r0 rIL_ug_r0 2156 26 124 77143923 4950444379 = (77929799, 5126494325) := by decide +kernel
private theorem ug_r0_13 : pluckerChunk 280 91 91 43 371 3 46 cML_ug_r0 rIL_ug_r0 2156 26 98 77929799 5126494325 = (78046435, 5155526742) := by decide +kernel
private theorem ug_r0_14 : pluckerChunk 280 91 91 43 371 3 46 cML_ug_r0 rIL_ug_r0 2156 26 72 78046435 5155526742 = (78046435, 5155526742) := by decide +kernel
private theorem ug_r0_15 : pluckerChunk 280 91 91 43 371 3 46 cML_ug_r0 rIL_ug_r0 2156 26 46 78046435 5155526742 = (78046435, 5155526742) := by decide +kernel
private theorem ug_r0_16 : pluckerChunk 280 91 91 43 371 3 46 cML_ug_r0 rIL_ug_r0 2156 26 20 78046435 5155526742 = (78046435, 5155526742) := by decide +kernel
private theorem ug_r0_17 : pluckerChunk 280 91 91 43 371 3 46 cML_ug_r0 rIL_ug_r0 2156 20 0 78046435 5155526742 = (78046435, 5155526742) := by decide +kernel
private theorem ug_r0 : pluckerUGFast 280 91 91 43 371 3 = (78046435, 5155526742) := by
  apply pluckerUGFast_of_chunk cMF_ug_r0 root_ug_r0 cm_ug_r0 rl_ug_r0
  rw [show 91 + 371 = 26 + 436 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_0]
  rw [show 436 = 26 + 410 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_1]
  rw [show 410 = 26 + 384 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_2]
  rw [show 384 = 26 + 358 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_3]
  rw [show 358 = 26 + 332 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_4]
  rw [show 332 = 26 + 306 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_5]
  rw [show 306 = 26 + 280 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_6]
  rw [show 280 = 26 + 254 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_7]
  rw [show 254 = 26 + 228 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_8]
  rw [show 228 = 26 + 202 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_9]
  rw [show 202 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_10]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_11]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_12]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_13]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_14]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_15]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_16]
  exact ug_r0_17
private theorem r0 : rowCheck 2751 2900 1 ⟨206,280,91,91,43,3,228088⟩ = true :=
  rowCheck_of_vals stats_r0 rank_r0 ug_r0 (by decide +kernel)

private theorem stats_r6 : triStatsFast 303 99 99 46 = (645921, 113301819, 41343926) := by decide +kernel
private theorem rank_r6_0 : triRankChunk 223 99 99 46 70 234 0 = 888724 := by decide +kernel
private theorem rank_r6_1 : triRankChunk 223 99 99 46 70 164 888724 = 7143361 := by decide +kernel
private theorem rank_r6_2 : triRankChunk 223 99 99 46 70 94 7143361 = 23968792 := by decide +kernel
private theorem rank_r6_3 : triRankChunk 223 99 99 46 70 24 23968792 = 41118876 := by decide +kernel
private theorem rank_r6_4 : triRankChunk 223 99 99 46 24 0 41118876 = 41653826 := by decide +kernel
private theorem rank_r6 : triRankFastB 223 303 99 99 46 = 41653826 := by
  apply triRankFastB_of_chunk
  rw [show 303 + 1 = 70 + 234 by decide, triRankChunk_add, Nat.zero_add, rank_r6_0]
  rw [show 234 = 70 + 164 by decide, triRankChunk_add, Nat.zero_add, rank_r6_1]
  rw [show 164 = 70 + 94 by decide, triRankChunk_add, Nat.zero_add, rank_r6_2]
  rw [show 94 = 70 + 24 by decide, triRankChunk_add, Nat.zero_add, rank_r6_3]
  exact rank_r6_4
private def cML_ug_r6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1175, 1222, 1269, 1316, 1363, 1410, 1457, 1503, 1548, 1592, 1635, 1677, 1718, 1758, 1797, 1835, 1872, 1908, 1943, 1977, 2010, 2042, 2073, 2103, 2132, 2160, 2187, 2213, 2238, 2262, 2285, 2307, 2328, 2348, 2367, 2385, 2402, 2418, 2433, 2447, 2460, 2472, 2483, 2493, 2502, 2510, 2517, 2523, 2528, 2532, 2535, 2537]
private def rIL_ug_r6 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570, 1610, 1651, 1692, 1734, 1776, 1819, 1862, 1906, 1950, 1995, 2040, 2086, 2132, 2179, 2226, 2274, 2322, 2371, 2420, 2470, 2520]
private theorem cMF_ug_r6 : cFastB 99 99 46 402 99 99 = 2538 := by decide +kernel
private theorem root_ug_r6 : Nat.sqrt 2538 = 50 := by decide +kernel
private theorem cm_ug_r6 : buildCMid 99 99 46 402 (nmin (303 + 1) 99) 0 = cML_ug_r6 := by decide +kernel
private theorem rl_ug_r6 : buildRInf 4 2538 200 1 = rIL_ug_r6 := by decide +kernel
private theorem ug_r6_0 : pluckerChunk 303 99 99 46 402 4 50 cML_ug_r6 rIL_ug_r6 2538 26 475 0 0 = (497728, 3396252) := by decide +kernel
private theorem ug_r6_1 : pluckerChunk 303 99 99 46 402 4 50 cML_ug_r6 rIL_ug_r6 2538 26 449 497728 3396252 = (3519396, 31709283) := by decide +kernel
private theorem ug_r6_2 : pluckerChunk 303 99 99 46 402 4 50 cML_ug_r6 rIL_ug_r6 2538 26 423 3519396 31709283 = (11053289, 124086126) := by decide +kernel
private theorem ug_r6_3 : pluckerChunk 303 99 99 46 402 4 50 cML_ug_r6 rIL_ug_r6 2538 26 397 11053289 124086126 = (24530867, 332218417) := by decide +kernel
private theorem ug_r6_4 : pluckerChunk 303 99 99 46 402 4 50 cML_ug_r6 rIL_ug_r6 2538 26 371 24530867 332218417 = (39695966, 710405630) := by decide +kernel
private theorem ug_r6_5 : pluckerChunk 303 99 99 46 402 4 50 cML_ug_r6 rIL_ug_r6 2538 26 345 39695966 710405630 = (53687070, 1302484925) := by decide +kernel
private theorem ug_r6_6 : pluckerChunk 303 99 99 46 402 4 50 cML_ug_r6 rIL_ug_r6 2538 26 319 53687070 1302484925 = (66153487, 2113675889) := by decide +kernel
private theorem ug_r6_7 : pluckerChunk 303 99 99 46 402 4 50 cML_ug_r6 rIL_ug_r6 2538 26 293 66153487 2113675889 = (76928164, 3089262763) := by decide +kernel
private theorem ug_r6_8 : pluckerChunk 303 99 99 46 402 4 50 cML_ug_r6 rIL_ug_r6 2538 26 267 76928164 3089262763 = (85987188, 4143879690) := by decide +kernel
private theorem ug_r6_9 : pluckerChunk 303 99 99 46 402 4 50 cML_ug_r6 rIL_ug_r6 2538 26 241 85987188 4143879690 = (93330524, 5188315381) := by decide +kernel
private theorem ug_r6_10 : pluckerChunk 303 99 99 46 402 4 50 cML_ug_r6 rIL_ug_r6 2538 26 215 93330524 5188315381 = (98958172, 6133354060) := by decide +kernel
private theorem ug_r6_11 : pluckerChunk 303 99 99 46 402 4 50 cML_ug_r6 rIL_ug_r6 2538 26 189 98958172 6133354060 = (102871707, 6890107545) := by decide +kernel
private theorem ug_r6_12 : pluckerChunk 303 99 99 46 402 4 50 cML_ug_r6 rIL_ug_r6 2538 26 163 102871707 6890107545 = (105152089, 7388212171) := by decide +kernel
private theorem ug_r6_13 : pluckerChunk 303 99 99 46 402 4 50 cML_ug_r6 rIL_ug_r6 2538 26 137 105152089 7388212171 = (106104807, 7620286823) := by decide +kernel
private theorem ug_r6_14 : pluckerChunk 303 99 99 46 402 4 50 cML_ug_r6 rIL_ug_r6 2538 26 111 106104807 7620286823 = (106265929, 7663649307) := by decide +kernel
private theorem ug_r6_15 : pluckerChunk 303 99 99 46 402 4 50 cML_ug_r6 rIL_ug_r6 2538 26 85 106265929 7663649307 = (106265947, 7663654722) := by decide +kernel
private theorem ug_r6_16 : pluckerChunk 303 99 99 46 402 4 50 cML_ug_r6 rIL_ug_r6 2538 26 59 106265947 7663654722 = (106265947, 7663654722) := by decide +kernel
private theorem ug_r6_17 : pluckerChunk 303 99 99 46 402 4 50 cML_ug_r6 rIL_ug_r6 2538 26 33 106265947 7663654722 = (106265947, 7663654722) := by decide +kernel
private theorem ug_r6_18 : pluckerChunk 303 99 99 46 402 4 50 cML_ug_r6 rIL_ug_r6 2538 26 7 106265947 7663654722 = (106265947, 7663654722) := by decide +kernel
private theorem ug_r6_19 : pluckerChunk 303 99 99 46 402 4 50 cML_ug_r6 rIL_ug_r6 2538 7 0 106265947 7663654722 = (106265947, 7663654722) := by decide +kernel
private theorem ug_r6 : pluckerUGFast 303 99 99 46 402 4 = (106265947, 7663654722) := by
  apply pluckerUGFast_of_chunk cMF_ug_r6 root_ug_r6 cm_ug_r6 rl_ug_r6
  rw [show 99 + 402 = 26 + 475 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_0]
  rw [show 475 = 26 + 449 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_1]
  rw [show 449 = 26 + 423 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_2]
  rw [show 423 = 26 + 397 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_3]
  rw [show 397 = 26 + 371 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_4]
  rw [show 371 = 26 + 345 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_5]
  rw [show 345 = 26 + 319 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_6]
  rw [show 319 = 26 + 293 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_7]
  rw [show 293 = 26 + 267 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_8]
  rw [show 267 = 26 + 241 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_9]
  rw [show 241 = 26 + 215 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_10]
  rw [show 215 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_11]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_12]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_13]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_14]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_15]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_16]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_17]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_18]
  exact ug_r6_19
private theorem r6 : rowCheck 2751 2900 1 ⟨223,303,99,99,46,4,120386⟩ = true :=
  rowCheck_of_vals stats_r6 rank_r6 ug_r6 (by decide +kernel)

private theorem stats_r7 : triStatsFast 391 130 130 62 = (1421469, 322514073, 119675178) := by decide +kernel
private theorem rank_r7_0 : triRankChunk 288 130 130 62 70 322 0 = 1279933 := by decide +kernel
private theorem rank_r7_1 : triRankChunk 288 130 130 62 70 252 1279933 = 9629568 := by decide +kernel
private theorem rank_r7_2 : triRankChunk 288 130 130 62 70 182 9629568 = 32522769 := by decide +kernel
private theorem rank_r7_3 : triRankChunk 288 130 130 62 70 112 32522769 = 75389823 := by decide +kernel
private theorem rank_r7_4 : triRankChunk 288 130 130 62 70 42 75389823 = 114621258 := by decide +kernel
private theorem rank_r7_5 : triRankChunk 288 130 130 62 42 0 114621258 = 118028277 := by decide +kernel
private theorem rank_r7 : triRankFastB 288 391 130 130 62 = 118028277 := by
  apply triRankFastB_of_chunk
  rw [show 391 + 1 = 70 + 322 by decide, triRankChunk_add, Nat.zero_add, rank_r7_0]
  rw [show 322 = 70 + 252 by decide, triRankChunk_add, Nat.zero_add, rank_r7_1]
  rw [show 252 = 70 + 182 by decide, triRankChunk_add, Nat.zero_add, rank_r7_2]
  rw [show 182 = 70 + 112 by decide, triRankChunk_add, Nat.zero_add, rank_r7_3]
  rw [show 112 = 70 + 42 by decide, triRankChunk_add, Nat.zero_add, rank_r7_4]
  exact rank_r7_5
private def cML_ug_r7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2079, 2142, 2205, 2268, 2331, 2394, 2456, 2517, 2577, 2636, 2694, 2751, 2807, 2862, 2916, 2969, 3021, 3072, 3122, 3171, 3219, 3266, 3312, 3357, 3401, 3444, 3486, 3527, 3567, 3606, 3644, 3681, 3717, 3752, 3786, 3819, 3851, 3882, 3912, 3941, 3969, 3996, 4022, 4047, 4071, 4094, 4116, 4137, 4157, 4176, 4194, 4211, 4227, 4242, 4256, 4269, 4281, 4292, 4302, 4311, 4319, 4326, 4332, 4337, 4341, 4344, 4346]
private def rIL_ug_r7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198, 3256, 3314, 3373, 3432, 3492, 3552, 3613, 3674, 3736, 3798, 3861, 3924, 3988, 4052, 4117, 4182, 4248, 4314]
private theorem cMF_ug_r7 : cFastB 130 130 62 521 130 130 = 4347 := by decide +kernel
private theorem root_ug_r7 : Nat.sqrt 4347 = 65 := by decide +kernel
private theorem cm_ug_r7 : buildCMid 130 130 62 521 (nmin (391 + 1) 130) 0 = cML_ug_r7 := by decide +kernel
private theorem rl_ug_r7 : buildRInf 8 4347 200 1 = rIL_ug_r7 := by decide +kernel
private theorem ug_r7_0 : pluckerChunk 391 130 130 62 521 8 65 cML_ug_r7 rIL_ug_r7 4347 26 625 0 0 = (642964, 6957712) := by decide +kernel
private theorem ug_r7_1 : pluckerChunk 391 130 130 62 521 8 65 cML_ug_r7 rIL_ug_r7 4347 26 599 642964 6957712 = (4590648, 59680635) := by decide +kernel
private theorem ug_r7_2 : pluckerChunk 391 130 130 62 521 8 65 cML_ug_r7 rIL_ug_r7 4347 26 573 4590648 59680635 = (14569529, 221509166) := by decide +kernel
private theorem ug_r7_3 : pluckerChunk 391 130 130 62 521 8 65 cML_ug_r7 rIL_ug_r7 4347 26 547 14569529 221509166 = (32887189, 573131930) := by decide +kernel
private theorem ug_r7_4 : pluckerChunk 391 130 130 62 521 8 65 cML_ug_r7 rIL_ug_r7 4347 26 521 32887189 573131930 = (61428053, 1208511495) := by decide +kernel
private theorem ug_r7_5 : pluckerChunk 391 130 130 62 521 8 65 cML_ug_r7 rIL_ug_r7 4347 26 495 61428053 1208511495 = (95032523, 2221508260) := by decide +kernel
private theorem ug_r7_6 : pluckerChunk 391 130 130 62 521 8 65 cML_ug_r7 rIL_ug_r7 4347 26 469 95032523 2221508260 = (126781728, 3688791055) := by decide +kernel
private theorem ug_r7_7 : pluckerChunk 391 130 130 62 521 8 65 cML_ug_r7 rIL_ug_r7 4347 26 443 126781728 3688791055 = (156156632, 5652574044) := by decide +kernel
private theorem ug_r7_8 : pluckerChunk 391 130 130 62 521 8 65 cML_ug_r7 rIL_ug_r7 4347 26 417 156156632 5652574044 = (182788229, 8072573474) := by decide +kernel
private theorem ug_r7_9 : pluckerChunk 391 130 130 62 521 8 65 cML_ug_r7 rIL_ug_r7 4347 26 391 182788229 8072573474 = (206506779, 10836511446) := by decide +kernel
private theorem ug_r7_10 : pluckerChunk 391 130 130 62 521 8 65 cML_ug_r7 rIL_ug_r7 4347 26 365 206506779 10836511446 = (227286772, 13796496500) := by decide +kernel
private theorem ug_r7_11 : pluckerChunk 391 130 130 62 521 8 65 cML_ug_r7 rIL_ug_r7 4347 26 339 227286772 13796496500 = (245128193, 16799725274) := by decide +kernel
private theorem ug_r7_12 : pluckerChunk 391 130 130 62 521 8 65 cML_ug_r7 rIL_ug_r7 4347 26 313 245128193 16799725274 = (260031042, 19693392024) := by decide +kernel
private theorem ug_r7_13 : pluckerChunk 391 130 130 62 521 8 65 cML_ug_r7 rIL_ug_r7 4347 26 287 260031042 19693392024 = (271995319, 22324691006) := by decide +kernel
private theorem ug_r7_14 : pluckerChunk 391 130 130 62 521 8 65 cML_ug_r7 rIL_ug_r7 4347 26 261 271995319 22324691006 = (281021174, 24540855476) := by decide +kernel
private theorem ug_r7_15 : pluckerChunk 391 130 130 62 521 8 65 cML_ug_r7 rIL_ug_r7 4347 26 235 281021174 24540855476 = (287167327, 26205800631) := by decide +kernel
private theorem ug_r7_16 : pluckerChunk 391 130 130 62 521 8 65 cML_ug_r7 rIL_ug_r7 4347 26 209 287167327 26205800631 = (290743328, 27265153142) := by decide +kernel
private theorem ug_r7_17 : pluckerChunk 391 130 130 62 521 8 65 cML_ug_r7 rIL_ug_r7 4347 26 183 290743328 27265153142 = (292302821, 27767856247) := by decide +kernel
private theorem ug_r7_18 : pluckerChunk 391 130 130 62 521 8 65 cML_ug_r7 rIL_ug_r7 4347 26 157 292302821 27767856247 = (292627938, 27881614903) := by decide +kernel
private theorem ug_r7_19 : pluckerChunk 391 130 130 62 521 8 65 cML_ug_r7 rIL_ug_r7 4347 26 131 292627938 27881614903 = (292629749, 27882303959) := by decide +kernel
private theorem ug_r7_20 : pluckerChunk 391 130 130 62 521 8 65 cML_ug_r7 rIL_ug_r7 4347 26 105 292629749 27882303959 = (292629749, 27882303959) := by decide +kernel
private theorem ug_r7_21 : pluckerChunk 391 130 130 62 521 8 65 cML_ug_r7 rIL_ug_r7 4347 26 79 292629749 27882303959 = (292629749, 27882303959) := by decide +kernel
private theorem ug_r7_22 : pluckerChunk 391 130 130 62 521 8 65 cML_ug_r7 rIL_ug_r7 4347 26 53 292629749 27882303959 = (292629749, 27882303959) := by decide +kernel
private theorem ug_r7_23 : pluckerChunk 391 130 130 62 521 8 65 cML_ug_r7 rIL_ug_r7 4347 26 27 292629749 27882303959 = (292629749, 27882303959) := by decide +kernel
private theorem ug_r7_24 : pluckerChunk 391 130 130 62 521 8 65 cML_ug_r7 rIL_ug_r7 4347 26 1 292629749 27882303959 = (292629749, 27882303959) := by decide +kernel
private theorem ug_r7_25 : pluckerChunk 391 130 130 62 521 8 65 cML_ug_r7 rIL_ug_r7 4347 1 0 292629749 27882303959 = (292629749, 27882303959) := by decide +kernel
private theorem ug_r7 : pluckerUGFast 391 130 130 62 521 8 = (292629749, 27882303959) := by
  apply pluckerUGFast_of_chunk cMF_ug_r7 root_ug_r7 cm_ug_r7 rl_ug_r7
  rw [show 130 + 521 = 26 + 625 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_0]
  rw [show 625 = 26 + 599 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_1]
  rw [show 599 = 26 + 573 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_2]
  rw [show 573 = 26 + 547 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_3]
  rw [show 547 = 26 + 521 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_4]
  rw [show 521 = 26 + 495 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_5]
  rw [show 495 = 26 + 469 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_6]
  rw [show 469 = 26 + 443 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_7]
  rw [show 443 = 26 + 417 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_8]
  rw [show 417 = 26 + 391 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_9]
  rw [show 391 = 26 + 365 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_10]
  rw [show 365 = 26 + 339 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_11]
  rw [show 339 = 26 + 313 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_12]
  rw [show 313 = 26 + 287 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_13]
  rw [show 287 = 26 + 261 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_14]
  rw [show 261 = 26 + 235 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_15]
  rw [show 235 = 26 + 209 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_16]
  rw [show 209 = 26 + 183 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_17]
  rw [show 183 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_18]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_19]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_20]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_21]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_22]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_23]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_24]
  exact ug_r7_25
private theorem r7 : rowCheck 2751 2900 1 ⟨288,391,130,130,62,8,95411⟩ = true :=
  rowCheck_of_vals stats_r7 rank_r7 ug_r7 (by decide +kernel)

private theorem stats_r8 : triStatsFast 414 133 133 63 = (1583584, 378726496, 136509632) := by decide +kernel
private theorem rank_r8_0 : triRankChunk 304 133 133 63 70 345 0 = 1092665 := by decide +kernel
private theorem rank_r8_1 : triRankChunk 304 133 133 63 70 275 1092665 = 8906625 := by decide +kernel
private theorem rank_r8_2 : triRankChunk 304 133 133 63 70 205 8906625 = 31087665 := by decide +kernel
private theorem rank_r8_3 : triRankChunk 304 133 133 63 70 135 31087665 = 73891370 := by decide +kernel
private theorem rank_r8_4 : triRankChunk 304 133 133 63 70 65 73891370 = 126777530 := by decide +kernel
private theorem rank_r8_5 : triRankChunk 304 133 133 63 65 0 126777530 = 139040970 := by decide +kernel
private theorem rank_r8 : triRankFastB 304 414 133 133 63 = 139040970 := by
  apply triRankFastB_of_chunk
  rw [show 414 + 1 = 70 + 345 by decide, triRankChunk_add, Nat.zero_add, rank_r8_0]
  rw [show 345 = 70 + 275 by decide, triRankChunk_add, Nat.zero_add, rank_r8_1]
  rw [show 275 = 70 + 205 by decide, triRankChunk_add, Nat.zero_add, rank_r8_2]
  rw [show 205 = 70 + 135 by decide, triRankChunk_add, Nat.zero_add, rank_r8_3]
  rw [show 135 = 70 + 65 by decide, triRankChunk_add, Nat.zero_add, rank_r8_4]
  exact rank_r8_5
private def cML_ug_r8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2144, 2208, 2272, 2336, 2400, 2464, 2528, 2591, 2653, 2714, 2774, 2833, 2891, 2948, 3004, 3059, 3113, 3166, 3218, 3269, 3319, 3368, 3416, 3463, 3509, 3554, 3598, 3641, 3683, 3724, 3764, 3803, 3841, 3878, 3914, 3949, 3983, 4016, 4048, 4079, 4109, 4138, 4166, 4193, 4219, 4244, 4268, 4291, 4313, 4334, 4354, 4373, 4391, 4408, 4424, 4439, 4453, 4466, 4478, 4489, 4499, 4508, 4516, 4523, 4529, 4534, 4538, 4541, 4543]
private def rIL_ug_r8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354, 4421, 4489]
private theorem cMF_ug_r8 : cFastB 133 133 63 547 133 133 = 4544 := by decide +kernel
private theorem root_ug_r8 : Nat.sqrt 4544 = 67 := by decide +kernel
private theorem cm_ug_r8 : buildCMid 133 133 63 547 (nmin (414 + 1) 133) 0 = cML_ug_r8 := by decide +kernel
private theorem rl_ug_r8 : buildRInf 9 4544 200 1 = rIL_ug_r8 := by decide +kernel
private theorem ug_r8_0 : pluckerChunk 414 133 133 63 547 9 67 cML_ug_r8 rIL_ug_r8 4544 26 654 0 0 = (681002, 8050048) := by decide +kernel
private theorem ug_r8_1 : pluckerChunk 414 133 133 63 547 9 67 cML_ug_r8 rIL_ug_r8 4544 26 628 681002 8050048 = (4871214, 68190693) := by decide +kernel
private theorem ug_r8_2 : pluckerChunk 414 133 133 63 547 9 67 cML_ug_r8 rIL_ug_r8 4544 26 602 4871214 68190693 = (15490449, 250935537) := by decide +kernel
private theorem ug_r8_3 : pluckerChunk 414 133 133 63 547 9 67 cML_ug_r8 rIL_ug_r8 4544 26 576 15490449 250935537 = (35039625, 645403101) := by decide +kernel
private theorem ug_r8_4 : pluckerChunk 414 133 133 63 547 9 67 cML_ug_r8 rIL_ug_r8 4544 26 550 35039625 645403101 = (65599714, 1355245070) := by decide +kernel
private theorem ug_r8_5 : pluckerChunk 414 133 133 63 547 9 67 cML_ug_r8 rIL_ug_r8 4544 26 524 65599714 1355245070 = (103162450, 2486772877) := by decide +kernel
private theorem ug_r8_6 : pluckerChunk 414 133 133 63 547 9 67 cML_ug_r8 rIL_ug_r8 4544 26 498 103162450 2486772877 = (138937236, 4127829335) := by decide +kernel
private theorem ug_r8_7 : pluckerChunk 414 133 133 63 547 9 67 cML_ug_r8 rIL_ug_r8 4544 26 472 138937236 4127829335 = (172269627, 6334315563) := by decide +kernel
private theorem ug_r8_8 : pluckerChunk 414 133 133 63 547 9 67 cML_ug_r8 rIL_ug_r8 4544 26 446 172269627 6334315563 = (202765534, 9077558773) := by decide +kernel
private theorem ug_r8_9 : pluckerChunk 414 133 133 63 547 9 67 cML_ug_r8 rIL_ug_r8 4544 26 420 202765534 9077558773 = (230227648, 12250047499) := by decide +kernel
private theorem ug_r8_10 : pluckerChunk 414 133 133 63 547 9 67 cML_ug_r8 rIL_ug_r8 4544 26 394 230227648 12250047499 = (254618144, 15700181771) := by decide +kernel
private theorem ug_r8_11 : pluckerChunk 414 133 133 63 547 9 67 cML_ug_r8 rIL_ug_r8 4544 26 368 254618144 15700181771 = (275936896, 19268253707) := by decide +kernel
private theorem ug_r8_12 : pluckerChunk 414 133 133 63 547 9 67 cML_ug_r8 rIL_ug_r8 4544 26 342 275936896 19268253707 = (294183904, 22794532619) := by decide +kernel
private theorem ug_r8_13 : pluckerChunk 414 133 133 63 547 9 67 cML_ug_r8 rIL_ug_r8 4544 26 316 294183904 22794532619 = (309359168, 26119287819) := by decide +kernel
private theorem ug_r8_14 : pluckerChunk 414 133 133 63 547 9 67 cML_ug_r8 rIL_ug_r8 4544 26 290 309359168 26119287819 = (321462688, 29082788619) := by decide +kernel
private theorem ug_r8_15 : pluckerChunk 414 133 133 63 547 9 67 cML_ug_r8 rIL_ug_r8 4544 26 264 321462688 29082788619 = (330495379, 31525565100) := by decide +kernel
private theorem ug_r8_16 : pluckerChunk 414 133 133 63 547 9 67 cML_ug_r8 rIL_ug_r8 4544 26 238 330495379 31525565100 = (336547880, 33315931684) := by decide +kernel
private theorem ug_r8_17 : pluckerChunk 414 133 133 63 547 9 67 cML_ug_r8 rIL_ug_r8 4544 26 212 336547880 33315931684 = (339986289, 34420569068) := by decide +kernel
private theorem ug_r8_18 : pluckerChunk 414 133 133 63 547 9 67 cML_ug_r8 rIL_ug_r8 4544 26 186 339986289 34420569068 = (341416978, 34917971262) := by decide +kernel
private theorem ug_r8_19 : pluckerChunk 414 133 133 63 547 9 67 cML_ug_r8 rIL_ug_r8 4544 26 160 341416978 34917971262 = (341674807, 35014757281) := by decide +kernel
private theorem ug_r8_20 : pluckerChunk 414 133 133 63 547 9 67 cML_ug_r8 rIL_ug_r8 4544 26 134 341674807 35014757281 = (341675040, 35014852376) := by decide +kernel
private theorem ug_r8_21 : pluckerChunk 414 133 133 63 547 9 67 cML_ug_r8 rIL_ug_r8 4544 26 108 341675040 35014852376 = (341675040, 35014852376) := by decide +kernel
private theorem ug_r8_22 : pluckerChunk 414 133 133 63 547 9 67 cML_ug_r8 rIL_ug_r8 4544 26 82 341675040 35014852376 = (341675040, 35014852376) := by decide +kernel
private theorem ug_r8_23 : pluckerChunk 414 133 133 63 547 9 67 cML_ug_r8 rIL_ug_r8 4544 26 56 341675040 35014852376 = (341675040, 35014852376) := by decide +kernel
private theorem ug_r8_24 : pluckerChunk 414 133 133 63 547 9 67 cML_ug_r8 rIL_ug_r8 4544 26 30 341675040 35014852376 = (341675040, 35014852376) := by decide +kernel
private theorem ug_r8_25 : pluckerChunk 414 133 133 63 547 9 67 cML_ug_r8 rIL_ug_r8 4544 26 4 341675040 35014852376 = (341675040, 35014852376) := by decide +kernel
private theorem ug_r8_26 : pluckerChunk 414 133 133 63 547 9 67 cML_ug_r8 rIL_ug_r8 4544 4 0 341675040 35014852376 = (341675040, 35014852376) := by decide +kernel
private theorem ug_r8 : pluckerUGFast 414 133 133 63 547 9 = (341675040, 35014852376) := by
  apply pluckerUGFast_of_chunk cMF_ug_r8 root_ug_r8 cm_ug_r8 rl_ug_r8
  rw [show 133 + 547 = 26 + 654 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_0]
  rw [show 654 = 26 + 628 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_1]
  rw [show 628 = 26 + 602 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_2]
  rw [show 602 = 26 + 576 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_3]
  rw [show 576 = 26 + 550 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_4]
  rw [show 550 = 26 + 524 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_5]
  rw [show 524 = 26 + 498 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_6]
  rw [show 498 = 26 + 472 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_7]
  rw [show 472 = 26 + 446 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_8]
  rw [show 446 = 26 + 420 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_9]
  rw [show 420 = 26 + 394 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_10]
  rw [show 394 = 26 + 368 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_11]
  rw [show 368 = 26 + 342 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_12]
  rw [show 342 = 26 + 316 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_13]
  rw [show 316 = 26 + 290 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_14]
  rw [show 290 = 26 + 264 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_15]
  rw [show 264 = 26 + 238 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_16]
  rw [show 238 = 26 + 212 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_17]
  rw [show 212 = 26 + 186 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_18]
  rw [show 186 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_19]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_20]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_21]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_22]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_23]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_24]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_25]
  exact ug_r8_26
private theorem r8 : rowCheck 2751 2900 1 ⟨304,414,133,133,63,9,409264⟩ = true :=
  rowCheck_of_vals stats_r8 rank_r8 ug_r8 (by decide +kernel)

private theorem stats_r9 : triStatsFast 398 130 130 62 = (1451898, 334533528, 122304714) := by decide +kernel
private theorem rank_r9_0 : triRankChunk 293 130 130 62 70 329 0 = 1183008 := by decide +kernel
private theorem rank_r9_1 : triRankChunk 293 130 130 62 70 259 1183008 = 9226813 := by decide +kernel
private theorem rank_r9_2 : triRankChunk 293 130 130 62 70 189 9226813 = 31605795 := by decide +kernel
private theorem rank_r9_3 : triRankChunk 293 130 130 62 70 119 31605795 = 74013076 := by decide +kernel
private theorem rank_r9_4 : triRankChunk 293 130 130 62 70 49 74013076 = 117590666 := by decide +kernel
private theorem rank_r9_5 : triRankChunk 293 130 130 62 49 0 117590666 = 122942691 := by decide +kernel
private theorem rank_r9 : triRankFastB 293 398 130 130 62 = 122942691 := by
  apply triRankFastB_of_chunk
  rw [show 398 + 1 = 70 + 329 by decide, triRankChunk_add, Nat.zero_add, rank_r9_0]
  rw [show 329 = 70 + 259 by decide, triRankChunk_add, Nat.zero_add, rank_r9_1]
  rw [show 259 = 70 + 189 by decide, triRankChunk_add, Nat.zero_add, rank_r9_2]
  rw [show 189 = 70 + 119 by decide, triRankChunk_add, Nat.zero_add, rank_r9_3]
  rw [show 119 = 70 + 49 by decide, triRankChunk_add, Nat.zero_add, rank_r9_4]
  exact rank_r9_5
private def cML_ug_r9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2079, 2142, 2205, 2268, 2331, 2394, 2456, 2517, 2577, 2636, 2694, 2751, 2807, 2862, 2916, 2969, 3021, 3072, 3122, 3171, 3219, 3266, 3312, 3357, 3401, 3444, 3486, 3527, 3567, 3606, 3644, 3681, 3717, 3752, 3786, 3819, 3851, 3882, 3912, 3941, 3969, 3996, 4022, 4047, 4071, 4094, 4116, 4137, 4157, 4176, 4194, 4211, 4227, 4242, 4256, 4269, 4281, 4292, 4302, 4311, 4319, 4326, 4332, 4337, 4341, 4344, 4346]
private def rIL_ug_r9 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382, 402, 423, 444, 466, 488, 511, 534, 558, 582, 607, 632, 658, 684, 711, 738, 766, 794, 823, 852, 882, 912, 943, 974, 1006, 1038, 1071, 1104, 1138, 1172, 1207, 1242, 1278, 1314, 1351, 1388, 1426, 1464, 1503, 1542, 1582, 1622, 1663, 1704, 1746, 1788, 1831, 1874, 1918, 1962, 2007, 2052, 2098, 2144, 2191, 2238, 2286, 2334, 2383, 2432, 2482, 2532, 2583, 2634, 2686, 2738, 2791, 2844, 2898, 2952, 3007, 3062, 3118, 3174, 3231, 3288, 3346, 3404, 3463, 3522, 3582, 3642, 3703, 3764, 3826, 3888, 3951, 4014, 4078, 4142, 4207, 4272, 4338]
private theorem cMF_ug_r9 : cFastB 130 130 62 528 130 130 = 4347 := by decide +kernel
private theorem root_ug_r9 : Nat.sqrt 4347 = 65 := by decide +kernel
private theorem cm_ug_r9 : buildCMid 130 130 62 528 (nmin (398 + 1) 130) 0 = cML_ug_r9 := by decide +kernel
private theorem rl_ug_r9 : buildRInf 3 4347 200 1 = rIL_ug_r9 := by decide +kernel
private theorem ug_r9_0 : pluckerChunk 398 130 130 62 528 3 65 cML_ug_r9 rIL_ug_r9 4347 26 632 0 0 = (663712, 3863516) := by decide +kernel
private theorem ug_r9_1 : pluckerChunk 398 130 130 62 528 3 65 cML_ug_r9 rIL_ug_r9 4347 26 606 663712 3863516 = (4743684, 37947039) := by decide +kernel
private theorem ug_r9_2 : pluckerChunk 398 130 130 62 528 3 65 cML_ug_r9 rIL_ug_r9 4347 26 580 4743684 37947039 = (15071849, 153751333) := by decide +kernel
private theorem ug_r9_3 : pluckerChunk 398 130 130 62 528 3 65 cML_ug_r9 rIL_ug_r9 4347 26 554 15071849 153751333 = (34061245, 423133821) := by decide +kernel
private theorem ug_r9_4 : pluckerChunk 398 130 130 62 528 3 65 cML_ug_r9 rIL_ug_r9 4347 26 528 34061245 423133821 = (63701662, 934235613) := by decide +kernel
private theorem ug_r9_5 : pluckerChunk 398 130 130 62 528 3 65 cML_ug_r9 rIL_ug_r9 4347 26 502 63701662 934235613 = (98777706, 1781439417) := by decide +kernel
private theorem ug_r9_6 : pluckerChunk 398 130 130 62 528 3 65 cML_ug_r9 rIL_ug_r9 4347 26 476 98777706 1781439417 = (132263613, 3051622685) := by decide +kernel
private theorem ug_r9_7 : pluckerChunk 398 130 130 62 528 3 65 cML_ug_r9 rIL_ug_r9 4347 26 450 132263613 3051622685 = (163637948, 4815000130) := by decide +kernel
private theorem ug_r9_8 : pluckerChunk 398 130 130 62 528 3 65 cML_ug_r9 rIL_ug_r9 4347 26 424 163637948 4815000130 = (192425785, 7082154987) := by decide +kernel
private theorem ug_r9_9 : pluckerChunk 398 130 130 62 528 3 65 cML_ug_r9 rIL_ug_r9 4347 26 398 192425785 7082154987 = (218353977, 9775493598) := by decide +kernel
private theorem ug_r9_10 : pluckerChunk 398 130 130 62 528 3 65 cML_ug_r9 rIL_ug_r9 4347 26 372 218353977 9775493598 = (241346596, 12758823649) := by decide +kernel
private theorem ug_r9_11 : pluckerChunk 398 130 130 62 528 3 65 cML_ug_r9 rIL_ug_r9 4347 26 346 241346596 12758823649 = (261400643, 15879883968) := by decide +kernel
private theorem ug_r9_12 : pluckerChunk 398 130 130 62 528 3 65 cML_ug_r9 rIL_ug_r9 4347 26 320 261400643 15879883968 = (278516118, 18985868811) := by decide +kernel
private theorem ug_r9_13 : pluckerChunk 398 130 130 62 528 3 65 cML_ug_r9 rIL_ug_r9 4347 26 294 278516118 18985868811 = (292693021, 21923972434) := by decide +kernel
private theorem ug_r9_14 : pluckerChunk 398 130 130 62 528 3 65 cML_ug_r9 rIL_ug_r9 4347 26 268 292693021 21923972434 = (303931352, 24541389093) := by decide +kernel
private theorem ug_r9_15 : pluckerChunk 398 130 130 62 528 3 65 cML_ug_r9 rIL_ug_r9 4347 26 242 303931352 24541389093 = (312239390, 26687576809) := by decide +kernel
private theorem ug_r9_16 : pluckerChunk 398 130 130 62 528 3 65 cML_ug_r9 rIL_ug_r9 4347 26 216 312239390 26687576809 = (317748283, 28249335219) := by decide +kernel
private theorem ug_r9_17 : pluckerChunk 398 130 130 62 528 3 65 cML_ug_r9 rIL_ug_r9 4347 26 190 317748283 28249335219 = (320818168, 29197318420) := by decide +kernel
private theorem ug_r9_18 : pluckerChunk 398 130 130 62 528 3 65 cML_ug_r9 rIL_ug_r9 4347 26 164 320818168 29197318420 = (322037841, 29606062180) := by decide +kernel
private theorem ug_r9_19 : pluckerChunk 398 130 130 62 528 3 65 cML_ug_r9 rIL_ug_r9 4347 26 138 322037841 29606062180 = (322224586, 29673758308) := by decide +kernel
private theorem ug_r9_20 : pluckerChunk 398 130 130 62 528 3 65 cML_ug_r9 rIL_ug_r9 4347 26 112 322224586 29673758308 = (322224586, 29673758308) := by decide +kernel
private theorem ug_r9_21 : pluckerChunk 398 130 130 62 528 3 65 cML_ug_r9 rIL_ug_r9 4347 26 86 322224586 29673758308 = (322224586, 29673758308) := by decide +kernel
private theorem ug_r9_22 : pluckerChunk 398 130 130 62 528 3 65 cML_ug_r9 rIL_ug_r9 4347 26 60 322224586 29673758308 = (322224586, 29673758308) := by decide +kernel
private theorem ug_r9_23 : pluckerChunk 398 130 130 62 528 3 65 cML_ug_r9 rIL_ug_r9 4347 26 34 322224586 29673758308 = (322224586, 29673758308) := by decide +kernel
private theorem ug_r9_24 : pluckerChunk 398 130 130 62 528 3 65 cML_ug_r9 rIL_ug_r9 4347 26 8 322224586 29673758308 = (322224586, 29673758308) := by decide +kernel
private theorem ug_r9_25 : pluckerChunk 398 130 130 62 528 3 65 cML_ug_r9 rIL_ug_r9 4347 8 0 322224586 29673758308 = (322224586, 29673758308) := by decide +kernel
private theorem ug_r9 : pluckerUGFast 398 130 130 62 528 3 = (322224586, 29673758308) := by
  apply pluckerUGFast_of_chunk cMF_ug_r9 root_ug_r9 cm_ug_r9 rl_ug_r9
  rw [show 130 + 528 = 26 + 632 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_0]
  rw [show 632 = 26 + 606 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_1]
  rw [show 606 = 26 + 580 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_2]
  rw [show 580 = 26 + 554 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_3]
  rw [show 554 = 26 + 528 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_4]
  rw [show 528 = 26 + 502 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_5]
  rw [show 502 = 26 + 476 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_6]
  rw [show 476 = 26 + 450 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_7]
  rw [show 450 = 26 + 424 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_8]
  rw [show 424 = 26 + 398 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_9]
  rw [show 398 = 26 + 372 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_10]
  rw [show 372 = 26 + 346 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_11]
  rw [show 346 = 26 + 320 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_12]
  rw [show 320 = 26 + 294 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_13]
  rw [show 294 = 26 + 268 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_14]
  rw [show 268 = 26 + 242 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_15]
  rw [show 242 = 26 + 216 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_16]
  rw [show 216 = 26 + 190 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_17]
  rw [show 190 = 26 + 164 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_18]
  rw [show 164 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_19]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_20]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_21]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_22]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_23]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_24]
  exact ug_r9_25
private theorem r9 : rowCheck 2751 2900 1 ⟨293,398,130,130,62,3,1508⟩ = true :=
  rowCheck_of_vals stats_r9 rank_r9 ug_r9 (by decide +kernel)

private theorem stats_r10 : triStatsFast 82 26 26 12 = (13650, 645190, 227500) := by decide +kernel
private theorem rank_r10_0 : triRankChunk 60 26 26 12 70 13 0 = 215764 := by decide +kernel
private theorem rank_r10_1 : triRankChunk 60 26 26 12 13 0 215764 = 238969 := by decide +kernel
private theorem rank_r10 : triRankFastB 60 82 26 26 12 = 238969 := by
  apply triRankFastB_of_chunk
  rw [show 82 + 1 = 70 + 13 by decide, triRankChunk_add, Nat.zero_add, rank_r10_0]
  exact rank_r10_1
private def cML_ug_r10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 129, 140, 150, 159, 167, 174, 180, 185, 189, 192, 194]
private def rIL_ug_r10 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193]
private theorem cMF_ug_r10 : cFastB 26 26 12 108 26 26 = 195 := by decide +kernel
private theorem root_ug_r10 : Nat.sqrt 195 = 13 := by decide +kernel
private theorem cm_ug_r10 : buildCMid 26 26 12 108 (nmin (82 + 1) 26) 0 = cML_ug_r10 := by decide +kernel
private theorem rl_ug_r10 : buildRInf 1 195 200 1 = rIL_ug_r10 := by decide +kernel
private theorem ug_r10_0 : pluckerChunk 82 26 26 12 108 1 13 cML_ug_r10 rIL_ug_r10 195 26 108 0 0 = (120806, 465576) := by decide +kernel
private theorem ug_r10_1 : pluckerChunk 82 26 26 12 108 1 13 cML_ug_r10 rIL_ug_r10 195 26 82 120806 465576 = (408078, 4113047) := by decide +kernel
private theorem ug_r10_2 : pluckerChunk 82 26 26 12 108 1 13 cML_ug_r10 rIL_ug_r10 195 26 56 408078 4113047 = (570461, 9973564) := by decide +kernel
private theorem ug_r10_3 : pluckerChunk 82 26 26 12 108 1 13 cML_ug_r10 rIL_ug_r10 195 26 30 570461 9973564 = (609659, 12254719) := by decide +kernel
private theorem ug_r10_4 : pluckerChunk 82 26 26 12 108 1 13 cML_ug_r10 rIL_ug_r10 195 26 4 609659 12254719 = (609679, 12256317) := by decide +kernel
private theorem ug_r10_5 : pluckerChunk 82 26 26 12 108 1 13 cML_ug_r10 rIL_ug_r10 195 4 0 609679 12256317 = (609679, 12256317) := by decide +kernel
private theorem ug_r10 : pluckerUGFast 82 26 26 12 108 1 = (609679, 12256317) := by
  apply pluckerUGFast_of_chunk cMF_ug_r10 root_ug_r10 cm_ug_r10 rl_ug_r10
  rw [show 26 + 108 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_0]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_1]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_2]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_3]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_4]
  exact ug_r10_5
private theorem r10 : rowCheck 2751 2900 2 ⟨60,82,26,26,12,1,66⟩ = true :=
  rowCheck_of_vals stats_r10 rank_r10 ug_r10 (by decide +kernel)

private theorem stats_w11_stage0 : triStatsFast 184 60 60 29 = (148800, 15844720, 5771115) := by decide +kernel
private theorem rank_w11_stage0_0 : triRankChunk 135 60 60 29 70 115 0 = 544353 := by decide +kernel
private theorem rank_w11_stage0_1 : triRankChunk 135 60 60 29 70 45 544353 = 4255990 := by decide +kernel
private theorem rank_w11_stage0_2 : triRankChunk 135 60 60 29 45 0 4255990 = 5802890 := by decide +kernel
private theorem rank_w11_stage0 : triRankFastB 135 184 60 60 29 = 5802890 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 70 + 115 by decide, triRankChunk_add, Nat.zero_add, rank_w11_stage0_0]
  rw [show 115 = 70 + 45 by decide, triRankChunk_add, Nat.zero_add, rank_w11_stage0_1]
  exact rank_w11_stage0_2
private def cML_ug_w11_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 554, 582, 609, 635, 660, 684, 707, 729, 750, 770, 789, 807, 824, 840, 855, 869, 882, 894, 905, 915, 924, 932, 939, 945, 950, 954, 957, 959]
private def rIL_ug_w11_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem cMF_ug_w11_stage0 : cFastB 60 60 29 244 60 60 = 960 := by decide +kernel
private theorem root_ug_w11_stage0 : Nat.sqrt 960 = 30 := by decide +kernel
private theorem cm_ug_w11_stage0 : buildCMid 60 60 29 244 (nmin (184 + 1) 60) 0 = cML_ug_w11_stage0 := by decide +kernel
private theorem rl_ug_w11_stage0 : buildRInf 41 960 200 1 = rIL_ug_w11_stage0 := by decide +kernel
private theorem ug_w11_stage0_0 : pluckerChunk 184 60 60 29 244 41 30 cML_ug_w11_stage0 rIL_ug_w11_stage0 960 26 278 0 0 = (228004, 9994564) := by decide +kernel
private theorem ug_w11_stage0_1 : pluckerChunk 184 60 60 29 244 41 30 cML_ug_w11_stage0 rIL_ug_w11_stage0 960 26 252 228004 9994564 = (1529928, 70471779) := by decide +kernel
private theorem ug_w11_stage0_2 : pluckerChunk 184 60 60 29 244 41 30 cML_ug_w11_stage0 rIL_ug_w11_stage0 960 26 226 1529928 70471779 = (3944689, 202266783) := by decide +kernel
private theorem ug_w11_stage0_3 : pluckerChunk 184 60 60 29 244 41 30 cML_ug_w11_stage0 rIL_ug_w11_stage0 960 26 200 3944689 202266783 = (5837827, 351817405) := by decide +kernel
private theorem ug_w11_stage0_4 : pluckerChunk 184 60 60 29 244 41 30 cML_ug_w11_stage0 rIL_ug_w11_stage0 960 26 174 5837827 351817405 = (7082005, 482349443) := by decide +kernel
private theorem ug_w11_stage0_5 : pluckerChunk 184 60 60 29 244 41 30 cML_ug_w11_stage0 rIL_ug_w11_stage0 960 26 148 7082005 482349443 = (7679008, 560345768) := by decide +kernel
private theorem ug_w11_stage0_6 : pluckerChunk 184 60 60 29 244 41 30 cML_ug_w11_stage0 rIL_ug_w11_stage0 960 26 122 7679008 560345768 = (7767778, 574108579) := by decide +kernel
private theorem ug_w11_stage0_7 : pluckerChunk 184 60 60 29 244 41 30 cML_ug_w11_stage0 rIL_ug_w11_stage0 960 26 96 7767778 574108579 = (7767778, 574108579) := by decide +kernel
private theorem ug_w11_stage0_8 : pluckerChunk 184 60 60 29 244 41 30 cML_ug_w11_stage0 rIL_ug_w11_stage0 960 26 70 7767778 574108579 = (7767778, 574108579) := by decide +kernel
private theorem ug_w11_stage0_9 : pluckerChunk 184 60 60 29 244 41 30 cML_ug_w11_stage0 rIL_ug_w11_stage0 960 26 44 7767778 574108579 = (7767778, 574108579) := by decide +kernel
private theorem ug_w11_stage0_10 : pluckerChunk 184 60 60 29 244 41 30 cML_ug_w11_stage0 rIL_ug_w11_stage0 960 26 18 7767778 574108579 = (7767778, 574108579) := by decide +kernel
private theorem ug_w11_stage0_11 : pluckerChunk 184 60 60 29 244 41 30 cML_ug_w11_stage0 rIL_ug_w11_stage0 960 18 0 7767778 574108579 = (7767778, 574108579) := by decide +kernel
private theorem ug_w11_stage0 : pluckerUGFast 184 60 60 29 244 41 = (7767778, 574108579) := by
  apply pluckerUGFast_of_chunk cMF_ug_w11_stage0 root_ug_w11_stage0 cm_ug_w11_stage0 rl_ug_w11_stage0
  rw [show 60 + 244 = 26 + 278 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage0_0]
  rw [show 278 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage0_1]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage0_2]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage0_3]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage0_4]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage0_5]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage0_6]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage0_7]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage0_8]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage0_9]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage0_10]
  exact ug_w11_stage0_11
private def cML_other_w11_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 554, 582, 609, 635, 660, 684, 707, 729, 750, 770, 789, 807, 824, 840, 855, 869, 882, 894, 905, 915, 924, 932, 939, 945, 950, 954, 957, 959]
private def rIL_other_w11_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948]
private theorem cMF_other_w11_stage0 : cFastB 60 60 29 244 60 60 = 960 := by decide +kernel
private theorem root_other_w11_stage0 : Nat.sqrt 960 = 30 := by decide +kernel
private theorem cm_other_w11_stage0 : buildCMid 60 60 29 244 (nmin (184 + 1) 60) 0 = cML_other_w11_stage0 := by decide +kernel
private theorem rl_other_w11_stage0 : buildRInf 8 960 200 1 = rIL_other_w11_stage0 := by decide +kernel
private theorem other_w11_stage0_0 : pluckerChunk 184 60 60 29 244 8 30 cML_other_w11_stage0 rIL_other_w11_stage0 960 26 278 0 0 = (285061, 3087433) := by decide +kernel
private theorem other_w11_stage0_1 : pluckerChunk 184 60 60 29 244 8 30 cML_other_w11_stage0 rIL_other_w11_stage0 960 26 252 285061 3087433 = (1950777, 25442421) := by decide +kernel
private theorem other_w11_stage0_2 : pluckerChunk 184 60 60 29 244 8 30 cML_other_w11_stage0 rIL_other_w11_stage0 960 26 226 1950777 25442421 = (5202455, 89269496) := by decide +kernel
private theorem other_w11_stage0_3 : pluckerChunk 184 60 60 29 244 8 30 cML_other_w11_stage0 rIL_other_w11_stage0 960 26 200 5202455 89269496 = (8063016, 203715626) := by decide +kernel
private theorem other_w11_stage0_4 : pluckerChunk 184 60 60 29 244 8 30 cML_other_w11_stage0 rIL_other_w11_stage0 960 26 174 8063016 203715626 = (10281752, 349080534) := by decide +kernel
private theorem other_w11_stage0_5 : pluckerChunk 184 60 60 29 244 8 30 cML_other_w11_stage0 rIL_other_w11_stage0 960 26 148 10281752 349080534 = (11851528, 492357954) := by decide +kernel
private theorem other_w11_stage0_6 : pluckerChunk 184 60 60 29 244 8 30 cML_other_w11_stage0 rIL_other_w11_stage0 960 26 122 11851528 492357954 = (12772425, 599812451) := by decide +kernel
private theorem other_w11_stage0_7 : pluckerChunk 184 60 60 29 244 8 30 cML_other_w11_stage0 rIL_other_w11_stage0 960 26 96 12772425 599812451 = (13097086, 645645121) := by decide +kernel
private theorem other_w11_stage0_8 : pluckerChunk 184 60 60 29 244 8 30 cML_other_w11_stage0 rIL_other_w11_stage0 960 26 70 13097086 645645121 = (13119442, 649312766) := by decide +kernel
private theorem other_w11_stage0_9 : pluckerChunk 184 60 60 29 244 8 30 cML_other_w11_stage0 rIL_other_w11_stage0 960 26 44 13119442 649312766 = (13119442, 649312766) := by decide +kernel
private theorem other_w11_stage0_10 : pluckerChunk 184 60 60 29 244 8 30 cML_other_w11_stage0 rIL_other_w11_stage0 960 26 18 13119442 649312766 = (13119442, 649312766) := by decide +kernel
private theorem other_w11_stage0_11 : pluckerChunk 184 60 60 29 244 8 30 cML_other_w11_stage0 rIL_other_w11_stage0 960 18 0 13119442 649312766 = (13119442, 649312766) := by decide +kernel
private theorem other_w11_stage0 : pluckerUGFast 184 60 60 29 244 8 = (13119442, 649312766) := by
  apply pluckerUGFast_of_chunk cMF_other_w11_stage0 root_other_w11_stage0 cm_other_w11_stage0 rl_other_w11_stage0
  rw [show 60 + 244 = 26 + 278 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage0_0]
  rw [show 278 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage0_1]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage0_2]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage0_3]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage0_4]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage0_5]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage0_6]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage0_7]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage0_8]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage0_9]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage0_10]
  exact other_w11_stage0_11
theorem w11_stage0 : skewCheck 2751 2900 25000 8 ⟨135,184,60,60,29,41,125⟩ = true :=
  skewCheck_of_vals stats_w11_stage0 rank_w11_stage0 other_w11_stage0 ug_w11_stage0 (by decide +kernel)

private theorem stats_w11_stage1 : triStatsFast 175 54 54 26 = (116667, 11732211, 4076244) := by decide +kernel
private theorem rank_w11_stage1_0 : triRankChunk 128 54 54 26 70 106 0 = 436060 := by decide +kernel
private theorem rank_w11_stage1_1 : triRankChunk 128 54 54 26 70 36 436060 = 3504975 := by decide +kernel
private theorem rank_w11_stage1_2 : triRankChunk 128 54 54 26 36 0 3504975 = 4339725 := by decide +kernel
private theorem rank_w11_stage1 : triRankFastB 128 175 54 54 26 = 4339725 := by
  apply triRankFastB_of_chunk
  rw [show 175 + 1 = 70 + 106 by decide, triRankChunk_add, Nat.zero_add, rank_w11_stage1_0]
  rw [show 106 = 70 + 36 by decide, triRankChunk_add, Nat.zero_add, rank_w11_stage1_1]
  exact rank_w11_stage1_2
private def cML_ug_w11_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 458, 483, 507, 530, 552, 573, 593, 612, 630, 647, 663, 678, 692, 705, 717, 728, 738, 747, 755, 762, 768, 773, 777, 780, 782]
private def rIL_ug_w11_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768]
private theorem cMF_ug_w11_stage1 : cFastB 54 54 26 229 54 54 = 783 := by decide +kernel
private theorem root_ug_w11_stage1 : Nat.sqrt 783 = 27 := by decide +kernel
private theorem cm_ug_w11_stage1 : buildCMid 54 54 26 229 (nmin (175 + 1) 54) 0 = cML_ug_w11_stage1 := by decide +kernel
private theorem rl_ug_w11_stage1 : buildRInf 31 783 200 1 = rIL_ug_w11_stage1 := by decide +kernel
private theorem ug_w11_stage1_0 : pluckerChunk 175 54 54 26 229 31 27 cML_ug_w11_stage1 rIL_ug_w11_stage1 783 26 257 0 0 = (229733, 7772988) := by decide +kernel
private theorem ug_w11_stage1_1 : pluckerChunk 175 54 54 26 229 31 27 cML_ug_w11_stage1 rIL_ug_w11_stage1 783 26 231 229733 7772988 = (1542681, 55631220) := by decide +kernel
private theorem ug_w11_stage1_2 : pluckerChunk 175 54 54 26 229 31 27 cML_ug_w11_stage1 rIL_ug_w11_stage1 783 26 205 1542681 55631220 = (3580156, 154205492) := by decide +kernel
private theorem ug_w11_stage1_3 : pluckerChunk 175 54 54 26 229 31 27 cML_ug_w11_stage1 rIL_ug_w11_stage1 783 26 179 3580156 154205492 = (5097581, 266789860) := by decide +kernel
private theorem ug_w11_stage1_4 : pluckerChunk 175 54 54 26 229 31 27 cML_ug_w11_stage1 rIL_ug_w11_stage1 783 26 153 5097581 266789860 = (6085698, 365651428) := by decide +kernel
private theorem ug_w11_stage1_5 : pluckerChunk 175 54 54 26 229 31 27 cML_ug_w11_stage1 rIL_ug_w11_stage1 783 26 127 6085698 365651428 = (6545803, 423427683) := by decide +kernel
private theorem ug_w11_stage1_6 : pluckerChunk 175 54 54 26 229 31 27 cML_ug_w11_stage1 rIL_ug_w11_stage1 783 26 101 6545803 423427683 = (6602793, 431934812) := by decide +kernel
private theorem ug_w11_stage1_7 : pluckerChunk 175 54 54 26 229 31 27 cML_ug_w11_stage1 rIL_ug_w11_stage1 783 26 75 6602793 431934812 = (6602793, 431934812) := by decide +kernel
private theorem ug_w11_stage1_8 : pluckerChunk 175 54 54 26 229 31 27 cML_ug_w11_stage1 rIL_ug_w11_stage1 783 26 49 6602793 431934812 = (6602793, 431934812) := by decide +kernel
private theorem ug_w11_stage1_9 : pluckerChunk 175 54 54 26 229 31 27 cML_ug_w11_stage1 rIL_ug_w11_stage1 783 26 23 6602793 431934812 = (6602793, 431934812) := by decide +kernel
private theorem ug_w11_stage1_10 : pluckerChunk 175 54 54 26 229 31 27 cML_ug_w11_stage1 rIL_ug_w11_stage1 783 23 0 6602793 431934812 = (6602793, 431934812) := by decide +kernel
private theorem ug_w11_stage1 : pluckerUGFast 175 54 54 26 229 31 = (6602793, 431934812) := by
  apply pluckerUGFast_of_chunk cMF_ug_w11_stage1 root_ug_w11_stage1 cm_ug_w11_stage1 rl_ug_w11_stage1
  rw [show 54 + 229 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage1_0]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage1_1]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage1_2]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage1_3]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage1_4]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage1_5]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage1_6]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage1_7]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage1_8]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage1_9]
  exact ug_w11_stage1_10
private def cML_other_w11_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 458, 483, 507, 530, 552, 573, 593, 612, 630, 647, 663, 678, 692, 705, 717, 728, 738, 747, 755, 762, 768, 773, 777, 780, 782]
private def rIL_other_w11_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763]
private theorem cMF_other_w11_stage1 : cFastB 54 54 26 229 54 54 = 783 := by decide +kernel
private theorem root_other_w11_stage1 : Nat.sqrt 783 = 27 := by decide +kernel
private theorem cm_other_w11_stage1 : buildCMid 54 54 26 229 (nmin (175 + 1) 54) 0 = cML_other_w11_stage1 := by decide +kernel
private theorem rl_other_w11_stage1 : buildRInf 11 783 200 1 = rIL_other_w11_stage1 := by decide +kernel
private theorem other_w11_stage1_0 : pluckerChunk 175 54 54 26 229 11 27 cML_other_w11_stage1 rIL_other_w11_stage1 783 26 257 0 0 = (264313, 3656008) := by decide +kernel
private theorem other_w11_stage1_1 : pluckerChunk 175 54 54 26 229 11 27 cML_other_w11_stage1 rIL_other_w11_stage1 783 26 231 264313 3656008 = (1797741, 28850820) := by decide +kernel
private theorem other_w11_stage1_2 : pluckerChunk 175 54 54 26 229 11 27 cML_other_w11_stage1 rIL_other_w11_stage1 783 26 205 1797741 28850820 = (4278358, 94769392) := by decide +kernel
private theorem other_w11_stage1_3 : pluckerChunk 175 54 54 26 229 11 27 cML_other_w11_stage1 rIL_other_w11_stage1 783 26 179 4278358 94769392 = (6262962, 196191111) := by decide +kernel
private theorem other_w11_stage1_4 : pluckerChunk 175 54 54 26 229 11 27 cML_other_w11_stage1 rIL_other_w11_stage1 783 26 153 6262962 196191111 = (7718273, 308182861) := by decide +kernel
private theorem other_w11_stage1_5 : pluckerChunk 175 54 54 26 229 11 27 cML_other_w11_stage1 rIL_other_w11_stage1 783 26 127 7718273 308182861 = (8644276, 403221883) := by decide +kernel
private theorem other_w11_stage1_6 : pluckerChunk 175 54 54 26 229 11 27 cML_other_w11_stage1 rIL_other_w11_stage1 783 26 101 8644276 403221883 = (9047462, 454669870) := by decide +kernel
private theorem other_w11_stage1_7 : pluckerChunk 175 54 54 26 229 11 27 cML_other_w11_stage1 rIL_other_w11_stage1 783 26 75 9047462 454669870 = (9095807, 461948682) := by decide +kernel
private theorem other_w11_stage1_8 : pluckerChunk 175 54 54 26 229 11 27 cML_other_w11_stage1 rIL_other_w11_stage1 783 26 49 9095807 461948682 = (9095807, 461948682) := by decide +kernel
private theorem other_w11_stage1_9 : pluckerChunk 175 54 54 26 229 11 27 cML_other_w11_stage1 rIL_other_w11_stage1 783 26 23 9095807 461948682 = (9095807, 461948682) := by decide +kernel
private theorem other_w11_stage1_10 : pluckerChunk 175 54 54 26 229 11 27 cML_other_w11_stage1 rIL_other_w11_stage1 783 23 0 9095807 461948682 = (9095807, 461948682) := by decide +kernel
private theorem other_w11_stage1 : pluckerUGFast 175 54 54 26 229 11 = (9095807, 461948682) := by
  apply pluckerUGFast_of_chunk cMF_other_w11_stage1 root_other_w11_stage1 cm_other_w11_stage1 rl_other_w11_stage1
  rw [show 54 + 229 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage1_0]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage1_1]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage1_2]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage1_3]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage1_4]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage1_5]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage1_6]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage1_7]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage1_8]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage1_9]
  exact other_w11_stage1_10
theorem w11_stage1 : skewCheck 2751 2900 25000 11 ⟨128,175,54,54,26,31,127⟩ = true :=
  skewCheck_of_vals stats_w11_stage1 rank_w11_stage1 other_w11_stage1 ug_w11_stage1 (by decide +kernel)

private theorem stats_w11_stage2 : triStatsFast 170 53 53 25 = (108953, 10657036, 3731312) := by decide +kernel
private theorem rank_w11_stage2_0 : triRankChunk 125 53 53 25 70 101 0 = 451348 := by decide +kernel
private theorem rank_w11_stage2_1 : triRankChunk 125 53 53 25 70 31 451348 = 3424060 := by decide +kernel
private theorem rank_w11_stage2_2 : triRankChunk 125 53 53 25 31 0 3424060 = 3979559 := by decide +kernel
private theorem rank_w11_stage2 : triRankFastB 125 170 53 53 25 = 3979559 := by
  apply triRankFastB_of_chunk
  rw [show 170 + 1 = 70 + 101 by decide, triRankChunk_add, Nat.zero_add, rank_w11_stage2_0]
  rw [show 101 = 70 + 31 by decide, triRankChunk_add, Nat.zero_add, rank_w11_stage2_1]
  exact rank_w11_stage2_2
private def cML_ug_w11_stage2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 454, 478, 501, 523, 544, 564, 583, 601, 618, 634, 649, 663, 676, 688, 699, 709, 718, 726, 733, 739, 744, 748, 751, 753]
private def rIL_ug_w11_stage2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 506, 544, 582, 621, 660, 700, 740]
private theorem cMF_ug_w11_stage2 : cFastB 53 53 25 223 53 53 = 754 := by decide +kernel
private theorem root_ug_w11_stage2 : Nat.sqrt 754 = 27 := by decide +kernel
private theorem cm_ug_w11_stage2 : buildCMid 53 53 25 223 (nmin (170 + 1) 53) 0 = cML_ug_w11_stage2 := by decide +kernel
private theorem rl_ug_w11_stage2 : buildRInf 24 754 200 1 = rIL_ug_w11_stage2 := by decide +kernel
private theorem ug_w11_stage2_0 : pluckerChunk 170 53 53 25 223 24 27 cML_ug_w11_stage2 rIL_ug_w11_stage2 754 26 250 0 0 = (233191, 6257579) := by decide +kernel
private theorem ug_w11_stage2_1 : pluckerChunk 170 53 53 25 223 24 27 cML_ug_w11_stage2 rIL_ug_w11_stage2 754 26 224 233191 6257579 = (1568187, 45571353) := by decide +kernel
private theorem ug_w11_stage2_2 : pluckerChunk 170 53 53 25 223 24 27 cML_ug_w11_stage2 rIL_ug_w11_stage2 754 26 198 1568187 45571353 = (3569328, 129799104) := by decide +kernel
private theorem ug_w11_stage2_3 : pluckerChunk 170 53 53 25 223 24 27 cML_ug_w11_stage2 rIL_ug_w11_stage2 754 26 172 3569328 129799104 = (5063678, 231390763) := by decide +kernel
private theorem ug_w11_stage2_4 : pluckerChunk 170 53 53 25 223 24 27 cML_ug_w11_stage2 rIL_ug_w11_stage2 754 26 146 5063678 231390763 = (6048324, 323784090) := by decide +kernel
private theorem ug_w11_stage2_5 : pluckerChunk 170 53 53 25 223 24 27 cML_ug_w11_stage2 rIL_ug_w11_stage2 754 26 120 6048324 323784090 = (6523891, 380548104) := by decide +kernel
private theorem ug_w11_stage2_6 : pluckerChunk 170 53 53 25 223 24 27 cML_ug_w11_stage2 rIL_ug_w11_stage2 754 26 94 6523891 380548104 = (6592438, 390352976) := by decide +kernel
private theorem ug_w11_stage2_7 : pluckerChunk 170 53 53 25 223 24 27 cML_ug_w11_stage2 rIL_ug_w11_stage2 754 26 68 6592438 390352976 = (6592438, 390352976) := by decide +kernel
private theorem ug_w11_stage2_8 : pluckerChunk 170 53 53 25 223 24 27 cML_ug_w11_stage2 rIL_ug_w11_stage2 754 26 42 6592438 390352976 = (6592438, 390352976) := by decide +kernel
private theorem ug_w11_stage2_9 : pluckerChunk 170 53 53 25 223 24 27 cML_ug_w11_stage2 rIL_ug_w11_stage2 754 26 16 6592438 390352976 = (6592438, 390352976) := by decide +kernel
private theorem ug_w11_stage2_10 : pluckerChunk 170 53 53 25 223 24 27 cML_ug_w11_stage2 rIL_ug_w11_stage2 754 16 0 6592438 390352976 = (6592438, 390352976) := by decide +kernel
private theorem ug_w11_stage2 : pluckerUGFast 170 53 53 25 223 24 = (6592438, 390352976) := by
  apply pluckerUGFast_of_chunk cMF_ug_w11_stage2 root_ug_w11_stage2 cm_ug_w11_stage2 rl_ug_w11_stage2
  rw [show 53 + 223 = 26 + 250 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage2_0]
  rw [show 250 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage2_1]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage2_2]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage2_3]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage2_4]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage2_5]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage2_6]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage2_7]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage2_8]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage2_9]
  exact ug_w11_stage2_10
private def cML_other_w11_stage2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 454, 478, 501, 523, 544, 564, 583, 601, 618, 634, 649, 663, 676, 688, 699, 709, 718, 726, 733, 739, 744, 748, 751, 753]
private def rIL_other_w11_stage2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741]
private theorem cMF_other_w11_stage2 : cFastB 53 53 25 223 53 53 = 754 := by decide +kernel
private theorem root_other_w11_stage2 : Nat.sqrt 754 = 27 := by decide +kernel
private theorem cm_other_w11_stage2 : buildCMid 53 53 25 223 (nmin (170 + 1) 53) 0 = cML_other_w11_stage2 := by decide +kernel
private theorem rl_other_w11_stage2 : buildRInf 14 754 200 1 = rIL_other_w11_stage2 := by decide +kernel
private theorem other_w11_stage2_0 : pluckerChunk 170 53 53 25 223 14 27 cML_other_w11_stage2 rIL_other_w11_stage2 754 26 250 0 0 = (250481, 4216379) := by decide +kernel
private theorem other_w11_stage2_1 : pluckerChunk 170 53 53 25 223 14 27 cML_other_w11_stage2 rIL_other_w11_stage2 754 26 224 250481 4216379 = (1695717, 32308683) := by decide +kernel
private theorem other_w11_stage2_2 : pluckerChunk 170 53 53 25 223 14 27 cML_other_w11_stage2 rIL_other_w11_stage2 754 26 198 1695717 32308683 = (3913792, 101119619) := by decide +kernel
private theorem other_w11_stage2_3 : pluckerChunk 170 53 53 25 223 14 27 cML_other_w11_stage2 rIL_other_w11_stage2 754 26 172 3913792 101119619 = (5633510, 198119522) := by decide +kernel
private theorem other_w11_stage2_4 : pluckerChunk 170 53 53 25 223 14 27 cML_other_w11_stage2 rIL_other_w11_stage2 754 26 146 5633510 198119522 = (6843524, 297640229) := by decide +kernel
private theorem other_w11_stage2_5 : pluckerChunk 170 53 53 25 223 14 27 cML_other_w11_stage2 rIL_other_w11_stage2 754 26 120 6843524 297640229 = (7543834, 373177111) := by decide +kernel
private theorem other_w11_stage2_6 : pluckerChunk 170 53 53 25 223 14 27 cML_other_w11_stage2 rIL_other_w11_stage2 754 26 94 7543834 373177111 = (7762286, 402106224) := by decide +kernel
private theorem other_w11_stage2_7 : pluckerChunk 170 53 53 25 223 14 27 cML_other_w11_stage2 rIL_other_w11_stage2 754 26 68 7762286 402106224 = (7768151, 403021681) := by decide +kernel
private theorem other_w11_stage2_8 : pluckerChunk 170 53 53 25 223 14 27 cML_other_w11_stage2 rIL_other_w11_stage2 754 26 42 7768151 403021681 = (7768151, 403021681) := by decide +kernel
private theorem other_w11_stage2_9 : pluckerChunk 170 53 53 25 223 14 27 cML_other_w11_stage2 rIL_other_w11_stage2 754 26 16 7768151 403021681 = (7768151, 403021681) := by decide +kernel
private theorem other_w11_stage2_10 : pluckerChunk 170 53 53 25 223 14 27 cML_other_w11_stage2 rIL_other_w11_stage2 754 16 0 7768151 403021681 = (7768151, 403021681) := by decide +kernel
private theorem other_w11_stage2 : pluckerUGFast 170 53 53 25 223 14 = (7768151, 403021681) := by
  apply pluckerUGFast_of_chunk cMF_other_w11_stage2 root_other_w11_stage2 cm_other_w11_stage2 rl_other_w11_stage2
  rw [show 53 + 223 = 26 + 250 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage2_0]
  rw [show 250 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage2_1]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage2_2]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage2_3]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage2_4]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage2_5]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage2_6]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage2_7]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage2_8]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage2_9]
  exact other_w11_stage2_10
theorem w11_stage2 : skewCheck 2751 2900 25000 14 ⟨125,170,53,53,25,24,124⟩ = true :=
  skewCheck_of_vals stats_w11_stage2 rank_w11_stage2 other_w11_stage2 ug_w11_stage2 (by decide +kernel)

private theorem stats_w11_stage3 : triStatsFast 168 53 53 25 = (107445, 10401430, 3678350) := by decide +kernel
private theorem rank_w11_stage3_0 : triRankChunk 123 53 53 25 70 99 0 = 451348 := by decide +kernel
private theorem rank_w11_stage3_1 : triRankChunk 123 53 53 25 70 29 451348 = 3374240 := by decide +kernel
private theorem rank_w11_stage3_2 : triRankChunk 123 53 53 25 29 0 3374240 = 3831775 := by decide +kernel
private theorem rank_w11_stage3 : triRankFastB 123 168 53 53 25 = 3831775 := by
  apply triRankFastB_of_chunk
  rw [show 168 + 1 = 70 + 99 by decide, triRankChunk_add, Nat.zero_add, rank_w11_stage3_0]
  rw [show 99 = 70 + 29 by decide, triRankChunk_add, Nat.zero_add, rank_w11_stage3_1]
  exact rank_w11_stage3_2
private def cML_ug_w11_stage3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 454, 478, 501, 523, 544, 564, 583, 601, 618, 634, 649, 663, 676, 688, 699, 709, 718, 726, 733, 739, 744, 748, 751, 753]
private def rIL_ug_w11_stage3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702, 739]
private theorem cMF_ug_w11_stage3 : cFastB 53 53 25 221 53 53 = 754 := by decide +kernel
private theorem root_ug_w11_stage3 : Nat.sqrt 754 = 27 := by decide +kernel
private theorem cm_ug_w11_stage3 : buildCMid 53 53 25 221 (nmin (168 + 1) 53) 0 = cML_ug_w11_stage3 := by decide +kernel
private theorem rl_ug_w11_stage3 : buildRInf 20 754 200 1 = rIL_ug_w11_stage3 := by decide +kernel
private theorem ug_w11_stage3_0 : pluckerChunk 168 53 53 25 221 20 27 cML_ug_w11_stage3 rIL_ug_w11_stage3 754 26 248 0 0 = (236649, 5403705) := by decide +kernel
private theorem ug_w11_stage3_1 : pluckerChunk 168 53 53 25 221 20 27 cML_ug_w11_stage3 rIL_ug_w11_stage3 754 26 222 236649 5403705 = (1593693, 39935481) := by decide +kernel
private theorem ug_w11_stage3_2 : pluckerChunk 168 53 53 25 221 20 27 cML_ug_w11_stage3 rIL_ug_w11_stage3 754 26 196 1593693 39935481 = (3638581, 117338488) := by decide +kernel
private theorem ug_w11_stage3_3 : pluckerChunk 168 53 53 25 221 20 27 cML_ug_w11_stage3 rIL_ug_w11_stage3 754 26 170 3638581 117338488 = (5177781, 215346645) := by decide +kernel
private theorem ug_w11_stage3_4 : pluckerChunk 168 53 53 25 221 20 27 cML_ug_w11_stage3 rIL_ug_w11_stage3 754 26 144 5177781 215346645 = (6207277, 307508078) := by decide +kernel
private theorem ug_w11_stage3_5 : pluckerChunk 168 53 53 25 221 20 27 cML_ug_w11_stage3 rIL_ug_w11_stage3 754 26 118 6207277 307508078 = (6727325, 367346835) := by decide +kernel
private theorem ug_w11_stage3_6 : pluckerChunk 168 53 53 25 221 20 27 cML_ug_w11_stage3 rIL_ug_w11_stage3 754 26 92 6727325 367346835 = (6819313, 380124332) := by decide +kernel
private theorem ug_w11_stage3_7 : pluckerChunk 168 53 53 25 221 20 27 cML_ug_w11_stage3 rIL_ug_w11_stage3 754 26 66 6819313 380124332 = (6819313, 380124332) := by decide +kernel
private theorem ug_w11_stage3_8 : pluckerChunk 168 53 53 25 221 20 27 cML_ug_w11_stage3 rIL_ug_w11_stage3 754 26 40 6819313 380124332 = (6819313, 380124332) := by decide +kernel
private theorem ug_w11_stage3_9 : pluckerChunk 168 53 53 25 221 20 27 cML_ug_w11_stage3 rIL_ug_w11_stage3 754 26 14 6819313 380124332 = (6819313, 380124332) := by decide +kernel
private theorem ug_w11_stage3_10 : pluckerChunk 168 53 53 25 221 20 27 cML_ug_w11_stage3 rIL_ug_w11_stage3 754 14 0 6819313 380124332 = (6819313, 380124332) := by decide +kernel
private theorem ug_w11_stage3 : pluckerUGFast 168 53 53 25 221 20 = (6819313, 380124332) := by
  apply pluckerUGFast_of_chunk cMF_ug_w11_stage3 root_ug_w11_stage3 cm_ug_w11_stage3 rl_ug_w11_stage3
  rw [show 53 + 221 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage3_0]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage3_1]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage3_2]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage3_3]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage3_4]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage3_5]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage3_6]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage3_7]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage3_8]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage3_9]
  exact ug_w11_stage3_10
private def cML_other_w11_stage3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 454, 478, 501, 523, 544, 564, 583, 601, 618, 634, 649, 663, 676, 688, 699, 709, 718, 726, 733, 739, 744, 748, 751, 753]
private def rIL_other_w11_stage3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597, 630, 663, 697, 731]
private theorem cMF_other_w11_stage3 : cFastB 53 53 25 221 53 53 = 754 := by decide +kernel
private theorem root_other_w11_stage3 : Nat.sqrt 754 = 27 := by decide +kernel
private theorem cm_other_w11_stage3 : buildCMid 53 53 25 221 (nmin (168 + 1) 53) 0 = cML_other_w11_stage3 := by decide +kernel
private theorem rl_other_w11_stage3 : buildRInf 17 754 200 1 = rIL_other_w11_stage3 := by decide +kernel
private theorem other_w11_stage3_0 : pluckerChunk 168 53 53 25 221 17 27 cML_other_w11_stage3 rIL_other_w11_stage3 754 26 248 0 0 = (241836, 4796532) := by decide +kernel
private theorem other_w11_stage3_1 : pluckerChunk 168 53 53 25 221 17 27 cML_other_w11_stage3 rIL_other_w11_stage3 754 26 222 241836 4796532 = (1631952, 35994939) := by decide +kernel
private theorem other_w11_stage3_2 : pluckerChunk 168 53 53 25 221 17 27 cML_other_w11_stage3 rIL_other_w11_stage3 754 26 196 1631952 35994939 = (3742129, 108839970) := by decide +kernel
private theorem other_w11_stage3_3 : pluckerChunk 168 53 53 25 221 17 27 cML_other_w11_stage3 rIL_other_w11_stage3 754 26 170 3742129 108839970 = (5348955, 205570409) := by decide +kernel
private theorem other_w11_stage3_4 : pluckerChunk 168 53 53 25 221 17 27 cML_other_w11_stage3 rIL_other_w11_stage3 754 26 144 5348955 205570409 = (6446077, 299970676) := by decide +kernel
private theorem other_w11_stage3_5 : pluckerChunk 168 53 53 25 221 17 27 cML_other_w11_stage3 rIL_other_w11_stage3 754 26 118 6446077 299970676 = (7033534, 365539790) := by decide +kernel
private theorem other_w11_stage3_6 : pluckerChunk 168 53 53 25 221 17 27 cML_other_w11_stage3 rIL_other_w11_stage3 754 26 92 7033534 365539790 = (7167564, 383739690) := by decide +kernel
private theorem other_w11_stage3_7 : pluckerChunk 168 53 53 25 221 17 27 cML_other_w11_stage3 rIL_other_w11_stage3 754 26 66 7167564 383739690 = (7167838, 383784141) := by decide +kernel
private theorem other_w11_stage3_8 : pluckerChunk 168 53 53 25 221 17 27 cML_other_w11_stage3 rIL_other_w11_stage3 754 26 40 7167838 383784141 = (7167838, 383784141) := by decide +kernel
private theorem other_w11_stage3_9 : pluckerChunk 168 53 53 25 221 17 27 cML_other_w11_stage3 rIL_other_w11_stage3 754 26 14 7167838 383784141 = (7167838, 383784141) := by decide +kernel
private theorem other_w11_stage3_10 : pluckerChunk 168 53 53 25 221 17 27 cML_other_w11_stage3 rIL_other_w11_stage3 754 14 0 7167838 383784141 = (7167838, 383784141) := by decide +kernel
private theorem other_w11_stage3 : pluckerUGFast 168 53 53 25 221 17 = (7167838, 383784141) := by
  apply pluckerUGFast_of_chunk cMF_other_w11_stage3 root_other_w11_stage3 cm_other_w11_stage3 rl_other_w11_stage3
  rw [show 53 + 221 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage3_0]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage3_1]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage3_2]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage3_3]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage3_4]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage3_5]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage3_6]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage3_7]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage3_8]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage3_9]
  exact other_w11_stage3_10
theorem w11_stage3 : skewCheck 2751 2900 25000 17 ⟨123,168,53,53,25,20,125⟩ = true :=
  skewCheck_of_vals stats_w11_stage3 rank_w11_stage3 other_w11_stage3 ug_w11_stage3 (by decide +kernel)

private theorem stats_w11_stage4 : triStatsFast 151 47 47 22 = (76843, 6674577, 2331050) := by decide +kernel
private theorem rank_w11_stage4_0 : triRankChunk 111 47 47 22 70 82 0 = 407337 := by decide +kernel
private theorem rank_w11_stage4_1 : triRankChunk 111 47 47 22 70 12 407337 = 2457136 := by decide +kernel
private theorem rank_w11_stage4_2 : triRankChunk 111 47 47 22 12 0 2457136 = 2494537 := by decide +kernel
private theorem rank_w11_stage4 : triRankFastB 111 151 47 47 22 = 2494537 := by
  apply triRankFastB_of_chunk
  rw [show 151 + 1 = 70 + 82 by decide, triRankChunk_add, Nat.zero_add, rank_w11_stage4_0]
  rw [show 82 = 70 + 12 by decide, triRankChunk_add, Nat.zero_add, rank_w11_stage4_1]
  exact rank_w11_stage4_2
private def cML_ug_w11_stage4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 367, 388, 408, 427, 445, 462, 478, 493, 507, 520, 532, 543, 553, 562, 570, 577, 583, 588, 592, 595, 597]
private def rIL_ug_w11_stage4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597]
private theorem cMF_ug_w11_stage4 : cFastB 47 47 22 198 47 47 = 598 := by decide +kernel
private theorem root_ug_w11_stage4 : Nat.sqrt 598 = 24 := by decide +kernel
private theorem cm_ug_w11_stage4 : buildCMid 47 47 22 198 (nmin (151 + 1) 47) 0 = cML_ug_w11_stage4 := by decide +kernel
private theorem rl_ug_w11_stage4 : buildRInf 17 598 200 1 = rIL_ug_w11_stage4 := by decide +kernel
private theorem ug_w11_stage4_0 : pluckerChunk 151 47 47 22 198 17 24 cML_ug_w11_stage4 rIL_ug_w11_stage4 598 26 219 0 0 = (212443, 4214146) := by decide +kernel
private theorem ug_w11_stage4_1 : pluckerChunk 151 47 47 22 198 17 24 cML_ug_w11_stage4 rIL_ug_w11_stage4 598 26 193 212443 4214146 = (1385521, 31065557) := by decide +kernel
private theorem ug_w11_stage4_2 : pluckerChunk 151 47 47 22 198 17 24 cML_ug_w11_stage4 rIL_ug_w11_stage4 598 26 167 1385521 31065557 = (2757435, 85816343) := by decide +kernel
private theorem ug_w11_stage4_3 : pluckerChunk 151 47 47 22 198 17 24 cML_ug_w11_stage4 rIL_ug_w11_stage4 598 26 141 2757435 85816343 = (3725207, 149447430) := by decide +kernel
private theorem ug_w11_stage4_4 : pluckerChunk 151 47 47 22 198 17 24 cML_ug_w11_stage4 rIL_ug_w11_stage4 598 26 115 3725207 149447430 = (4288731, 200946345) := by decide +kernel
private theorem ug_w11_stage4_5 : pluckerChunk 151 47 47 22 198 17 24 cML_ug_w11_stage4 rIL_ug_w11_stage4 598 26 89 4288731 200946345 = (4462633, 221080974) := by decide +kernel
private theorem ug_w11_stage4_6 : pluckerChunk 151 47 47 22 198 17 24 cML_ug_w11_stage4 rIL_ug_w11_stage4 598 26 63 4462633 221080974 = (4465311, 221455304) := by decide +kernel
private theorem ug_w11_stage4_7 : pluckerChunk 151 47 47 22 198 17 24 cML_ug_w11_stage4 rIL_ug_w11_stage4 598 26 37 4465311 221455304 = (4465311, 221455304) := by decide +kernel
private theorem ug_w11_stage4_8 : pluckerChunk 151 47 47 22 198 17 24 cML_ug_w11_stage4 rIL_ug_w11_stage4 598 26 11 4465311 221455304 = (4465311, 221455304) := by decide +kernel
private theorem ug_w11_stage4_9 : pluckerChunk 151 47 47 22 198 17 24 cML_ug_w11_stage4 rIL_ug_w11_stage4 598 11 0 4465311 221455304 = (4465311, 221455304) := by decide +kernel
private theorem ug_w11_stage4 : pluckerUGFast 151 47 47 22 198 17 = (4465311, 221455304) := by
  apply pluckerUGFast_of_chunk cMF_ug_w11_stage4 root_ug_w11_stage4 cm_ug_w11_stage4 rl_ug_w11_stage4
  rw [show 47 + 198 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage4_0]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage4_1]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage4_2]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage4_3]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage4_4]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage4_5]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage4_6]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage4_7]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage4_8]
  exact ug_w11_stage4_9
private def cML_other_w11_stage4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 367, 388, 408, 427, 445, 462, 478, 493, 507, 520, 532, 543, 553, 562, 570, 577, 583, 588, 592, 595, 597]
private def rIL_other_w11_stage4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584]
private theorem cMF_other_w11_stage4 : cFastB 47 47 22 198 47 47 = 598 := by decide +kernel
private theorem root_other_w11_stage4 : Nat.sqrt 598 = 24 := by decide +kernel
private theorem cm_other_w11_stage4 : buildCMid 47 47 22 198 (nmin (151 + 1) 47) 0 = cML_other_w11_stage4 := by decide +kernel
private theorem rl_other_w11_stage4 : buildRInf 16 598 200 1 = rIL_other_w11_stage4 := by decide +kernel
private theorem other_w11_stage4_0 : pluckerChunk 151 47 47 22 198 16 24 cML_other_w11_stage4 rIL_other_w11_stage4 598 26 219 0 0 = (214172, 4034232) := by decide +kernel
private theorem other_w11_stage4_1 : pluckerChunk 151 47 47 22 198 16 24 cML_other_w11_stage4 rIL_other_w11_stage4 598 26 193 214172 4034232 = (1398130, 29936667) := by decide +kernel
private theorem other_w11_stage4_2 : pluckerChunk 151 47 47 22 198 16 24 cML_other_w11_stage4 rIL_other_w11_stage4 598 26 167 1398130 29936667 = (2787830, 83801463) := by decide +kernel
private theorem other_w11_stage4_3 : pluckerChunk 151 47 47 22 198 16 24 cML_other_w11_stage4 rIL_other_w11_stage4 598 26 141 2787830 83801463 = (3773516, 147467546) := by decide +kernel
private theorem other_w11_stage4_4 : pluckerChunk 151 47 47 22 198 16 24 cML_other_w11_stage4 rIL_other_w11_stage4 598 26 115 3773516 147467546 = (4354954, 199932985) := by decide +kernel
private theorem other_w11_stage4_5 : pluckerChunk 151 47 47 22 198 16 24 cML_other_w11_stage4 rIL_other_w11_stage4 598 26 89 4354954 199932985 = (4544284, 221651694) := by decide +kernel
private theorem other_w11_stage4_6 : pluckerChunk 151 47 47 22 198 16 24 cML_other_w11_stage4 rIL_other_w11_stage4 598 26 63 4544284 221651694 = (4548554, 222242084) := by decide +kernel
private theorem other_w11_stage4_7 : pluckerChunk 151 47 47 22 198 16 24 cML_other_w11_stage4 rIL_other_w11_stage4 598 26 37 4548554 222242084 = (4548554, 222242084) := by decide +kernel
private theorem other_w11_stage4_8 : pluckerChunk 151 47 47 22 198 16 24 cML_other_w11_stage4 rIL_other_w11_stage4 598 26 11 4548554 222242084 = (4548554, 222242084) := by decide +kernel
private theorem other_w11_stage4_9 : pluckerChunk 151 47 47 22 198 16 24 cML_other_w11_stage4 rIL_other_w11_stage4 598 11 0 4548554 222242084 = (4548554, 222242084) := by decide +kernel
private theorem other_w11_stage4 : pluckerUGFast 151 47 47 22 198 16 = (4548554, 222242084) := by
  apply pluckerUGFast_of_chunk cMF_other_w11_stage4 root_other_w11_stage4 cm_other_w11_stage4 rl_other_w11_stage4
  rw [show 47 + 198 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage4_0]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage4_1]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage4_2]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage4_3]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage4_4]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage4_5]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage4_6]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage4_7]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage4_8]
  exact other_w11_stage4_9
theorem w11_stage4 : skewCheck 2751 2900 25000 16 ⟨111,151,47,47,22,17,125⟩ = true :=
  skewCheck_of_vals stats_w11_stage4 rank_w11_stage4 other_w11_stage4 ug_w11_stage4 (by decide +kernel)

private theorem stats_w11_stage5 : triStatsFast 161 49 49 18 = (83600, 7718864, 2573778) := by decide +kernel
private theorem rank_w11_stage5_0 : triRankChunk 118 49 49 18 70 92 0 = 374221 := by decide +kernel
private theorem rank_w11_stage5_1 : triRankChunk 118 49 49 18 70 22 374221 = 2680880 := by decide +kernel
private theorem rank_w11_stage5_2 : triRankChunk 118 49 49 18 22 0 2680880 = 2886859 := by decide +kernel
private theorem rank_w11_stage5 : triRankFastB 118 161 49 49 18 = 2886859 := by
  apply triRankFastB_of_chunk
  rw [show 161 + 1 = 70 + 92 by decide, triRankChunk_add, Nat.zero_add, rank_w11_stage5_0]
  rw [show 92 = 70 + 22 by decide, triRankChunk_add, Nat.zero_add, rank_w11_stage5_1]
  exact rank_w11_stage5_2
private def cML_ug_w11_stage5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 380, 399, 418, 437, 455, 472, 488, 503, 517, 530, 542, 553, 563, 572, 580, 587, 593, 598, 602, 605, 607]
private def rIL_ug_w11_stage5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601]
private theorem cMF_ug_w11_stage5 : cFastB 49 49 18 210 49 49 = 608 := by decide +kernel
private theorem root_ug_w11_stage5 : Nat.sqrt 608 = 24 := by decide +kernel
private theorem cm_ug_w11_stage5 : buildCMid 49 49 18 210 (nmin (161 + 1) 49) 0 = cML_ug_w11_stage5 := by decide +kernel
private theorem rl_ug_w11_stage5 : buildRInf 15 608 200 1 = rIL_ug_w11_stage5 := by decide +kernel
private theorem ug_w11_stage5_0 : pluckerChunk 161 49 49 18 210 15 24 cML_ug_w11_stage5 rIL_ug_w11_stage5 608 26 233 0 0 = (233191, 4158860) := by decide +kernel
private theorem ug_w11_stage5_1 : pluckerChunk 161 49 49 18 210 15 24 cML_ug_w11_stage5 rIL_ug_w11_stage5 608 26 207 233191 4158860 = (1521816, 31028993) := by decide +kernel
private theorem ug_w11_stage5_2 : pluckerChunk 161 49 49 18 210 15 24 cML_ug_w11_stage5 rIL_ug_w11_stage5 608 26 181 1521816 31028993 = (3113703, 89213612) := by decide +kernel
private theorem ug_w11_stage5_3 : pluckerChunk 161 49 49 18 210 15 24 cML_ug_w11_stage5 rIL_ug_w11_stage5 608 26 155 3113703 89213612 = (4295559, 162937028) := by decide +kernel
private theorem ug_w11_stage5_4 : pluckerChunk 161 49 49 18 210 15 24 cML_ug_w11_stage5 rIL_ug_w11_stage5 608 26 129 4295559 162937028 = (5066407, 230917148) := by decide +kernel
private theorem ug_w11_stage5_5 : pluckerChunk 161 49 49 18 210 15 24 cML_ug_w11_stage5 rIL_ug_w11_stage5 608 26 103 5066407 230917148 = (5426872, 271852987) := by decide +kernel
private theorem ug_w11_stage5_6 : pluckerChunk 161 49 49 18 210 15 24 cML_ug_w11_stage5 rIL_ug_w11_stage5 608 26 77 5426872 271852987 = (5472179, 278053844) := by decide +kernel
private theorem ug_w11_stage5_7 : pluckerChunk 161 49 49 18 210 15 24 cML_ug_w11_stage5 rIL_ug_w11_stage5 608 26 51 5472179 278053844 = (5472179, 278053844) := by decide +kernel
private theorem ug_w11_stage5_8 : pluckerChunk 161 49 49 18 210 15 24 cML_ug_w11_stage5 rIL_ug_w11_stage5 608 26 25 5472179 278053844 = (5472179, 278053844) := by decide +kernel
private theorem ug_w11_stage5_9 : pluckerChunk 161 49 49 18 210 15 24 cML_ug_w11_stage5 rIL_ug_w11_stage5 608 25 0 5472179 278053844 = (5472179, 278053844) := by decide +kernel
private theorem ug_w11_stage5 : pluckerUGFast 161 49 49 18 210 15 = (5472179, 278053844) := by
  apply pluckerUGFast_of_chunk cMF_ug_w11_stage5 root_ug_w11_stage5 cm_ug_w11_stage5 rl_ug_w11_stage5
  rw [show 49 + 210 = 26 + 233 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage5_0]
  rw [show 233 = 26 + 207 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage5_1]
  rw [show 207 = 26 + 181 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage5_2]
  rw [show 181 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage5_3]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage5_4]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage5_5]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage5_6]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage5_7]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage5_8]
  exact ug_w11_stage5_9
private def cML_other_w11_stage5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 380, 399, 418, 437, 455, 472, 488, 503, 517, 530, 542, 553, 563, 572, 580, 587, 593, 598, 602, 605, 607]
private def rIL_other_w11_stage5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576]
private theorem cMF_other_w11_stage5 : cFastB 49 49 18 210 49 49 = 608 := by decide +kernel
private theorem root_other_w11_stage5 : Nat.sqrt 608 = 24 := by decide +kernel
private theorem cm_other_w11_stage5 : buildCMid 49 49 18 210 (nmin (161 + 1) 49) 0 = cML_other_w11_stage5 := by decide +kernel
private theorem rl_other_w11_stage5 : buildRInf 18 608 200 1 = rIL_other_w11_stage5 := by decide +kernel
private theorem other_w11_stage5_0 : pluckerChunk 161 49 49 18 210 18 24 cML_other_w11_stage5 rIL_other_w11_stage5 608 26 233 0 0 = (228004, 4750472) := by decide +kernel
private theorem other_w11_stage5_1 : pluckerChunk 161 49 49 18 210 18 24 cML_other_w11_stage5 rIL_other_w11_stage5 608 26 207 228004 4750472 = (1484547, 34737509) := by decide +kernel
private theorem other_w11_stage5_2 : pluckerChunk 161 49 49 18 210 18 24 cML_other_w11_stage5 rIL_other_w11_stage5 608 26 181 1484547 34737509 = (3022524, 96208527) := by decide +kernel
private theorem other_w11_stage5_3 : pluckerChunk 161 49 49 18 210 18 24 cML_other_w11_stage5 rIL_other_w11_stage5 608 26 155 3022524 96208527 = (4149676, 170447939) := by decide +kernel
private theorem other_w11_stage5_4 : pluckerChunk 161 49 49 18 210 18 24 cML_other_w11_stage5 rIL_other_w11_stage5 608 26 129 4149676 170447939 = (4865820, 236099447) := by decide +kernel
private theorem other_w11_stage5_5 : pluckerChunk 161 49 49 18 210 18 24 cML_other_w11_stage5 rIL_other_w11_stage5 608 26 103 4865820 236099447 = (5172741, 272002007) := by decide +kernel
private theorem other_w11_stage5_6 : pluckerChunk 161 49 49 18 210 18 24 cML_other_w11_stage5 rIL_other_w11_stage5 608 26 77 5172741 272002007 = (5198154, 275567533) := by decide +kernel
private theorem other_w11_stage5_7 : pluckerChunk 161 49 49 18 210 18 24 cML_other_w11_stage5 rIL_other_w11_stage5 608 26 51 5198154 275567533 = (5198154, 275567533) := by decide +kernel
private theorem other_w11_stage5_8 : pluckerChunk 161 49 49 18 210 18 24 cML_other_w11_stage5 rIL_other_w11_stage5 608 26 25 5198154 275567533 = (5198154, 275567533) := by decide +kernel
private theorem other_w11_stage5_9 : pluckerChunk 161 49 49 18 210 18 24 cML_other_w11_stage5 rIL_other_w11_stage5 608 25 0 5198154 275567533 = (5198154, 275567533) := by decide +kernel
private theorem other_w11_stage5 : pluckerUGFast 161 49 49 18 210 18 = (5198154, 275567533) := by
  apply pluckerUGFast_of_chunk cMF_other_w11_stage5 root_other_w11_stage5 cm_other_w11_stage5 rl_other_w11_stage5
  rw [show 49 + 210 = 26 + 233 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage5_0]
  rw [show 233 = 26 + 207 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage5_1]
  rw [show 207 = 26 + 181 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage5_2]
  rw [show 181 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage5_3]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage5_4]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage5_5]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage5_6]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage5_7]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage5_8]
  exact other_w11_stage5_9
theorem w11_stage5 : skewCheck 2751 2900 25000 18 ⟨118,161,49,49,18,15,129⟩ = true :=
  skewCheck_of_vals stats_w11_stage5 rank_w11_stage5 other_w11_stage5 ug_w11_stage5 (by decide +kernel)

private theorem stats_w11_stage6 : triStatsFast 149 45 45 16 = (65025, 5550670, 1828775) := by decide +kernel
private theorem rank_w11_stage6_0 : triRankChunk 109 45 45 16 70 80 0 = 338993 := by decide +kernel
private theorem rank_w11_stage6_1 : triRankChunk 109 45 45 16 70 10 338993 = 2051178 := by decide +kernel
private theorem rank_w11_stage6_2 : triRankChunk 109 45 45 16 10 0 2051178 = 2073673 := by decide +kernel
private theorem rank_w11_stage6 : triRankFastB 109 149 45 45 16 = 2073673 := by
  apply triRankFastB_of_chunk
  rw [show 149 + 1 = 70 + 80 by decide, triRankChunk_add, Nat.zero_add, rank_w11_stage6_0]
  rw [show 80 = 70 + 10 by decide, triRankChunk_add, Nat.zero_add, rank_w11_stage6_1]
  exact rank_w11_stage6_2
private def cML_ug_w11_stage6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 323, 340, 357, 374, 390, 405, 419, 432, 444, 455, 465, 474, 482, 489, 495, 500, 504, 507, 509]
private def rIL_ug_w11_stage6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483]
private theorem cMF_ug_w11_stage6 : cFastB 45 45 16 194 45 45 = 510 := by decide +kernel
private theorem root_ug_w11_stage6 : Nat.sqrt 510 = 22 := by decide +kernel
private theorem cm_ug_w11_stage6 : buildCMid 45 45 16 194 (nmin (149 + 1) 45) 0 = cML_ug_w11_stage6 := by decide +kernel
private theorem rl_ug_w11_stage6 : buildRInf 13 510 200 1 = rIL_ug_w11_stage6 := by decide +kernel
private theorem ug_w11_stage6_0 : pluckerChunk 149 45 45 16 194 13 22 cML_ug_w11_stage6 rIL_ug_w11_stage6 510 26 213 0 0 = (215901, 3419058) := by decide +kernel
private theorem ug_w11_stage6_1 : pluckerChunk 149 45 45 16 194 13 22 cML_ug_w11_stage6 rIL_ug_w11_stage6 510 26 187 215901 3419058 = (1328919, 25255293) := by decide +kernel
private theorem ug_w11_stage6_2 : pluckerChunk 149 45 45 16 194 13 22 cML_ug_w11_stage6 rIL_ug_w11_stage6 510 26 161 1328919 25255293 = (2512129, 70127598) := by decide +kernel
private theorem ug_w11_stage6_3 : pluckerChunk 149 45 45 16 194 13 22 cML_ug_w11_stage6 rIL_ug_w11_stage6 510 26 135 2512129 70127598 = (3350785, 123599913) := by decide +kernel
private theorem ug_w11_stage6_4 : pluckerChunk 149 45 45 16 194 13 22 cML_ug_w11_stage6 rIL_ug_w11_stage6 510 26 109 3350785 123599913 = (3844681, 167761680) := by decide +kernel
private theorem ug_w11_stage6_5 : pluckerChunk 149 45 45 16 194 13 22 cML_ug_w11_stage6 rIL_ug_w11_stage6 510 26 83 3844681 167761680 = (4003747, 185878934) := by decide +kernel
private theorem ug_w11_stage6_6 : pluckerChunk 149 45 45 16 194 13 22 cML_ug_w11_stage6 rIL_ug_w11_stage6 510 26 57 4003747 185878934 = (4006941, 186317508) := by decide +kernel
private theorem ug_w11_stage6_7 : pluckerChunk 149 45 45 16 194 13 22 cML_ug_w11_stage6 rIL_ug_w11_stage6 510 26 31 4006941 186317508 = (4006941, 186317508) := by decide +kernel
private theorem ug_w11_stage6_8 : pluckerChunk 149 45 45 16 194 13 22 cML_ug_w11_stage6 rIL_ug_w11_stage6 510 26 5 4006941 186317508 = (4006941, 186317508) := by decide +kernel
private theorem ug_w11_stage6_9 : pluckerChunk 149 45 45 16 194 13 22 cML_ug_w11_stage6 rIL_ug_w11_stage6 510 5 0 4006941 186317508 = (4006941, 186317508) := by decide +kernel
private theorem ug_w11_stage6 : pluckerUGFast 149 45 45 16 194 13 = (4006941, 186317508) := by
  apply pluckerUGFast_of_chunk cMF_ug_w11_stage6 root_ug_w11_stage6 cm_ug_w11_stage6 rl_ug_w11_stage6
  rw [show 45 + 194 = 26 + 213 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage6_0]
  rw [show 213 = 26 + 187 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage6_1]
  rw [show 187 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage6_2]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage6_3]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage6_4]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage6_5]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage6_6]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage6_7]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage6_8]
  exact ug_w11_stage6_9
private def cML_other_w11_stage6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 323, 340, 357, 374, 390, 405, 419, 432, 444, 455, 465, 474, 482, 489, 495, 500, 504, 507, 509]
private def rIL_other_w11_stage6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492]
private theorem cMF_other_w11_stage6 : cFastB 45 45 16 194 45 45 = 510 := by decide +kernel
private theorem root_other_w11_stage6 : Nat.sqrt 510 = 22 := by decide +kernel
private theorem cm_other_w11_stage6 : buildCMid 45 45 16 194 (nmin (149 + 1) 45) 0 = cML_other_w11_stage6 := by decide +kernel
private theorem rl_other_w11_stage6 : buildRInf 16 510 200 1 = rIL_other_w11_stage6 := by decide +kernel
private theorem other_w11_stage6_0 : pluckerChunk 149 45 45 16 194 16 22 cML_other_w11_stage6 rIL_other_w11_stage6 510 26 213 0 0 = (210714, 3969174) := by decide +kernel
private theorem other_w11_stage6_1 : pluckerChunk 149 45 45 16 194 16 22 cML_other_w11_stage6 rIL_other_w11_stage6 510 26 187 210714 3969174 = (1292925, 28516480) := by decide +kernel
private theorem other_w11_stage6_2 : pluckerChunk 149 45 45 16 194 16 22 cML_other_w11_stage6 rIL_other_w11_stage6 510 26 161 1292925 28516480 = (2429734, 75624575) := by decide +kernel
private theorem other_w11_stage6_3 : pluckerChunk 149 45 45 16 194 16 22 cML_other_w11_stage6 rIL_other_w11_stage6 510 26 135 2429734 75624575 = (3221798, 128925706) := by decide +kernel
private theorem other_w11_stage6_4 : pluckerChunk 149 45 45 16 194 16 22 cML_other_w11_stage6 rIL_other_w11_stage6 510 26 109 3221798 128925706 = (3669102, 170493504) := by decide +kernel
private theorem other_w11_stage6_5 : pluckerChunk 149 45 45 16 194 16 22 cML_other_w11_stage6 rIL_other_w11_stage6 510 26 83 3669102 170493504 = (3789066, 184539027) := by decide +kernel
private theorem other_w11_stage6_6 : pluckerChunk 149 45 45 16 194 16 22 cML_other_w11_stage6 rIL_other_w11_stage6 510 26 57 3789066 184539027 = (3789542, 184606724) := by decide +kernel
private theorem other_w11_stage6_7 : pluckerChunk 149 45 45 16 194 16 22 cML_other_w11_stage6 rIL_other_w11_stage6 510 26 31 3789542 184606724 = (3789542, 184606724) := by decide +kernel
private theorem other_w11_stage6_8 : pluckerChunk 149 45 45 16 194 16 22 cML_other_w11_stage6 rIL_other_w11_stage6 510 26 5 3789542 184606724 = (3789542, 184606724) := by decide +kernel
private theorem other_w11_stage6_9 : pluckerChunk 149 45 45 16 194 16 22 cML_other_w11_stage6 rIL_other_w11_stage6 510 5 0 3789542 184606724 = (3789542, 184606724) := by decide +kernel
private theorem other_w11_stage6 : pluckerUGFast 149 45 45 16 194 16 = (3789542, 184606724) := by
  apply pluckerUGFast_of_chunk cMF_other_w11_stage6 root_other_w11_stage6 cm_other_w11_stage6 rl_other_w11_stage6
  rw [show 45 + 194 = 26 + 213 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage6_0]
  rw [show 213 = 26 + 187 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage6_1]
  rw [show 187 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage6_2]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage6_3]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage6_4]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage6_5]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage6_6]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage6_7]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage6_8]
  exact other_w11_stage6_9
theorem w11_stage6 : skewCheck 2751 2900 25000 16 ⟨109,149,45,45,16,13,125⟩ = true :=
  skewCheck_of_vals stats_w11_stage6 rank_w11_stage6 other_w11_stage6 ug_w11_stage6 (by decide +kernel)

private theorem stats_w11_stage7 : triStatsFast 135 41 41 15 = (49896, 3861720, 1283160) := by decide +kernel
private theorem rank_w11_stage7_0 : triRankChunk 99 41 41 15 70 66 0 = 325922 := by decide +kernel
private theorem rank_w11_stage7_1 : triRankChunk 99 41 41 15 66 0 325922 = 1449371 := by decide +kernel
private theorem rank_w11_stage7 : triRankFastB 99 135 41 41 15 = 1449371 := by
  apply triRankFastB_of_chunk
  rw [show 135 + 1 = 70 + 66 by decide, triRankChunk_add, Nat.zero_add, rank_w11_stage7_0]
  exact rank_w11_stage7_1
private def cML_ug_w11_stage7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 312, 327, 341, 354, 366, 377, 387, 396, 404, 411, 417, 422, 426, 429, 431]
private def rIL_ug_w11_stage7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416]
private theorem cMF_ug_w11_stage7 : cFastB 41 41 15 176 41 41 = 432 := by decide +kernel
private theorem root_ug_w11_stage7 : Nat.sqrt 432 = 20 := by decide +kernel
private theorem cm_ug_w11_stage7 : buildCMid 41 41 15 176 (nmin (135 + 1) 41) 0 = cML_ug_w11_stage7 := by decide +kernel
private theorem rl_ug_w11_stage7 : buildRInf 12 432 200 1 = rIL_ug_w11_stage7 := by decide +kernel
private theorem ug_w11_stage7_0 : pluckerChunk 135 41 41 15 176 12 20 cML_ug_w11_stage7 rIL_ug_w11_stage7 432 26 191 0 0 = (193424, 2870188) := by decide +kernel
private theorem ug_w11_stage7_1 : pluckerChunk 135 41 41 15 176 12 20 cML_ug_w11_stage7 rIL_ug_w11_stage7 432 26 165 193424 2870188 = (1102592, 20745259) := by decide +kernel
private theorem ug_w11_stage7_2 : pluckerChunk 135 41 41 15 176 12 20 cML_ug_w11_stage7 rIL_ug_w11_stage7 432 26 139 1102592 20745259 = (1942517, 54543646) := by decide +kernel
private theorem ug_w11_stage7_3 : pluckerChunk 135 41 41 15 176 12 20 cML_ug_w11_stage7 rIL_ug_w11_stage7 432 26 113 1942517 54543646 = (2490415, 90695528) := by decide +kernel
private theorem ug_w11_stage7_4 : pluckerChunk 135 41 41 15 176 12 20 cML_ug_w11_stage7 rIL_ug_w11_stage7 432 26 87 2490415 90695528 = (2746431, 114029476) := by decide +kernel
private theorem ug_w11_stage7_5 : pluckerChunk 135 41 41 15 176 12 20 cML_ug_w11_stage7 rIL_ug_w11_stage7 432 26 61 2746431 114029476 = (2775776, 117361422) := by decide +kernel
private theorem ug_w11_stage7_6 : pluckerChunk 135 41 41 15 176 12 20 cML_ug_w11_stage7 rIL_ug_w11_stage7 432 26 35 2775776 117361422 = (2775776, 117361422) := by decide +kernel
private theorem ug_w11_stage7_7 : pluckerChunk 135 41 41 15 176 12 20 cML_ug_w11_stage7 rIL_ug_w11_stage7 432 26 9 2775776 117361422 = (2775776, 117361422) := by decide +kernel
private theorem ug_w11_stage7_8 : pluckerChunk 135 41 41 15 176 12 20 cML_ug_w11_stage7 rIL_ug_w11_stage7 432 9 0 2775776 117361422 = (2775776, 117361422) := by decide +kernel
private theorem ug_w11_stage7 : pluckerUGFast 135 41 41 15 176 12 = (2775776, 117361422) := by
  apply pluckerUGFast_of_chunk cMF_ug_w11_stage7 root_ug_w11_stage7 cm_ug_w11_stage7 rl_ug_w11_stage7
  rw [show 41 + 176 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage7_0]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage7_1]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage7_2]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage7_3]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage7_4]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage7_5]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage7_6]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage7_7]
  exact ug_w11_stage7_8
private def cML_other_w11_stage7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 312, 327, 341, 354, 366, 377, 387, 396, 404, 411, 417, 422, 426, 429, 431]
private def rIL_other_w11_stage7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424]
private theorem cMF_other_w11_stage7 : cFastB 41 41 15 176 41 41 = 432 := by decide +kernel
private theorem root_other_w11_stage7 : Nat.sqrt 432 = 20 := by decide +kernel
private theorem cm_other_w11_stage7 : buildCMid 41 41 15 176 (nmin (135 + 1) 41) 0 = cML_other_w11_stage7 := by decide +kernel
private theorem rl_other_w11_stage7 : buildRInf 15 432 200 1 = rIL_other_w11_stage7 := by decide +kernel
private theorem other_w11_stage7_0 : pluckerChunk 135 41 41 15 176 15 20 cML_other_w11_stage7 rIL_other_w11_stage7 432 26 191 0 0 = (188237, 3358060) := by decide +kernel
private theorem other_w11_stage7_1 : pluckerChunk 135 41 41 15 176 15 20 cML_other_w11_stage7 rIL_other_w11_stage7 432 26 165 188237 3358060 = (1068113, 23414918) := by decide +kernel
private theorem other_w11_stage7_2 : pluckerChunk 135 41 41 15 176 15 20 cML_other_w11_stage7 rIL_other_w11_stage7 432 26 139 1068113 23414918 = (1868757, 58443782) := by decide +kernel
private theorem other_w11_stage7_3 : pluckerChunk 135 41 41 15 176 15 20 cML_other_w11_stage7 rIL_other_w11_stage7 432 26 113 1868757 58443782 = (2377369, 93783606) := by decide +kernel
private theorem other_w11_stage7_4 : pluckerChunk 135 41 41 15 176 15 20 cML_other_w11_stage7 rIL_other_w11_stage7 432 26 87 2377369 93783606 = (2594574, 114309954) := by decide +kernel
private theorem other_w11_stage7_5 : pluckerChunk 135 41 41 15 176 15 20 cML_other_w11_stage7 rIL_other_w11_stage7 432 26 61 2594574 114309954 = (2610143, 116130482) := by decide +kernel
private theorem other_w11_stage7_6 : pluckerChunk 135 41 41 15 176 15 20 cML_other_w11_stage7 rIL_other_w11_stage7 432 26 35 2610143 116130482 = (2610143, 116130482) := by decide +kernel
private theorem other_w11_stage7_7 : pluckerChunk 135 41 41 15 176 15 20 cML_other_w11_stage7 rIL_other_w11_stage7 432 26 9 2610143 116130482 = (2610143, 116130482) := by decide +kernel
private theorem other_w11_stage7_8 : pluckerChunk 135 41 41 15 176 15 20 cML_other_w11_stage7 rIL_other_w11_stage7 432 9 0 2610143 116130482 = (2610143, 116130482) := by decide +kernel
private theorem other_w11_stage7 : pluckerUGFast 135 41 41 15 176 15 = (2610143, 116130482) := by
  apply pluckerUGFast_of_chunk cMF_other_w11_stage7 root_other_w11_stage7 cm_other_w11_stage7 rl_other_w11_stage7
  rw [show 41 + 176 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage7_0]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage7_1]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage7_2]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage7_3]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage7_4]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage7_5]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage7_6]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage7_7]
  exact other_w11_stage7_8
theorem w11_stage7 : skewCheck 2751 2900 25000 15 ⟨99,135,41,41,15,12,127⟩ = true :=
  skewCheck_of_vals stats_w11_stage7 rank_w11_stage7 other_w11_stage7 ug_w11_stage7 (by decide +kernel)

private theorem stats_w11_stage8 : triStatsFast 126 38 38 15 = (41472, 2993440, 999008) := by decide +kernel
private theorem rank_w11_stage8_0 : triRankChunk 92 38 38 15 70 57 0 = 305906 := by decide +kernel
private theorem rank_w11_stage8_1 : triRankChunk 92 38 38 15 57 0 305906 = 1114454 := by decide +kernel
private theorem rank_w11_stage8 : triRankFastB 92 126 38 38 15 = 1114454 := by
  apply triRankFastB_of_chunk
  rw [show 126 + 1 = 70 + 57 by decide, triRankChunk_add, Nat.zero_add, rank_w11_stage8_0]
  exact rank_w11_stage8_1
private def cML_ug_w11_stage8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 279, 293, 306, 318, 329, 339, 348, 356, 363, 369, 374, 378, 381, 383]
private def rIL_ug_w11_stage8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364]
private theorem cMF_ug_w11_stage8 : cFastB 38 38 15 164 38 38 = 384 := by decide +kernel
private theorem root_ug_w11_stage8 : Nat.sqrt 384 = 19 := by decide +kernel
private theorem cm_ug_w11_stage8 : buildCMid 38 38 15 164 (nmin (126 + 1) 38) 0 = cML_ug_w11_stage8 := by decide +kernel
private theorem rl_ug_w11_stage8 : buildRInf 10 384 200 1 = rIL_ug_w11_stage8 := by decide +kernel
private theorem ug_w11_stage8_0 : pluckerChunk 126 38 38 15 164 10 19 cML_ug_w11_stage8 rIL_ug_w11_stage8 384 26 176 0 0 = (181321, 2328255) := by decide +kernel
private theorem ug_w11_stage8_1 : pluckerChunk 126 38 38 15 164 10 19 cML_ug_w11_stage8 rIL_ug_w11_stage8 384 26 150 181321 2328255 = (973069, 16945953) := by decide +kernel
private theorem ug_w11_stage8_2 : pluckerChunk 126 38 38 15 164 10 19 cML_ug_w11_stage8 rIL_ug_w11_stage8 384 26 124 973069 16945953 = (1643583, 43914583) := by decide +kernel
private theorem ug_w11_stage8_3 : pluckerChunk 126 38 38 15 164 10 19 cML_ug_w11_stage8 rIL_ug_w11_stage8 384 26 98 1643583 43914583 = (2054513, 70965685) := by decide +kernel
private theorem ug_w11_stage8_4 : pluckerChunk 126 38 38 15 164 10 19 cML_ug_w11_stage8 rIL_ug_w11_stage8 384 26 72 2054513 70965685 = (2208255, 84839122) := by decide +kernel
private theorem ug_w11_stage8_5 : pluckerChunk 126 38 38 15 164 10 19 cML_ug_w11_stage8 rIL_ug_w11_stage8 384 26 46 2208255 84839122 = (2214340, 85521425) := by decide +kernel
private theorem ug_w11_stage8_6 : pluckerChunk 126 38 38 15 164 10 19 cML_ug_w11_stage8 rIL_ug_w11_stage8 384 26 20 2214340 85521425 = (2214340, 85521425) := by decide +kernel
private theorem ug_w11_stage8_7 : pluckerChunk 126 38 38 15 164 10 19 cML_ug_w11_stage8 rIL_ug_w11_stage8 384 20 0 2214340 85521425 = (2214340, 85521425) := by decide +kernel
private theorem ug_w11_stage8 : pluckerUGFast 126 38 38 15 164 10 = (2214340, 85521425) := by
  apply pluckerUGFast_of_chunk cMF_ug_w11_stage8 root_ug_w11_stage8 cm_ug_w11_stage8 rl_ug_w11_stage8
  rw [show 38 + 164 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage8_0]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage8_1]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage8_2]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage8_3]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage8_4]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage8_5]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage8_6]
  exact ug_w11_stage8_7
private def cML_other_w11_stage8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 279, 293, 306, 318, 329, 339, 348, 356, 363, 369, 374, 378, 381, 383]
private def rIL_other_w11_stage8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369]
private theorem cMF_other_w11_stage8 : cFastB 38 38 15 164 38 38 = 384 := by decide +kernel
private theorem root_other_w11_stage8 : Nat.sqrt 384 = 19 := by decide +kernel
private theorem cm_other_w11_stage8 : buildCMid 38 38 15 164 (nmin (126 + 1) 38) 0 = cML_other_w11_stage8 := by decide +kernel
private theorem rl_other_w11_stage8 : buildRInf 15 384 200 1 = rIL_other_w11_stage8 := by decide +kernel
private theorem other_w11_stage8_0 : pluckerChunk 126 38 38 15 164 15 19 cML_other_w11_stage8 rIL_other_w11_stage8 384 26 176 0 0 = (172676, 3080860) := by decide +kernel
private theorem other_w11_stage8_1 : pluckerChunk 126 38 38 15 164 15 19 cML_other_w11_stage8 rIL_other_w11_stage8 384 26 150 172676 3080860 = (917575, 20802505) := by decide +kernel
private theorem other_w11_stage8_2 : pluckerChunk 126 38 38 15 164 15 19 cML_other_w11_stage8 rIL_other_w11_stage8 384 26 124 917575 20802505 = (1529251, 49017497) := by decide +kernel
private theorem other_w11_stage8_3 : pluckerChunk 126 38 38 15 164 15 19 cML_other_w11_stage8 rIL_other_w11_stage8 384 26 98 1529251 49017497 = (1881343, 74255385) := by decide +kernel
private theorem other_w11_stage8_4 : pluckerChunk 126 38 38 15 164 15 19 cML_other_w11_stage8 rIL_other_w11_stage8 384 26 72 1881343 74255385 = (1981991, 83860628) := by decide +kernel
private theorem other_w11_stage8_5 : pluckerChunk 126 38 38 15 164 15 19 cML_other_w11_stage8 rIL_other_w11_stage8 384 26 46 1981991 83860628 = (1982407, 83910368) := by decide +kernel
private theorem other_w11_stage8_6 : pluckerChunk 126 38 38 15 164 15 19 cML_other_w11_stage8 rIL_other_w11_stage8 384 26 20 1982407 83910368 = (1982407, 83910368) := by decide +kernel
private theorem other_w11_stage8_7 : pluckerChunk 126 38 38 15 164 15 19 cML_other_w11_stage8 rIL_other_w11_stage8 384 20 0 1982407 83910368 = (1982407, 83910368) := by decide +kernel
private theorem other_w11_stage8 : pluckerUGFast 126 38 38 15 164 15 = (1982407, 83910368) := by
  apply pluckerUGFast_of_chunk cMF_other_w11_stage8 root_other_w11_stage8 cm_other_w11_stage8 rl_other_w11_stage8
  rw [show 38 + 164 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage8_0]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage8_1]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage8_2]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage8_3]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage8_4]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage8_5]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage8_6]
  exact other_w11_stage8_7
theorem w11_stage8 : skewCheck 2751 2900 25000 15 ⟨92,126,38,38,15,10,120⟩ = true :=
  skewCheck_of_vals stats_w11_stage8 rank_w11_stage8 other_w11_stage8 ug_w11_stage8 (by decide +kernel)

private theorem stats_w11_stage9 : triStatsFast 101 30 30 13 = (21924, 1266153, 420903) := by decide +kernel
private theorem rank_w11_stage9_0 : triRankChunk 74 30 30 13 70 32 0 = 254313 := by decide +kernel
private theorem rank_w11_stage9_1 : triRankChunk 74 30 30 13 32 0 254313 = 478236 := by decide +kernel
private theorem rank_w11_stage9 : triRankFastB 74 101 30 30 13 = 478236 := by
  apply triRankFastB_of_chunk
  rw [show 101 + 1 = 70 + 32 by decide, triRankChunk_add, Nat.zero_add, rank_w11_stage9_0]
  exact rank_w11_stage9_1
private def cML_ug_w11_stage9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_ug_w11_stage9 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244]
private theorem cMF_ug_w11_stage9 : cFastB 30 30 13 131 30 30 = 252 := by decide +kernel
private theorem root_ug_w11_stage9 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_ug_w11_stage9 : buildCMid 30 30 13 131 (nmin (101 + 1) 30) 0 = cML_ug_w11_stage9 := by decide +kernel
private theorem rl_ug_w11_stage9 : buildRInf 5 252 200 1 = rIL_ug_w11_stage9 := by decide +kernel
private theorem ug_w11_stage9_0 : pluckerChunk 101 30 30 13 131 5 15 cML_ug_w11_stage9 rIL_ug_w11_stage9 252 26 135 0 0 = (146741, 1151450) := by decide +kernel
private theorem ug_w11_stage9_1 : pluckerChunk 101 30 30 13 131 5 15 cML_ug_w11_stage9 rIL_ug_w11_stage9 252 26 109 146741 1151450 = (597825, 8521830) := by decide +kernel
private theorem ug_w11_stage9_2 : pluckerChunk 101 30 30 13 131 5 15 cML_ug_w11_stage9 rIL_ug_w11_stage9 252 26 83 597825 8521830 = (895707, 20551224) := by decide +kernel
private theorem ug_w11_stage9_3 : pluckerChunk 101 30 30 13 131 5 15 cML_ug_w11_stage9 rIL_ug_w11_stage9 252 26 57 895707 20551224 = (1023492, 28840569) := by decide +kernel
private theorem ug_w11_stage9_4 : pluckerChunk 101 30 30 13 131 5 15 cML_ug_w11_stage9 rIL_ug_w11_stage9 252 26 31 1023492 28840569 = (1032936, 29647381) := by decide +kernel
private theorem ug_w11_stage9_5 : pluckerChunk 101 30 30 13 131 5 15 cML_ug_w11_stage9 rIL_ug_w11_stage9 252 26 5 1032936 29647381 = (1032936, 29647381) := by decide +kernel
private theorem ug_w11_stage9_6 : pluckerChunk 101 30 30 13 131 5 15 cML_ug_w11_stage9 rIL_ug_w11_stage9 252 5 0 1032936 29647381 = (1032936, 29647381) := by decide +kernel
private theorem ug_w11_stage9 : pluckerUGFast 101 30 30 13 131 5 = (1032936, 29647381) := by
  apply pluckerUGFast_of_chunk cMF_ug_w11_stage9 root_ug_w11_stage9 cm_ug_w11_stage9 rl_ug_w11_stage9
  rw [show 30 + 131 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage9_0]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage9_1]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage9_2]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage9_3]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage9_4]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage9_5]
  exact ug_w11_stage9_6
private def cML_other_w11_stage9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_other_w11_stage9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237]
private theorem cMF_other_w11_stage9 : cFastB 30 30 13 131 30 30 = 252 := by decide +kernel
private theorem root_other_w11_stage9 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_other_w11_stage9 : buildCMid 30 30 13 131 (nmin (101 + 1) 30) 0 = cML_other_w11_stage9 := by decide +kernel
private theorem rl_other_w11_stage9 : buildRInf 14 252 200 1 = rIL_other_w11_stage9 := by decide +kernel
private theorem other_w11_stage9_0 : pluckerChunk 101 30 30 13 131 14 15 cML_other_w11_stage9 rIL_other_w11_stage9 252 26 135 0 0 = (131180, 2210480) := by decide +kernel
private theorem other_w11_stage9_1 : pluckerChunk 101 30 30 13 131 14 15 cML_other_w11_stage9 rIL_other_w11_stage9 252 26 109 131180 2210480 = (515256, 12432737) := by decide +kernel
private theorem other_w11_stage9_2 : pluckerChunk 101 30 30 13 131 14 15 cML_other_w11_stage9 rIL_other_w11_stage9 252 26 83 515256 12432737 = (739688, 23979779) := by decide +kernel
private theorem other_w11_stage9_3 : pluckerChunk 101 30 30 13 131 14 15 cML_other_w11_stage9 rIL_other_w11_stage9 252 26 57 739688 23979779 = (798987, 28392507) := by decide +kernel
private theorem other_w11_stage9_4 : pluckerChunk 101 30 30 13 131 14 15 cML_other_w11_stage9 rIL_other_w11_stage9 252 26 31 798987 28392507 = (799002, 28393992) := by decide +kernel
private theorem other_w11_stage9_5 : pluckerChunk 101 30 30 13 131 14 15 cML_other_w11_stage9 rIL_other_w11_stage9 252 26 5 799002 28393992 = (799002, 28393992) := by decide +kernel
private theorem other_w11_stage9_6 : pluckerChunk 101 30 30 13 131 14 15 cML_other_w11_stage9 rIL_other_w11_stage9 252 5 0 799002 28393992 = (799002, 28393992) := by decide +kernel
private theorem other_w11_stage9 : pluckerUGFast 101 30 30 13 131 14 = (799002, 28393992) := by
  apply pluckerUGFast_of_chunk cMF_other_w11_stage9 root_other_w11_stage9 cm_other_w11_stage9 rl_other_w11_stage9
  rw [show 30 + 131 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage9_0]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage9_1]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage9_2]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage9_3]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage9_4]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage9_5]
  exact other_w11_stage9_6
theorem w11_stage9 : skewCheck 2751 2900 25000 14 ⟨74,101,30,30,13,5,113⟩ = true :=
  skewCheck_of_vals stats_w11_stage9 rank_w11_stage9 other_w11_stage9 ug_w11_stage9 (by decide +kernel)

private theorem stats_w11_stage10 : triStatsFast 90 26 26 11 = (14976, 768080, 248380) := by decide +kernel
private theorem rank_w11_stage10_0 : triRankChunk 66 26 26 11 70 21 0 = 212775 := by decide +kernel
private theorem rank_w11_stage10_1 : triRankChunk 66 26 26 11 21 0 212775 = 293531 := by decide +kernel
private theorem rank_w11_stage10 : triRankFastB 66 90 26 26 11 = 293531 := by
  apply triRankFastB_of_chunk
  rw [show 90 + 1 = 70 + 21 by decide, triRankChunk_add, Nat.zero_add, rank_w11_stage10_0]
  exact rank_w11_stage10_1
private def cML_ug_w11_stage10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_ug_w11_stage10 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180]
private theorem cMF_ug_w11_stage10 : cFastB 26 26 11 116 26 26 = 192 := by decide +kernel
private theorem root_ug_w11_stage10 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_ug_w11_stage10 : buildCMid 26 26 11 116 (nmin (90 + 1) 26) 0 = cML_ug_w11_stage10 := by decide +kernel
private theorem rl_ug_w11_stage10 : buildRInf 4 192 200 1 = rIL_ug_w11_stage10 := by decide +kernel
private theorem ug_w11_stage10_0 : pluckerChunk 90 26 26 11 116 4 13 cML_ug_w11_stage10 rIL_ug_w11_stage10 192 26 116 0 0 = (129217, 886673) := by decide +kernel
private theorem ug_w11_stage10_1 : pluckerChunk 90 26 26 11 116 4 13 cML_ug_w11_stage10 rIL_ug_w11_stage10 192 26 90 129217 886673 = (425857, 6172002) := by decide +kernel
private theorem ug_w11_stage10_2 : pluckerChunk 90 26 26 11 116 4 13 cML_ug_w11_stage10 rIL_ug_w11_stage10 192 26 64 425857 6172002 = (594675, 13362224) := by decide +kernel
private theorem ug_w11_stage10_3 : pluckerChunk 90 26 26 11 116 4 13 cML_ug_w11_stage10 rIL_ug_w11_stage10 192 26 38 594675 13362224 = (638897, 16243544) := by decide +kernel
private theorem ug_w11_stage10_4 : pluckerChunk 90 26 26 11 116 4 13 cML_ug_w11_stage10 rIL_ug_w11_stage10 192 26 12 638897 16243544 = (638947, 16247891) := by decide +kernel
private theorem ug_w11_stage10_5 : pluckerChunk 90 26 26 11 116 4 13 cML_ug_w11_stage10 rIL_ug_w11_stage10 192 12 0 638947 16247891 = (638947, 16247891) := by decide +kernel
private theorem ug_w11_stage10 : pluckerUGFast 90 26 26 11 116 4 = (638947, 16247891) := by
  apply pluckerUGFast_of_chunk cMF_ug_w11_stage10 root_ug_w11_stage10 cm_ug_w11_stage10 rl_ug_w11_stage10
  rw [show 26 + 116 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage10_0]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage10_1]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage10_2]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage10_3]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage10_4]
  exact ug_w11_stage10_5
private def cML_other_w11_stage10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_other_w11_stage10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186]
private theorem cMF_other_w11_stage10 : cFastB 26 26 11 116 26 26 = 192 := by decide +kernel
private theorem root_other_w11_stage10 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_other_w11_stage10 : buildCMid 26 26 11 116 (nmin (90 + 1) 26) 0 = cML_other_w11_stage10 := by decide +kernel
private theorem rl_other_w11_stage10 : buildRInf 12 192 200 1 = rIL_other_w11_stage10 := by decide +kernel
private theorem other_w11_stage10_0 : pluckerChunk 90 26 26 11 116 12 13 cML_other_w11_stage10 rIL_other_w11_stage10 192 26 116 0 0 = (115409, 1715713) := by decide +kernel
private theorem other_w11_stage10_1 : pluckerChunk 90 26 26 11 116 12 13 cML_other_w11_stage10 rIL_other_w11_stage10 192 26 90 115409 1715713 = (363515, 8501289) := by decide +kernel
private theorem other_w11_stage10_2 : pluckerChunk 90 26 26 11 116 12 13 cML_other_w11_stage10 rIL_other_w11_stage10 192 26 64 363515 8501289 = (481815, 14689990) := by decide +kernel
private theorem other_w11_stage10_3 : pluckerChunk 90 26 26 11 116 12 13 cML_other_w11_stage10 rIL_other_w11_stage10 192 26 38 481815 14689990 = (494194, 15594302) := by decide +kernel
private theorem other_w11_stage10_4 : pluckerChunk 90 26 26 11 116 12 13 cML_other_w11_stage10 rIL_other_w11_stage10 192 26 12 494194 15594302 = (494194, 15594302) := by decide +kernel
private theorem other_w11_stage10_5 : pluckerChunk 90 26 26 11 116 12 13 cML_other_w11_stage10 rIL_other_w11_stage10 192 12 0 494194 15594302 = (494194, 15594302) := by decide +kernel
private theorem other_w11_stage10 : pluckerUGFast 90 26 26 11 116 12 = (494194, 15594302) := by
  apply pluckerUGFast_of_chunk cMF_other_w11_stage10 root_other_w11_stage10 cm_other_w11_stage10 rl_other_w11_stage10
  rw [show 26 + 116 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage10_0]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage10_1]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage10_2]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage10_3]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage10_4]
  exact other_w11_stage10_5
theorem w11_stage10 : skewCheck 2751 2900 25000 12 ⟨66,90,26,26,11,4,124⟩ = true :=
  skewCheck_of_vals stats_w11_stage10 rank_w11_stage10 other_w11_stage10 ug_w11_stage10 (by decide +kernel)

private theorem stats_w11_stage11 : triStatsFast 89 26 26 11 = (14784, 750800, 245114) := by decide +kernel
private theorem rank_w11_stage11_0 : triRankChunk 65 26 26 11 70 20 0 = 211865 := by decide +kernel
private theorem rank_w11_stage11_1 : triRankChunk 65 26 26 11 20 0 211865 = 283355 := by decide +kernel
private theorem rank_w11_stage11 : triRankFastB 65 89 26 26 11 = 283355 := by
  apply triRankFastB_of_chunk
  rw [show 89 + 1 = 70 + 20 by decide, triRankChunk_add, Nat.zero_add, rank_w11_stage11_0]
  exact rank_w11_stage11_1
private def cML_ug_w11_stage11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_ug_w11_stage11 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178]
private theorem cMF_ug_w11_stage11 : cFastB 26 26 11 115 26 26 = 192 := by decide +kernel
private theorem root_ug_w11_stage11 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_ug_w11_stage11 : buildCMid 26 26 11 115 (nmin (89 + 1) 26) 0 = cML_ug_w11_stage11 := by decide +kernel
private theorem rl_ug_w11_stage11 : buildRInf 3 192 200 1 = rIL_ug_w11_stage11 := by decide +kernel
private theorem ug_w11_stage11_0 : pluckerChunk 89 26 26 11 115 3 13 cML_ug_w11_stage11 rIL_ug_w11_stage11 192 26 115 0 0 = (129218, 757385) := by decide +kernel
private theorem ug_w11_stage11_1 : pluckerChunk 89 26 26 11 115 3 13 cML_ug_w11_stage11 rIL_ug_w11_stage11 192 26 89 129218 757385 = (428704, 5635512) := by decide +kernel
private theorem ug_w11_stage11_2 : pluckerChunk 89 26 26 11 115 3 13 cML_ug_w11_stage11 rIL_ug_w11_stage11 192 26 63 428704 5635512 = (601422, 12681538) := by decide +kernel
private theorem ug_w11_stage11_3 : pluckerChunk 89 26 26 11 115 3 13 cML_ug_w11_stage11 rIL_ug_w11_stage11 192 26 37 601422 12681538 = (649089, 15708847) := by decide +kernel
private theorem ug_w11_stage11_4 : pluckerChunk 89 26 26 11 115 3 13 cML_ug_w11_stage11 rIL_ug_w11_stage11 192 26 11 649089 15708847 = (649228, 15720609) := by decide +kernel
private theorem ug_w11_stage11_5 : pluckerChunk 89 26 26 11 115 3 13 cML_ug_w11_stage11 rIL_ug_w11_stage11 192 11 0 649228 15720609 = (649228, 15720609) := by decide +kernel
private theorem ug_w11_stage11 : pluckerUGFast 89 26 26 11 115 3 = (649228, 15720609) := by
  apply pluckerUGFast_of_chunk cMF_ug_w11_stage11 root_ug_w11_stage11 cm_ug_w11_stage11 rl_ug_w11_stage11
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage11_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage11_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage11_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage11_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage11_4]
  exact ug_w11_stage11_5
private def cML_other_w11_stage11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_other_w11_stage11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189]
private theorem cMF_other_w11_stage11 : cFastB 26 26 11 115 26 26 = 192 := by decide +kernel
private theorem root_other_w11_stage11 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_other_w11_stage11 : buildCMid 26 26 11 115 (nmin (89 + 1) 26) 0 = cML_other_w11_stage11 := by decide +kernel
private theorem rl_other_w11_stage11 : buildRInf 13 192 200 1 = rIL_other_w11_stage11 := by decide +kernel
private theorem other_w11_stage11_0 : pluckerChunk 89 26 26 11 115 13 13 cML_other_w11_stage11 rIL_other_w11_stage11 192 26 115 0 0 = (111957, 1776496) := by decide +kernel
private theorem other_w11_stage11_1 : pluckerChunk 89 26 26 11 115 13 13 cML_other_w11_stage11 rIL_other_w11_stage11 192 26 89 111957 1776496 = (349933, 8520819) := by decide +kernel
private theorem other_w11_stage11_2 : pluckerChunk 89 26 26 11 115 13 13 cML_other_w11_stage11 rIL_other_w11_stage11 192 26 63 349933 8520819 = (458094, 14271260) := by decide +kernel
private theorem other_w11_stage11_3 : pluckerChunk 89 26 26 11 115 13 13 cML_other_w11_stage11 rIL_other_w11_stage11 192 26 37 458094 14271260 = (466668, 14903505) := by decide +kernel
private theorem other_w11_stage11_4 : pluckerChunk 89 26 26 11 115 13 13 cML_other_w11_stage11 rIL_other_w11_stage11 192 26 11 466668 14903505 = (466668, 14903505) := by decide +kernel
private theorem other_w11_stage11_5 : pluckerChunk 89 26 26 11 115 13 13 cML_other_w11_stage11 rIL_other_w11_stage11 192 11 0 466668 14903505 = (466668, 14903505) := by decide +kernel
private theorem other_w11_stage11 : pluckerUGFast 89 26 26 11 115 13 = (466668, 14903505) := by
  apply pluckerUGFast_of_chunk cMF_other_w11_stage11 root_other_w11_stage11 cm_other_w11_stage11 rl_other_w11_stage11
  rw [show 26 + 115 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage11_0]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage11_1]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage11_2]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage11_3]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage11_4]
  exact other_w11_stage11_5
theorem w11_stage11 : skewCheck 2751 2900 25000 13 ⟨65,89,26,26,11,3,115⟩ = true :=
  skewCheck_of_vals stats_w11_stage11 rank_w11_stage11 other_w11_stage11 ug_w11_stage11 (by decide +kernel)

private theorem stats_w11_stage12 : triStatsFast 86 26 26 11 = (14208, 700112, 235316) := by decide +kernel
private theorem rank_w11_stage12_0 : triRankChunk 63 26 26 11 70 17 0 = 215884 := by decide +kernel
private theorem rank_w11_stage12_1 : triRankChunk 63 26 26 11 17 0 215884 = 263576 := by decide +kernel
private theorem rank_w11_stage12 : triRankFastB 63 86 26 26 11 = 263576 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, rank_w11_stage12_0]
  exact rank_w11_stage12_1
private def cML_ug_w11_stage12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_ug_w11_stage12 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178]
private theorem cMF_ug_w11_stage12 : cFastB 26 26 11 112 26 26 = 192 := by decide +kernel
private theorem root_ug_w11_stage12 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_ug_w11_stage12 : buildCMid 26 26 11 112 (nmin (86 + 1) 26) 0 = cML_ug_w11_stage12 := by decide +kernel
private theorem rl_ug_w11_stage12 : buildRInf 3 192 200 1 = rIL_ug_w11_stage12 := by decide +kernel
private theorem ug_w11_stage12_0 : pluckerChunk 86 26 26 11 112 3 13 cML_ug_w11_stage12 rIL_ug_w11_stage12 192 26 112 0 0 = (124040, 727229) := by decide +kernel
private theorem ug_w11_stage12_1 : pluckerChunk 86 26 26 11 112 3 13 cML_ug_w11_stage12 rIL_ug_w11_stage12 192 26 86 124040 727229 = (408550, 5350662) := by decide +kernel
private theorem ug_w11_stage12_2 : pluckerChunk 86 26 26 11 112 3 13 cML_ug_w11_stage12 rIL_ug_w11_stage12 192 26 60 408550 5350662 = (566292, 11761690) := by decide +kernel
private theorem ug_w11_stage12_3 : pluckerChunk 86 26 26 11 112 3 13 cML_ug_w11_stage12 rIL_ug_w11_stage12 192 26 34 566292 11761690 = (602521, 14033322) := by decide +kernel
private theorem ug_w11_stage12_4 : pluckerChunk 86 26 26 11 112 3 13 cML_ug_w11_stage12 rIL_ug_w11_stage12 192 26 8 602521 14033322 = (602521, 14033322) := by decide +kernel
private theorem ug_w11_stage12_5 : pluckerChunk 86 26 26 11 112 3 13 cML_ug_w11_stage12 rIL_ug_w11_stage12 192 8 0 602521 14033322 = (602521, 14033322) := by decide +kernel
private theorem ug_w11_stage12 : pluckerUGFast 86 26 26 11 112 3 = (602521, 14033322) := by
  apply pluckerUGFast_of_chunk cMF_ug_w11_stage12 root_ug_w11_stage12 cm_ug_w11_stage12 rl_ug_w11_stage12
  rw [show 26 + 112 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage12_0]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage12_1]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage12_2]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage12_3]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, ug_w11_stage12_4]
  exact ug_w11_stage12_5
private def cML_other_w11_stage12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_other_w11_stage12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189]
private theorem cMF_other_w11_stage12 : cFastB 26 26 11 112 26 26 = 192 := by decide +kernel
private theorem root_other_w11_stage12 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_other_w11_stage12 : buildCMid 26 26 11 112 (nmin (86 + 1) 26) 0 = cML_other_w11_stage12 := by decide +kernel
private theorem rl_other_w11_stage12 : buildRInf 13 192 200 1 = rIL_other_w11_stage12 := by decide +kernel
private theorem other_w11_stage12_0 : pluckerChunk 86 26 26 11 112 13 13 cML_other_w11_stage12 rIL_other_w11_stage12 192 26 112 0 0 = (106779, 1694557) := by decide +kernel
private theorem other_w11_stage12_1 : pluckerChunk 86 26 26 11 112 13 13 cML_other_w11_stage12 rIL_other_w11_stage12 192 26 86 106779 1694557 = (329779, 7999656) := by decide +kernel
private theorem other_w11_stage12_2 : pluckerChunk 86 26 26 11 112 13 13 cML_other_w11_stage12 rIL_other_w11_stage12 192 26 60 329779 7999656 = (423002, 12923736) := by decide +kernel
private theorem other_w11_stage12_3 : pluckerChunk 86 26 26 11 112 13 13 cML_other_w11_stage12 rIL_other_w11_stage12 192 26 34 423002 12923736 = (427410, 13247094) := by decide +kernel
private theorem other_w11_stage12_4 : pluckerChunk 86 26 26 11 112 13 13 cML_other_w11_stage12 rIL_other_w11_stage12 192 26 8 427410 13247094 = (427410, 13247094) := by decide +kernel
private theorem other_w11_stage12_5 : pluckerChunk 86 26 26 11 112 13 13 cML_other_w11_stage12 rIL_other_w11_stage12 192 8 0 427410 13247094 = (427410, 13247094) := by decide +kernel
private theorem other_w11_stage12 : pluckerUGFast 86 26 26 11 112 13 = (427410, 13247094) := by
  apply pluckerUGFast_of_chunk cMF_other_w11_stage12 root_other_w11_stage12 cm_other_w11_stage12 rl_other_w11_stage12
  rw [show 26 + 112 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage12_0]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage12_1]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage12_2]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage12_3]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, other_w11_stage12_4]
  exact other_w11_stage12_5
theorem w11_stage12 : skewCheck 2751 2900 25000 13 ⟨63,86,26,26,11,3,122⟩ = true :=
  skewCheck_of_vals stats_w11_stage12 rank_w11_stage12 other_w11_stage12 ug_w11_stage12 (by decide +kernel)

theorem w11_window_dimensions : windowCheck win704011 = true :=
  windowCheck_of_rows (W := win704011) (by decide) (by decide) (by decide) r0 r0 r0 r0 r0 r0 r6 r7 r8 r9 r10 r10

#print axioms w11_window_dimensions

end Koala7000.MiddleBanks
