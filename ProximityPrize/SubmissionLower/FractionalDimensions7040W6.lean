import ProximityPrize.SubmissionLower.FractionalDimensions7040W5
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704006 : WindowCert :=
  { lo := 1481, hi := 1760
    ones := ![
    ⟨195,265,86,86,40,4,167468⟩,
    ⟨195,265,86,86,40,4,167468⟩,
    ⟨195,265,86,86,40,4,167468⟩,
    ⟨195,265,86,86,40,4,167468⟩,
    ⟨195,265,86,86,40,4,167468⟩,
    ⟨195,265,86,86,40,4,167468⟩,
    ⟨221,301,97,97,45,6,6878⟩,
    ⟨250,340,112,112,55,10,57482⟩,
    ⟨259,352,115,115,53,11,60441⟩,
    ⟨222,301,99,99,45,1,797⟩]
    h0 := ⟨78,106,34,34,16,2,104⟩
    h1 := ⟨78,106,34,34,16,2,104⟩
    mI := 0
    skI := ⟨78,199,63,62,29,349,2⟩
    mT := 0
    skT := ⟨78,202,69,69,32,300,2⟩
    mU := 0
    skU := ⟨78,202,69,69,32,300,2⟩
  }

private theorem stats_r0 : triStatsFast 265 86 86 40 = (429721, 65864860, 23888035) := by decide +kernel
private theorem rank_r0_0 : triRankChunk 195 86 86 40 70 196 0 = 758718 := by decide +kernel
private theorem rank_r0_1 : triRankChunk 195 86 86 40 70 126 758718 = 6203750 := by decide +kernel
private theorem rank_r0_2 : triRankChunk 195 86 86 40 70 56 6203750 = 19647871 := by decide +kernel
private theorem rank_r0_3 : triRankChunk 195 86 86 40 56 0 19647871 = 24270971 := by decide +kernel
private theorem rank_r0 : triRankFastB 195 265 86 86 40 = 24270971 := by
  apply triRankFastB_of_chunk
  rw [show 265 + 1 = 70 + 196 by decide, triRankChunk_add, Nat.zero_add, rank_r0_0]
  rw [show 196 = 70 + 126 by decide, triRankChunk_add, Nat.zero_add, rank_r0_1]
  rw [show 126 = 70 + 56 by decide, triRankChunk_add, Nat.zero_add, rank_r0_2]
  exact rank_r0_3
private def cML_ug_r0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1066, 1107, 1147, 1186, 1224, 1261, 1297, 1332, 1366, 1399, 1431, 1462, 1492, 1521, 1549, 1576, 1602, 1627, 1651, 1674, 1696, 1717, 1737, 1756, 1774, 1791, 1807, 1822, 1836, 1849, 1861, 1872, 1882, 1891, 1899, 1906, 1912, 1917, 1921, 1924, 1926]
private def rIL_ug_r0 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570, 1610, 1651, 1692, 1734, 1776, 1819, 1862, 1906]
private theorem cMF_ug_r0 : cFastB 86 86 40 351 86 86 = 1927 := by decide +kernel
private theorem root_ug_r0 : Nat.sqrt 1927 = 43 := by decide +kernel
private theorem cm_ug_r0 : buildCMid 86 86 40 351 (nmin (265 + 1) 86) 0 = cML_ug_r0 := by decide +kernel
private theorem rl_ug_r0 : buildRInf 4 1927 200 1 = rIL_ug_r0 := by decide +kernel
private theorem ug_r0_0 : pluckerChunk 265 86 86 40 351 4 43 cML_ug_r0 rIL_ug_r0 1927 26 411 0 0 = (432026, 2948574) := by decide +kernel
private theorem ug_r0_1 : pluckerChunk 265 86 86 40 351 4 43 cML_ug_r0 rIL_ug_r0 1927 26 385 432026 2948574 = (3034782, 27362463) := by decide +kernel
private theorem ug_r0_2 : pluckerChunk 265 86 86 40 351 4 43 cML_ug_r0 rIL_ug_r0 1927 26 359 3034782 27362463 = (9462609, 106377708) := by decide +kernel
private theorem ug_r0_3 : pluckerChunk 265 86 86 40 351 4 43 cML_ug_r0 rIL_ug_r0 1927 26 333 9462609 106377708 = (19501958, 281704725) := by decide +kernel
private theorem ug_r0_4 : pluckerChunk 265 86 86 40 351 4 43 cML_ug_r0 rIL_ug_r0 1927 26 307 19501958 281704725 = (29047511, 591137408) := by decide +kernel
private theorem ug_r0_5 : pluckerChunk 265 86 86 40 351 4 43 cML_ug_r0 rIL_ug_r0 1927 26 281 29047511 591137408 = (37480281, 1048377747) := by decide +kernel
private theorem ug_r0_6 : pluckerChunk 265 86 86 40 351 4 43 cML_ug_r0 rIL_ug_r0 1927 26 255 37480281 1048377747 = (44634419, 1617485422) := by decide +kernel
private theorem ug_r0_7 : pluckerChunk 265 86 86 40 351 4 43 cML_ug_r0 rIL_ug_r0 1927 26 229 44634419 1617485422 = (50485940, 2234245748) := by decide +kernel
private theorem ug_r0_8 : pluckerChunk 265 86 86 40 351 4 43 cML_ug_r0 rIL_ug_r0 1927 26 203 50485940 2234245748 = (55034809, 2830924818) := by decide +kernel
private theorem ug_r0_9 : pluckerChunk 265 86 86 40 351 4 43 cML_ug_r0 rIL_ug_r0 1927 26 177 55034809 2830924818 = (58281026, 3339784728) := by decide +kernel
private theorem ug_r0_10 : pluckerChunk 265 86 86 40 351 4 43 cML_ug_r0 rIL_ug_r0 1927 26 151 58281026 3339784728 = (60241690, 3696440343) := by decide +kernel
private theorem ug_r0_11 : pluckerChunk 265 86 86 40 351 4 43 cML_ug_r0 rIL_ug_r0 1927 26 125 60241690 3696440343 = (61093749, 3872589263) := by decide +kernel
private theorem ug_r0_12 : pluckerChunk 265 86 86 40 351 4 43 cML_ug_r0 rIL_ug_r0 1927 26 99 61093749 3872589263 = (61250204, 3908807029) := by decide +kernel
private theorem ug_r0_13 : pluckerChunk 265 86 86 40 351 4 43 cML_ug_r0 rIL_ug_r0 1927 26 73 61250204 3908807029 = (61250311, 3908834922) := by decide +kernel
private theorem ug_r0_14 : pluckerChunk 265 86 86 40 351 4 43 cML_ug_r0 rIL_ug_r0 1927 26 47 61250311 3908834922 = (61250311, 3908834922) := by decide +kernel
private theorem ug_r0_15 : pluckerChunk 265 86 86 40 351 4 43 cML_ug_r0 rIL_ug_r0 1927 26 21 61250311 3908834922 = (61250311, 3908834922) := by decide +kernel
private theorem ug_r0_16 : pluckerChunk 265 86 86 40 351 4 43 cML_ug_r0 rIL_ug_r0 1927 21 0 61250311 3908834922 = (61250311, 3908834922) := by decide +kernel
private theorem ug_r0 : pluckerUGFast 265 86 86 40 351 4 = (61250311, 3908834922) := by
  apply pluckerUGFast_of_chunk cMF_ug_r0 root_ug_r0 cm_ug_r0 rl_ug_r0
  rw [show 86 + 351 = 26 + 411 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_0]
  rw [show 411 = 26 + 385 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_1]
  rw [show 385 = 26 + 359 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_2]
  rw [show 359 = 26 + 333 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_3]
  rw [show 333 = 26 + 307 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_4]
  rw [show 307 = 26 + 281 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_5]
  rw [show 281 = 26 + 255 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_6]
  rw [show 255 = 26 + 229 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_7]
  rw [show 229 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_8]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_9]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_10]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_11]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_12]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_13]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_14]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_15]
  exact ug_r0_16
private theorem r0 : rowCheck 1481 1760 1 ⟨195,265,86,86,40,4,167468⟩ = true :=
  rowCheck_of_vals stats_r0 rank_r0 ug_r0 (by decide +kernel)

private theorem stats_r6 : triStatsFast 301 97 97 45 = (618033, 107501172, 38769651) := by decide +kernel
private theorem rank_r6_0 : triRankChunk 221 97 97 45 70 232 0 = 813554 := by decide +kernel
private theorem rank_r6_1 : triRankChunk 221 97 97 45 70 162 813554 = 6766823 := by decide +kernel
private theorem rank_r6_2 : triRankChunk 221 97 97 45 70 92 6766823 = 22923383 := by decide +kernel
private theorem rank_r6_3 : triRankChunk 221 97 97 45 70 22 22923383 = 39053048 := by decide +kernel
private theorem rank_r6_4 : triRankChunk 221 97 97 45 22 0 39053048 = 39468474 := by decide +kernel
private theorem rank_r6 : triRankFastB 221 301 97 97 45 = 39468474 := by
  apply triRankFastB_of_chunk
  rw [show 301 + 1 = 70 + 232 by decide, triRankChunk_add, Nat.zero_add, rank_r6_0]
  rw [show 232 = 70 + 162 by decide, triRankChunk_add, Nat.zero_add, rank_r6_1]
  rw [show 162 = 70 + 92 by decide, triRankChunk_add, Nat.zero_add, rank_r6_2]
  rw [show 92 = 70 + 22 by decide, triRankChunk_add, Nat.zero_add, rank_r6_3]
  exact rank_r6_4
private def cML_ug_r6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1127, 1173, 1219, 1265, 1311, 1357, 1403, 1448, 1492, 1535, 1577, 1618, 1658, 1697, 1735, 1772, 1808, 1843, 1877, 1910, 1942, 1973, 2003, 2032, 2060, 2087, 2113, 2138, 2162, 2185, 2207, 2228, 2248, 2267, 2285, 2302, 2318, 2333, 2347, 2360, 2372, 2383, 2393, 2402, 2410, 2417, 2423, 2428, 2432, 2435, 2437]
private def rIL_ug_r6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007, 2053, 2099, 2146, 2193, 2241, 2289, 2338, 2387, 2437]
private theorem cMF_ug_r6 : cFastB 97 97 45 398 97 97 = 2438 := by decide +kernel
private theorem root_ug_r6 : Nat.sqrt 2438 = 49 := by decide +kernel
private theorem cm_ug_r6 : buildCMid 97 97 45 398 (nmin (301 + 1) 97) 0 = cML_ug_r6 := by decide +kernel
private theorem rl_ug_r6 : buildRInf 6 2438 200 1 = rIL_ug_r6 := by decide +kernel
private theorem ug_r6_0 : pluckerChunk 301 97 97 45 398 6 49 cML_ug_r6 rIL_ug_r6 2438 26 469 0 0 = (490812, 4330752) := by decide +kernel
private theorem ug_r6_1 : pluckerChunk 301 97 97 45 398 6 49 cML_ug_r6 rIL_ug_r6 2438 26 443 490812 4330752 = (3468384, 38188491) := by decide +kernel
private theorem ug_r6_2 : pluckerChunk 301 97 97 45 398 6 49 cML_ug_r6 rIL_ug_r6 2438 26 417 3468384 38188491 = (10885849, 143993780) := by decide +kernel
private theorem ug_r6_3 : pluckerChunk 301 97 97 45 398 6 49 cML_ug_r6 rIL_ug_r6 2438 26 391 10885849 143993780 = (24009114, 375444803) := by decide +kernel
private theorem ug_r6_4 : pluckerChunk 301 97 97 45 398 6 49 cML_ug_r6 rIL_ug_r6 2438 26 365 24009114 375444803 = (38266004, 785556348) := by decide +kernel
private theorem ug_r6_5 : pluckerChunk 301 97 97 45 398 6 49 cML_ug_r6 rIL_ug_r6 2438 26 339 38266004 785556348 = (51276649, 1410419742) := by decide +kernel
private theorem ug_r6_6 : pluckerChunk 301 97 97 45 398 6 49 cML_ug_r6 rIL_ug_r6 2438 26 313 51276649 1410419742 = (62750901, 2236423043) := by decide +kernel
private theorem ug_r6_7 : pluckerChunk 301 97 97 45 398 6 49 cML_ug_r6 rIL_ug_r6 2438 26 287 62750901 2236423043 = (72584075, 3197747628) := by decide +kernel
private theorem ug_r6_8 : pluckerChunk 301 97 97 45 398 6 49 cML_ug_r6 rIL_ug_r6 2438 26 261 72584075 3197747628 = (80769161, 4209756665) := by decide +kernel
private theorem ug_r6_9 : pluckerChunk 301 97 97 45 398 6 49 cML_ug_r6 rIL_ug_r6 2438 26 235 80769161 4209756665 = (87306159, 5186749578) := by decide +kernel
private theorem ug_r6_10 : pluckerChunk 301 97 97 45 398 6 49 cML_ug_r6 rIL_ug_r6 2438 26 209 87306159 5186749578 = (92195069, 6043025791) := by decide +kernel
private theorem ug_r6_11 : pluckerChunk 301 97 97 45 398 6 49 cML_ug_r6 rIL_ug_r6 2438 26 183 92195069 6043025791 = (95440616, 6693899316) := by decide +kernel
private theorem ug_r6_12 : pluckerChunk 301 97 97 45 398 6 49 cML_ug_r6 rIL_ug_r6 2438 26 157 95440616 6693899316 = (97168485, 7083742912) := by decide +kernel
private theorem ug_r6_13 : pluckerChunk 301 97 97 45 398 6 49 cML_ug_r6 rIL_ug_r6 2438 26 131 97168485 7083742912 = (97754590, 7230869376) := by decide +kernel
private theorem ug_r6_14 : pluckerChunk 301 97 97 45 398 6 49 cML_ug_r6 rIL_ug_r6 2438 26 105 97754590 7230869376 = (97801051, 7243712850) := by decide +kernel
private theorem ug_r6_15 : pluckerChunk 301 97 97 45 398 6 49 cML_ug_r6 rIL_ug_r6 2438 26 79 97801051 7243712850 = (97801051, 7243712850) := by decide +kernel
private theorem ug_r6_16 : pluckerChunk 301 97 97 45 398 6 49 cML_ug_r6 rIL_ug_r6 2438 26 53 97801051 7243712850 = (97801051, 7243712850) := by decide +kernel
private theorem ug_r6_17 : pluckerChunk 301 97 97 45 398 6 49 cML_ug_r6 rIL_ug_r6 2438 26 27 97801051 7243712850 = (97801051, 7243712850) := by decide +kernel
private theorem ug_r6_18 : pluckerChunk 301 97 97 45 398 6 49 cML_ug_r6 rIL_ug_r6 2438 26 1 97801051 7243712850 = (97801051, 7243712850) := by decide +kernel
private theorem ug_r6_19 : pluckerChunk 301 97 97 45 398 6 49 cML_ug_r6 rIL_ug_r6 2438 1 0 97801051 7243712850 = (97801051, 7243712850) := by decide +kernel
private theorem ug_r6 : pluckerUGFast 301 97 97 45 398 6 = (97801051, 7243712850) := by
  apply pluckerUGFast_of_chunk cMF_ug_r6 root_ug_r6 cm_ug_r6 rl_ug_r6
  rw [show 97 + 398 = 26 + 469 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_0]
  rw [show 469 = 26 + 443 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_1]
  rw [show 443 = 26 + 417 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_2]
  rw [show 417 = 26 + 391 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_3]
  rw [show 391 = 26 + 365 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_4]
  rw [show 365 = 26 + 339 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_5]
  rw [show 339 = 26 + 313 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_6]
  rw [show 313 = 26 + 287 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_7]
  rw [show 287 = 26 + 261 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_8]
  rw [show 261 = 26 + 235 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_9]
  rw [show 235 = 26 + 209 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_10]
  rw [show 209 = 26 + 183 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_11]
  rw [show 183 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_12]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_13]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_14]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_15]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_16]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_17]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_18]
  exact ug_r6_19
private theorem r6 : rowCheck 1481 1760 1 ⟨221,301,97,97,45,6,6878⟩ = true :=
  rowCheck_of_vals stats_r6 rank_r6 ug_r6 (by decide +kernel)

private theorem stats_r7 : triStatsFast 340 112 112 55 = (925680, 182405244, 67196388) := by decide +kernel
private theorem rank_r7_0 : triRankChunk 250 112 112 55 70 271 0 = 1031655 := by decide +kernel
private theorem rank_r7_1 : triRankChunk 250 112 112 55 70 201 1031655 = 8130040 := by decide +kernel
private theorem rank_r7_2 : triRankChunk 250 112 112 55 70 131 8130040 = 27581918 := by decide +kernel
private theorem rank_r7_3 : triRankChunk 250 112 112 55 70 61 27581918 = 58574349 := by decide +kernel
private theorem rank_r7_4 : triRankChunk 250 112 112 55 61 0 58574349 = 66706514 := by decide +kernel
private theorem rank_r7 : triRankFastB 250 340 112 112 55 = 66706514 := by
  apply triRankFastB_of_chunk
  rw [show 340 + 1 = 70 + 271 by decide, triRankChunk_add, Nat.zero_add, rank_r7_0]
  rw [show 271 = 70 + 201 by decide, triRankChunk_add, Nat.zero_add, rank_r7_1]
  rw [show 201 = 70 + 131 by decide, triRankChunk_add, Nat.zero_add, rank_r7_2]
  rw [show 131 = 70 + 61 by decide, triRankChunk_add, Nat.zero_add, rank_r7_3]
  exact rank_r7_4
private def cML_ug_r7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1652, 1708, 1763, 1817, 1870, 1922, 1973, 2023, 2072, 2120, 2167, 2213, 2258, 2302, 2345, 2387, 2428, 2468, 2507, 2545, 2582, 2618, 2653, 2687, 2720, 2752, 2783, 2813, 2842, 2870, 2897, 2923, 2948, 2972, 2995, 3017, 3038, 3058, 3077, 3095, 3112, 3128, 3143, 3157, 3170, 3182, 3193, 3203, 3212, 3220, 3227, 3233, 3238, 3242, 3245, 3247]
private def rIL_ug_r7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060, 1095, 1131, 1167, 1204, 1241, 1279, 1317, 1356, 1395, 1435, 1475, 1516, 1557, 1599, 1641, 1684, 1727, 1771, 1815, 1860, 1905, 1951, 1997, 2044, 2091, 2139, 2187, 2236, 2285, 2335, 2385, 2436, 2487, 2539, 2591, 2644, 2697, 2751, 2805, 2860, 2915, 2971, 3027, 3084, 3141, 3199]
private theorem cMF_ug_r7 : cFastB 112 112 55 452 112 112 = 3248 := by decide +kernel
private theorem root_ug_r7 : Nat.sqrt 3248 = 56 := by decide +kernel
private theorem cm_ug_r7 : buildCMid 112 112 55 452 (nmin (340 + 1) 112) 0 = cML_ug_r7 := by decide +kernel
private theorem rl_ug_r7 : buildRInf 10 3248 200 1 = rIL_ug_r7 := by decide +kernel
private theorem ug_r7_0 : pluckerChunk 340 112 112 55 452 10 56 cML_ug_r7 rIL_ug_r7 3248 26 538 0 0 = (551327, 7069425) := by decide +kernel
private theorem ug_r7_1 : pluckerChunk 340 112 112 55 452 10 56 cML_ug_r7 rIL_ug_r7 3248 26 512 551327 7069425 = (3914739, 58743807) := by decide +kernel
private theorem ug_r7_2 : pluckerChunk 340 112 112 55 452 10 56 cML_ug_r7 rIL_ug_r7 3248 26 486 3914739 58743807 = (12350949, 212638161) := by decide +kernel
private theorem ug_r7_3 : pluckerChunk 340 112 112 55 452 10 56 cML_ug_r7 rIL_ug_r7 3248 26 460 12350949 212638161 = (27701775, 538841301) := by decide +kernel
private theorem ug_r7_4 : pluckerChunk 340 112 112 55 452 10 56 cML_ug_r7 rIL_ug_r7 3248 26 434 27701775 538841301 = (49075323, 1112486962) := by decide +kernel
private theorem ug_r7_5 : pluckerChunk 340 112 112 55 452 10 56 cML_ug_r7 rIL_ug_r7 3248 26 408 49075323 1112486962 = (69520153, 1991531076) := by decide +kernel
private theorem ug_r7_6 : pluckerChunk 340 112 112 55 452 10 56 cML_ug_r7 rIL_ug_r7 3248 26 382 69520153 1991531076 = (88100017, 3194446713) := by decide +kernel
private theorem ug_r7_7 : pluckerChunk 340 112 112 55 452 10 56 cML_ug_r7 rIL_ug_r7 3248 26 356 88100017 3194446713 = (104562367, 4669919974) := by decide +kernel
private theorem ug_r7_8 : pluckerChunk 340 112 112 55 452 10 56 cML_ug_r7 rIL_ug_r7 3248 26 330 104562367 4669919974 = (118831271, 6318358220) := by decide +kernel
private theorem ug_r7_9 : pluckerChunk 340 112 112 55 452 10 56 cML_ug_r7 rIL_ug_r7 3248 26 304 118831271 6318358220 = (130904527, 8025932946) := by decide +kernel
private theorem ug_r7_10 : pluckerChunk 340 112 112 55 452 10 56 cML_ug_r7 rIL_ug_r7 3248 26 278 130904527 8025932946 = (140782135, 9678470456) := by decide +kernel
private theorem ug_r7_11 : pluckerChunk 340 112 112 55 452 10 56 cML_ug_r7 rIL_ug_r7 3248 26 252 140782135 9678470456 = (148464095, 11161797054) := by decide +kernel
private theorem ug_r7_12 : pluckerChunk 340 112 112 55 452 10 56 cML_ug_r7 rIL_ug_r7 3248 26 226 148464095 11161797054 = (153950663, 12361798671) := by decide +kernel
private theorem ug_r7_13 : pluckerChunk 340 112 112 55 452 10 56 cML_ug_r7 rIL_ug_r7 3248 26 200 153950663 12361798671 = (157311942, 13182235399) := by decide +kernel
private theorem ug_r7_14 : pluckerChunk 340 112 112 55 452 10 56 cML_ug_r7 rIL_ug_r7 3248 26 174 157311942 13182235399 = (158896187, 13609330075) := by decide +kernel
private theorem ug_r7_15 : pluckerChunk 340 112 112 55 452 10 56 cML_ug_r7 rIL_ug_r7 3248 26 148 158896187 13609330075 = (159300981, 13729193971) := by decide +kernel
private theorem ug_r7_16 : pluckerChunk 340 112 112 55 452 10 56 cML_ug_r7 rIL_ug_r7 3248 26 122 159300981 13729193971 = (159310016, 13732120218) := by decide +kernel
private theorem ug_r7_17 : pluckerChunk 340 112 112 55 452 10 56 cML_ug_r7 rIL_ug_r7 3248 26 96 159310016 13732120218 = (159310016, 13732120218) := by decide +kernel
private theorem ug_r7_18 : pluckerChunk 340 112 112 55 452 10 56 cML_ug_r7 rIL_ug_r7 3248 26 70 159310016 13732120218 = (159310016, 13732120218) := by decide +kernel
private theorem ug_r7_19 : pluckerChunk 340 112 112 55 452 10 56 cML_ug_r7 rIL_ug_r7 3248 26 44 159310016 13732120218 = (159310016, 13732120218) := by decide +kernel
private theorem ug_r7_20 : pluckerChunk 340 112 112 55 452 10 56 cML_ug_r7 rIL_ug_r7 3248 26 18 159310016 13732120218 = (159310016, 13732120218) := by decide +kernel
private theorem ug_r7_21 : pluckerChunk 340 112 112 55 452 10 56 cML_ug_r7 rIL_ug_r7 3248 18 0 159310016 13732120218 = (159310016, 13732120218) := by decide +kernel
private theorem ug_r7 : pluckerUGFast 340 112 112 55 452 10 = (159310016, 13732120218) := by
  apply pluckerUGFast_of_chunk cMF_ug_r7 root_ug_r7 cm_ug_r7 rl_ug_r7
  rw [show 112 + 452 = 26 + 538 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_0]
  rw [show 538 = 26 + 512 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_1]
  rw [show 512 = 26 + 486 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_2]
  rw [show 486 = 26 + 460 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_3]
  rw [show 460 = 26 + 434 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_4]
  rw [show 434 = 26 + 408 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_5]
  rw [show 408 = 26 + 382 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_6]
  rw [show 382 = 26 + 356 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_7]
  rw [show 356 = 26 + 330 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_8]
  rw [show 330 = 26 + 304 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_9]
  rw [show 304 = 26 + 278 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_10]
  rw [show 278 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_11]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_12]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_13]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_14]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_15]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_16]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_17]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_18]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_19]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_20]
  exact ug_r7_21
private theorem r7 : rowCheck 1481 1760 1 ⟨250,340,112,112,55,10,57482⟩ = true :=
  rowCheck_of_vals stats_r7 rank_r7 ug_r7 (by decide +kernel)

private theorem stats_r8 : triStatsFast 352 115 115 53 = (1005291, 204857667, 74740671) := by decide +kernel
private theorem rank_r8_0 : triRankChunk 259 115 115 53 70 283 0 = 1030514 := by decide +kernel
private theorem rank_r8_1 : triRankChunk 259 115 115 53 70 213 1030514 = 8178599 := by decide +kernel
private theorem rank_r8_2 : triRankChunk 259 115 115 53 70 143 8178599 = 27928907 := by decide +kernel
private theorem rank_r8_3 : triRankChunk 259 115 115 53 70 73 27928907 = 61679484 := by decide +kernel
private theorem rank_r8_4 : triRankChunk 259 115 115 53 70 3 61679484 = 75223204 := by decide +kernel
private theorem rank_r8_5 : triRankChunk 259 115 115 53 3 0 75223204 = 75225779 := by decide +kernel
private theorem rank_r8 : triRankFastB 259 352 115 115 53 = 75225779 := by
  apply triRankFastB_of_chunk
  rw [show 352 + 1 = 70 + 283 by decide, triRankChunk_add, Nat.zero_add, rank_r8_0]
  rw [show 283 = 70 + 213 by decide, triRankChunk_add, Nat.zero_add, rank_r8_1]
  rw [show 213 = 70 + 143 by decide, triRankChunk_add, Nat.zero_add, rank_r8_2]
  rw [show 143 = 70 + 73 by decide, triRankChunk_add, Nat.zero_add, rank_r8_3]
  rw [show 73 = 70 + 3 by decide, triRankChunk_add, Nat.zero_add, rank_r8_4]
  exact rank_r8_5
private def cML_ug_r8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1539, 1593, 1647, 1701, 1755, 1809, 1863, 1917, 1971, 2024, 2076, 2127, 2177, 2226, 2274, 2321, 2367, 2412, 2456, 2499, 2541, 2582, 2622, 2661, 2699, 2736, 2772, 2807, 2841, 2874, 2906, 2937, 2967, 2996, 3024, 3051, 3077, 3102, 3126, 3149, 3171, 3192, 3212, 3231, 3249, 3266, 3282, 3297, 3311, 3324, 3336, 3347, 3357, 3366, 3374, 3381, 3387, 3392, 3396, 3399, 3401]
private def rIL_ug_r8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763, 794, 826, 858, 891, 924, 958, 992, 1027, 1062, 1098, 1134, 1171, 1208, 1246, 1284, 1323, 1362, 1402, 1442, 1483, 1524, 1566, 1608, 1651, 1694, 1738, 1782, 1827, 1872, 1918, 1964, 2011, 2058, 2106, 2154, 2203, 2252, 2302, 2352, 2403, 2454, 2506, 2558, 2611, 2664, 2718, 2772, 2827, 2882, 2938, 2994, 3051, 3108, 3166, 3224, 3283, 3342]
private theorem cMF_ug_r8 : cFastB 115 115 53 467 115 115 = 3402 := by decide +kernel
private theorem root_ug_r8 : Nat.sqrt 3402 = 58 := by decide +kernel
private theorem cm_ug_r8 : buildCMid 115 115 53 467 (nmin (352 + 1) 115) 0 = cML_ug_r8 := by decide +kernel
private theorem rl_ug_r8 : buildRInf 11 3402 200 1 = rIL_ug_r8 := by decide +kernel
private theorem ug_r8_0 : pluckerChunk 352 115 115 53 467 11 58 cML_ug_r8 rIL_ug_r8 3402 26 556 0 0 = (570346, 7883476) := by decide +kernel
private theorem ug_r8_1 : pluckerChunk 352 115 115 53 467 11 58 cML_ug_r8 rIL_ug_r8 3402 26 530 570346 7883476 = (4055022, 64898817) := by decide +kernel
private theorem ug_r8_2 : pluckerChunk 352 115 115 53 467 11 58 cML_ug_r8 rIL_ug_r8 3402 26 504 4055022 64898817 = (12811409, 233338451) := by decide +kernel
private theorem ug_r8_3 : pluckerChunk 352 115 115 53 467 11 58 cML_ug_r8 rIL_ug_r8 3402 26 478 12811409 233338451 = (28777993, 588387503) := by decide +kernel
private theorem ug_r8_4 : pluckerChunk 352 115 115 53 467 11 58 cML_ug_r8 rIL_ug_r8 3402 26 452 28777993 588387503 = (51690996, 1211453121) := by decide +kernel
private theorem ug_r8_5 : pluckerChunk 352 115 115 53 467 11 58 cML_ug_r8 rIL_ug_r8 3402 26 426 51690996 1211453121 = (74071953, 2165822782) := by decide +kernel
private theorem ug_r8_6 : pluckerChunk 352 115 115 53 467 11 58 cML_ug_r8 rIL_ug_r8 3402 26 400 74071953 2165822782 = (94534465, 3475379800) := by decide +kernel
private theorem ug_r8_7 : pluckerChunk 352 115 115 53 467 11 58 cML_ug_r8 rIL_ug_r8 3402 26 374 94534465 3475379800 = (112799232, 5094446896) := by decide +kernel
private theorem ug_r8_8 : pluckerChunk 352 115 115 53 467 11 58 cML_ug_r8 rIL_ug_r8 3402 26 348 112799232 5094446896 = (128768666, 6923399827) := by decide +kernel
private theorem ug_r8_9 : pluckerChunk 352 115 115 53 467 11 58 cML_ug_r8 rIL_ug_r8 3402 26 322 128768666 6923399827 = (142438348, 8843393058) := by decide +kernel
private theorem ug_r8_10 : pluckerChunk 352 115 115 53 467 11 58 cML_ug_r8 rIL_ug_r8 3402 26 296 142438348 8843393058 = (153808278, 10734839485) := by decide +kernel
private theorem ug_r8_11 : pluckerChunk 352 115 115 53 467 11 58 cML_ug_r8 rIL_ug_r8 3402 26 270 153808278 10734839485 = (162878456, 12478152004) := by decide +kernel
private theorem ug_r8_12 : pluckerChunk 352 115 115 53 467 11 58 cML_ug_r8 rIL_ug_r8 3402 26 244 162878456 12478152004 = (169648882, 13953743511) := by decide +kernel
private theorem ug_r8_13 : pluckerChunk 352 115 115 53 467 11 58 cML_ug_r8 rIL_ug_r8 3402 26 218 169648882 13953743511 = (174136331, 15046321203) := by decide +kernel
private theorem ug_r8_14 : pluckerChunk 352 115 115 53 467 11 58 cML_ug_r8 rIL_ug_r8 3402 26 192 174136331 15046321203 = (176568527, 15700440331) := by decide +kernel
private theorem ug_r8_15 : pluckerChunk 352 115 115 53 467 11 58 cML_ug_r8 rIL_ug_r8 3402 26 166 176568527 15700440331 = (177462147, 15964168558) := by decide +kernel
private theorem ug_r8_16 : pluckerChunk 352 115 115 53 467 11 58 cML_ug_r8 rIL_ug_r8 3402 26 140 177462147 15964168558 = (177563567, 15996799160) := by decide +kernel
private theorem ug_r8_17 : pluckerChunk 352 115 115 53 467 11 58 cML_ug_r8 rIL_ug_r8 3402 26 114 177563567 15996799160 = (177563567, 15996799160) := by decide +kernel
private theorem ug_r8_18 : pluckerChunk 352 115 115 53 467 11 58 cML_ug_r8 rIL_ug_r8 3402 26 88 177563567 15996799160 = (177563567, 15996799160) := by decide +kernel
private theorem ug_r8_19 : pluckerChunk 352 115 115 53 467 11 58 cML_ug_r8 rIL_ug_r8 3402 26 62 177563567 15996799160 = (177563567, 15996799160) := by decide +kernel
private theorem ug_r8_20 : pluckerChunk 352 115 115 53 467 11 58 cML_ug_r8 rIL_ug_r8 3402 26 36 177563567 15996799160 = (177563567, 15996799160) := by decide +kernel
private theorem ug_r8_21 : pluckerChunk 352 115 115 53 467 11 58 cML_ug_r8 rIL_ug_r8 3402 26 10 177563567 15996799160 = (177563567, 15996799160) := by decide +kernel
private theorem ug_r8_22 : pluckerChunk 352 115 115 53 467 11 58 cML_ug_r8 rIL_ug_r8 3402 10 0 177563567 15996799160 = (177563567, 15996799160) := by decide +kernel
private theorem ug_r8 : pluckerUGFast 352 115 115 53 467 11 = (177563567, 15996799160) := by
  apply pluckerUGFast_of_chunk cMF_ug_r8 root_ug_r8 cm_ug_r8 rl_ug_r8
  rw [show 115 + 467 = 26 + 556 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_0]
  rw [show 556 = 26 + 530 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_1]
  rw [show 530 = 26 + 504 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_2]
  rw [show 504 = 26 + 478 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_3]
  rw [show 478 = 26 + 452 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_4]
  rw [show 452 = 26 + 426 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_5]
  rw [show 426 = 26 + 400 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_6]
  rw [show 400 = 26 + 374 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_7]
  rw [show 374 = 26 + 348 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_8]
  rw [show 348 = 26 + 322 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_9]
  rw [show 322 = 26 + 296 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_10]
  rw [show 296 = 26 + 270 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_11]
  rw [show 270 = 26 + 244 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_12]
  rw [show 244 = 26 + 218 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_13]
  rw [show 218 = 26 + 192 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_14]
  rw [show 192 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_15]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_16]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_17]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_18]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_19]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_20]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_21]
  exact ug_r8_22
private theorem r8 : rowCheck 1481 1760 1 ⟨259,352,115,115,53,11,60441⟩ = true :=
  rowCheck_of_vals stats_r8 rank_r8 ug_r8 (by decide +kernel)

private theorem stats_r9 : triStatsFast 301 99 99 45 = (638825, 111412345, 40817640) := by decide +kernel
private theorem rank_r9_0 : triRankChunk 222 99 99 45 70 232 0 = 923366 := by decide +kernel
private theorem rank_r9_1 : triRankChunk 222 99 99 45 70 162 923366 = 7275580 := by decide +kernel
private theorem rank_r9_2 : triRankChunk 222 99 99 45 70 92 7275580 = 24215055 := by decide +kernel
private theorem rank_r9_3 : triRankChunk 222 99 99 45 70 22 24215055 = 40667054 := by decide +kernel
private theorem rank_r9_4 : triRankChunk 222 99 99 45 22 0 40667054 = 41084504 := by decide +kernel
private theorem rank_r9 : triRankFastB 222 301 99 99 45 = 41084504 := by
  apply triRankFastB_of_chunk
  rw [show 301 + 1 = 70 + 232 by decide, triRankChunk_add, Nat.zero_add, rank_r9_0]
  rw [show 232 = 70 + 162 by decide, triRankChunk_add, Nat.zero_add, rank_r9_1]
  rw [show 162 = 70 + 92 by decide, triRankChunk_add, Nat.zero_add, rank_r9_2]
  rw [show 92 = 70 + 22 by decide, triRankChunk_add, Nat.zero_add, rank_r9_3]
  exact rank_r9_4
private def cML_ug_r9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1127, 1173, 1219, 1265, 1311, 1357, 1403, 1449, 1495, 1540, 1584, 1627, 1669, 1710, 1750, 1789, 1827, 1864, 1900, 1935, 1969, 2002, 2034, 2065, 2095, 2124, 2152, 2179, 2205, 2230, 2254, 2277, 2299, 2320, 2340, 2359, 2377, 2394, 2410, 2425, 2439, 2452, 2464, 2475, 2485, 2494, 2502, 2509, 2515, 2520, 2524, 2527, 2529]
private def rIL_ug_r9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479, 1518, 1557, 1597, 1637, 1678, 1719, 1761, 1803, 1846, 1889, 1933, 1977, 2022, 2067, 2113, 2159, 2206, 2253, 2301, 2349, 2398, 2447, 2497]
private theorem cMF_ug_r9 : cFastB 99 99 45 400 99 99 = 2530 := by decide +kernel
private theorem root_ug_r9 : Nat.sqrt 2530 = 50 := by decide +kernel
private theorem cm_ug_r9 : buildCMid 99 99 45 400 (nmin (301 + 1) 99) 0 = cML_ug_r9 := by decide +kernel
private theorem rl_ug_r9 : buildRInf 1 2530 200 1 = rIL_ug_r9 := by decide +kernel
private theorem ug_r9_0 : pluckerChunk 301 99 99 45 400 1 50 cML_ug_r9 rIL_ug_r9 2530 26 473 0 0 = (499457, 1909662) := by decide +kernel
private theorem ug_r9_1 : pluckerChunk 301 99 99 45 400 1 50 cML_ug_r9 rIL_ug_r9 2530 26 447 499457 1909662 = (3532149, 21227226) := by decide +kernel
private theorem ug_r9_2 : pluckerChunk 301 99 99 45 400 1 50 cML_ug_r9 rIL_ug_r9 2530 26 421 3532149 21227226 = (11095149, 91266690) := by decide +kernel
private theorem ug_r9_3 : pluckerChunk 301 99 99 45 400 1 50 cML_ug_r9 rIL_ug_r9 2530 26 395 11095149 91266690 = (24612683, 259241287) := by decide +kernel
private theorem ug_r9_4 : pluckerChunk 301 99 99 45 400 1 50 cML_ug_r9 rIL_ug_r9 2530 26 369 24612683 259241287 = (39868196, 578071649) := by decide +kernel
private theorem ug_r9_5 : pluckerChunk 301 99 99 45 400 1 50 cML_ug_r9 rIL_ug_r9 2530 26 343 39868196 578071649 = (54078446, 1095418009) := by decide +kernel
private theorem ug_r9_6 : pluckerChunk 301 99 99 45 400 1 50 cML_ug_r9 rIL_ug_r9 2530 26 317 54078446 1095418009 = (66864554, 1832328642) := by decide +kernel
private theorem ug_r9_7 : pluckerChunk 301 99 99 45 400 1 50 cML_ug_r9 rIL_ug_r9 2530 26 291 66864554 1832328642 = (77992823, 2751655512) := by decide +kernel
private theorem ug_r9_8 : pluckerChunk 301 99 99 45 400 1 50 cML_ug_r9 rIL_ug_r9 2530 26 265 77992823 2751655512 = (87411687, 3773265699) := by decide +kernel
private theorem ug_r9_9 : pluckerChunk 301 99 99 45 400 1 50 cML_ug_r9 rIL_ug_r9 2530 26 239 87411687 3773265699 = (95120271, 4808343834) := by decide +kernel
private theorem ug_r9_10 : pluckerChunk 301 99 99 45 400 1 50 cML_ug_r9 rIL_ug_r9 2530 26 213 95120271 4808343834 = (101118575, 5767955357) := by decide +kernel
private theorem ug_r9_11 : pluckerChunk 301 99 99 45 400 1 50 cML_ug_r9 rIL_ug_r9 2530 26 187 101118575 5767955357 = (105407400, 6563325908) := by decide +kernel
private theorem ug_r9_12 : pluckerChunk 301 99 99 45 400 1 50 cML_ug_r9 rIL_ug_r9 2530 26 161 105407400 6563325908 = (108040849, 7117738183) := by decide +kernel
private theorem ug_r9_13 : pluckerChunk 301 99 99 45 400 1 50 cML_ug_r9 rIL_ug_r9 2530 26 135 108040849 7117738183 = (109265007, 7406079306) := by decide +kernel
private theorem ug_r9_14 : pluckerChunk 301 99 99 45 400 1 50 cML_ug_r9 rIL_ug_r9 2530 26 109 109265007 7406079306 = (109554426, 7481668640) := by decide +kernel
private theorem ug_r9_15 : pluckerChunk 301 99 99 45 400 1 50 cML_ug_r9 rIL_ug_r9 2530 26 83 109554426 7481668640 = (109558104, 7482729570) := by decide +kernel
private theorem ug_r9_16 : pluckerChunk 301 99 99 45 400 1 50 cML_ug_r9 rIL_ug_r9 2530 26 57 109558104 7482729570 = (109558104, 7482729570) := by decide +kernel
private theorem ug_r9_17 : pluckerChunk 301 99 99 45 400 1 50 cML_ug_r9 rIL_ug_r9 2530 26 31 109558104 7482729570 = (109558104, 7482729570) := by decide +kernel
private theorem ug_r9_18 : pluckerChunk 301 99 99 45 400 1 50 cML_ug_r9 rIL_ug_r9 2530 26 5 109558104 7482729570 = (109558104, 7482729570) := by decide +kernel
private theorem ug_r9_19 : pluckerChunk 301 99 99 45 400 1 50 cML_ug_r9 rIL_ug_r9 2530 5 0 109558104 7482729570 = (109558104, 7482729570) := by decide +kernel
private theorem ug_r9 : pluckerUGFast 301 99 99 45 400 1 = (109558104, 7482729570) := by
  apply pluckerUGFast_of_chunk cMF_ug_r9 root_ug_r9 cm_ug_r9 rl_ug_r9
  rw [show 99 + 400 = 26 + 473 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_0]
  rw [show 473 = 26 + 447 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_1]
  rw [show 447 = 26 + 421 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_2]
  rw [show 421 = 26 + 395 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_3]
  rw [show 395 = 26 + 369 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_4]
  rw [show 369 = 26 + 343 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_5]
  rw [show 343 = 26 + 317 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_6]
  rw [show 317 = 26 + 291 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_7]
  rw [show 291 = 26 + 265 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_8]
  rw [show 265 = 26 + 239 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_9]
  rw [show 239 = 26 + 213 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_10]
  rw [show 213 = 26 + 187 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_11]
  rw [show 187 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_12]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_13]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_14]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_15]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_16]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_17]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_18]
  exact ug_r9_19
private theorem r9 : rowCheck 1481 1760 1 ⟨222,301,99,99,45,1,797⟩ = true :=
  rowCheck_of_vals stats_r9 rank_r9 ug_r9 (by decide +kernel)

private theorem stats_r10 : triStatsFast 106 34 34 16 = (29070, 1779084, 635868) := by decide +kernel
private theorem rank_r10_0 : triRankChunk 78 34 34 16 70 37 0 = 321516 := by decide +kernel
private theorem rank_r10_1 : triRankChunk 78 34 34 16 37 0 321516 = 662927 := by decide +kernel
private theorem rank_r10 : triRankFastB 78 106 34 34 16 = 662927 := by
  apply triRankFastB_of_chunk
  rw [show 106 + 1 = 70 + 37 by decide, triRankChunk_add, Nat.zero_add, rank_r10_0]
  exact rank_r10_1
private def cML_ug_r10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 203, 218, 232, 245, 257, 268, 278, 287, 295, 302, 308, 313, 317, 320, 322]
private def rIL_ug_r10 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315]
private theorem cMF_ug_r10 : cFastB 34 34 16 140 34 34 = 323 := by decide +kernel
private theorem root_ug_r10 : Nat.sqrt 323 = 17 := by decide +kernel
private theorem cm_ug_r10 : buildCMid 34 34 16 140 (nmin (106 + 1) 34) 0 = cML_ug_r10 := by decide +kernel
private theorem rl_ug_r10 : buildRInf 2 323 200 1 = rIL_ug_r10 := by decide +kernel
private theorem ug_r10_0 : pluckerChunk 106 34 34 16 140 2 17 cML_ug_r10 rIL_ug_r10 323 26 148 0 0 = (160573, 777811) := by decide +kernel
private theorem ug_r10_1 : pluckerChunk 106 34 34 16 140 2 17 cML_ug_r10 rIL_ug_r10 323 26 122 160573 777811 = (786976, 7152661) := by decide +kernel
private theorem ug_r10_2 : pluckerChunk 106 34 34 16 140 2 17 cML_ug_r10 rIL_ug_r10 323 26 96 786976 7152661 = (1280916, 22053445) := by decide +kernel
private theorem ug_r10_3 : pluckerChunk 106 34 34 16 140 2 17 cML_ug_r10 rIL_ug_r10 323 26 70 1280916 22053445 = (1556971, 37308204) := by decide +kernel
private theorem ug_r10_4 : pluckerChunk 106 34 34 16 140 2 17 cML_ug_r10 rIL_ug_r10 323 26 44 1556971 37308204 = (1630589, 43051189) := by decide +kernel
private theorem ug_r10_5 : pluckerChunk 106 34 34 16 140 2 17 cML_ug_r10 rIL_ug_r10 323 26 18 1630589 43051189 = (1631058, 43097842) := by decide +kernel
private theorem ug_r10_6 : pluckerChunk 106 34 34 16 140 2 17 cML_ug_r10 rIL_ug_r10 323 18 0 1631058 43097842 = (1631058, 43097842) := by decide +kernel
private theorem ug_r10 : pluckerUGFast 106 34 34 16 140 2 = (1631058, 43097842) := by
  apply pluckerUGFast_of_chunk cMF_ug_r10 root_ug_r10 cm_ug_r10 rl_ug_r10
  rw [show 34 + 140 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_0]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_1]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_2]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_3]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_4]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_5]
  exact ug_r10_6
private theorem r10 : rowCheck 1481 1760 2 ⟨78,106,34,34,16,2,104⟩ = true :=
  rowCheck_of_vals stats_r10 rank_r10 ug_r10 (by decide +kernel)

private theorem stats_w6_stage0 : triStatsFast 199 63 62 29 = (176788, 20279778, 7186749) := by decide +kernel
private theorem rank_w6_stage0_0 : triRankChunk 146 63 62 29 70 130 0 = 527512 := by decide +kernel
private theorem rank_w6_stage0_1 : triRankChunk 146 63 62 29 70 60 527512 = 4383891 := by decide +kernel
private theorem rank_w6_stage0_2 : triRankChunk 146 63 62 29 60 0 4383891 = 7492571 := by decide +kernel
private theorem rank_w6_stage0 : triRankFastB 146 199 63 62 29 = 7492571 := by
  apply triRankFastB_of_chunk
  rw [show 199 + 1 = 70 + 130 by decide, triRankChunk_add, Nat.zero_add, rank_w6_stage0_0]
  rw [show 130 = 70 + 60 by decide, triRankChunk_add, Nat.zero_add, rank_w6_stage0_1]
  exact rank_w6_stage0_2
private def cML_ug_w6_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047]
private def rIL_ug_w6_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem cMF_ug_w6_stage0 : cFastB 63 62 29 262 62 63 = 1049 := by decide +kernel
private theorem root_ug_w6_stage0 : Nat.sqrt 1049 = 32 := by decide +kernel
private theorem cm_ug_w6_stage0 : buildCMid 63 62 29 262 (nmin (199 + 1) 62) 0 = cML_ug_w6_stage0 := by decide +kernel
private theorem rl_ug_w6_stage0 : buildRInf 47 1049 200 1 = rIL_ug_w6_stage0 := by decide +kernel
private theorem ug_w6_stage0_0 : pluckerChunk 199 63 62 29 262 47 32 cML_ug_w6_stage0 rIL_ug_w6_stage0 1049 26 299 0 0 = (243565, 12137740) := by decide +kernel
private theorem ug_w6_stage0_1 : pluckerChunk 199 63 62 29 262 47 32 cML_ug_w6_stage0 rIL_ug_w6_stage0 1049 26 273 243565 12137740 = (1644705, 85616268) := by decide +kernel
private theorem ug_w6_stage0_2 : pluckerChunk 199 63 62 29 262 47 32 cML_ug_w6_stage0 rIL_ug_w6_stage0 1049 26 247 1644705 85616268 = (4444354, 251252450) := by decide +kernel
private theorem ug_w6_stage0_3 : pluckerChunk 199 63 62 29 262 47 32 cML_ug_w6_stage0 rIL_ug_w6_stage0 1049 26 221 4444354 251252450 = (6788007, 444642829) := by decide +kernel
private theorem ug_w6_stage0_4 : pluckerChunk 199 63 62 29 262 47 32 cML_ug_w6_stage0 rIL_ug_w6_stage0 1049 26 195 6788007 444642829 = (8422536, 621957252) := by decide +kernel
private theorem ug_w6_stage0_5 : pluckerChunk 199 63 62 29 262 47 32 cML_ug_w6_stage0 rIL_ug_w6_stage0 1049 26 169 8422536 621957252 = (9347957, 746321857) := by decide +kernel
private theorem ug_w6_stage0_6 : pluckerChunk 199 63 62 29 262 47 32 cML_ug_w6_stage0 rIL_ug_w6_stage0 1049 26 143 9347957 746321857 = (9614847, 788986700) := by decide +kernel
private theorem ug_w6_stage0_7 : pluckerChunk 199 63 62 29 262 47 32 cML_ug_w6_stage0 rIL_ug_w6_stage0 1049 26 117 9614847 788986700 = (9618427, 789654375) := by decide +kernel
private theorem ug_w6_stage0_8 : pluckerChunk 199 63 62 29 262 47 32 cML_ug_w6_stage0 rIL_ug_w6_stage0 1049 26 91 9618427 789654375 = (9618427, 789654375) := by decide +kernel
private theorem ug_w6_stage0_9 : pluckerChunk 199 63 62 29 262 47 32 cML_ug_w6_stage0 rIL_ug_w6_stage0 1049 26 65 9618427 789654375 = (9618427, 789654375) := by decide +kernel
private theorem ug_w6_stage0_10 : pluckerChunk 199 63 62 29 262 47 32 cML_ug_w6_stage0 rIL_ug_w6_stage0 1049 26 39 9618427 789654375 = (9618427, 789654375) := by decide +kernel
private theorem ug_w6_stage0_11 : pluckerChunk 199 63 62 29 262 47 32 cML_ug_w6_stage0 rIL_ug_w6_stage0 1049 26 13 9618427 789654375 = (9618427, 789654375) := by decide +kernel
private theorem ug_w6_stage0_12 : pluckerChunk 199 63 62 29 262 47 32 cML_ug_w6_stage0 rIL_ug_w6_stage0 1049 13 0 9618427 789654375 = (9618427, 789654375) := by decide +kernel
private theorem ug_w6_stage0 : pluckerUGFast 199 63 62 29 262 47 = (9618427, 789654375) := by
  apply pluckerUGFast_of_chunk cMF_ug_w6_stage0 root_ug_w6_stage0 cm_ug_w6_stage0 rl_ug_w6_stage0
  rw [show 63 + 262 = 26 + 299 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage0_0]
  rw [show 299 = 26 + 273 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage0_1]
  rw [show 273 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage0_2]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage0_3]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage0_4]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage0_5]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage0_6]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage0_7]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage0_8]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage0_9]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage0_10]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage0_11]
  exact ug_w6_stage0_12
private def cML_other_w6_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047]
private def rIL_other_w6_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021]
private theorem cMF_other_w6_stage0 : cFastB 63 62 29 262 62 63 = 1049 := by decide +kernel
private theorem root_other_w6_stage0 : Nat.sqrt 1049 = 32 := by decide +kernel
private theorem cm_other_w6_stage0 : buildCMid 63 62 29 262 (nmin (199 + 1) 62) 0 = cML_other_w6_stage0 := by decide +kernel
private theorem rl_other_w6_stage0 : buildRInf 9 1049 200 1 = rIL_other_w6_stage0 := by decide +kernel
private theorem other_w6_stage0_0 : pluckerChunk 199 63 62 29 262 9 32 cML_other_w6_stage0 rIL_other_w6_stage0 1049 26 299 0 0 = (309267, 3658458) := by decide +kernel
private theorem other_w6_stage0_1 : pluckerChunk 199 63 62 29 262 9 32 cML_other_w6_stage0 rIL_other_w6_stage0 1049 26 273 309267 3658458 = (2129319, 29887368) := by decide +kernel
private theorem other_w6_stage0_2 : pluckerChunk 199 63 62 29 262 9 32 cML_other_w6_stage0 rIL_other_w6_stage0 1049 26 247 2129319 29887368 = (5928103, 104845731) := by decide +kernel
private theorem other_w6_stage0_3 : pluckerChunk 199 63 62 29 262 9 32 cML_other_w6_stage0 rIL_other_w6_stage0 1049 26 221 5928103 104845731 = (9454880, 242169322) := by decide +kernel
private theorem other_w6_stage0_4 : pluckerChunk 199 63 62 29 262 9 32 cML_other_w6_stage0 rIL_other_w6_stage0 1049 26 195 9454880 242169322 = (12284655, 424139227) := by decide +kernel
private theorem other_w6_stage0_5 : pluckerChunk 199 63 62 29 262 9 32 cML_other_w6_stage0 rIL_other_w6_stage0 1049 26 169 12284655 424139227 = (14405306, 615311520) := by decide +kernel
private theorem other_w6_stage0_6 : pluckerChunk 199 63 62 29 262 9 32 cML_other_w6_stage0 rIL_other_w6_stage0 1049 26 143 14405306 615311520 = (15816833, 778811753) := by decide +kernel
private theorem other_w6_stage0_7 : pluckerChunk 199 63 62 29 262 9 32 cML_other_w6_stage0 rIL_other_w6_stage0 1049 26 117 15816833 778811753 = (16525587, 878731040) := by decide +kernel
private theorem other_w6_stage0_8 : pluckerChunk 199 63 62 29 262 9 32 cML_other_w6_stage0 rIL_other_w6_stage0 1049 26 91 16525587 878731040 = (16687866, 905521348) := by decide +kernel
private theorem other_w6_stage0_9 : pluckerChunk 199 63 62 29 262 9 32 cML_other_w6_stage0 rIL_other_w6_stage0 1049 26 65 16687866 905521348 = (16688955, 905728556) := by decide +kernel
private theorem other_w6_stage0_10 : pluckerChunk 199 63 62 29 262 9 32 cML_other_w6_stage0 rIL_other_w6_stage0 1049 26 39 16688955 905728556 = (16688955, 905728556) := by decide +kernel
private theorem other_w6_stage0_11 : pluckerChunk 199 63 62 29 262 9 32 cML_other_w6_stage0 rIL_other_w6_stage0 1049 26 13 16688955 905728556 = (16688955, 905728556) := by decide +kernel
private theorem other_w6_stage0_12 : pluckerChunk 199 63 62 29 262 9 32 cML_other_w6_stage0 rIL_other_w6_stage0 1049 13 0 16688955 905728556 = (16688955, 905728556) := by decide +kernel
private theorem other_w6_stage0 : pluckerUGFast 199 63 62 29 262 9 = (16688955, 905728556) := by
  apply pluckerUGFast_of_chunk cMF_other_w6_stage0 root_other_w6_stage0 cm_other_w6_stage0 rl_other_w6_stage0
  rw [show 63 + 262 = 26 + 299 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage0_0]
  rw [show 299 = 26 + 273 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage0_1]
  rw [show 273 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage0_2]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage0_3]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage0_4]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage0_5]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage0_6]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage0_7]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage0_8]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage0_9]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage0_10]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage0_11]
  exact other_w6_stage0_12
theorem w6_stage0 : skewCheck 1481 1760 25000 9 ⟨146,199,63,62,29,47,143⟩ = true :=
  skewCheck_of_vals stats_w6_stage0 rank_w6_stage0 other_w6_stage0 ug_w6_stage0 (by decide +kernel)

private theorem stats_w6_stage1 : triStatsFast 192 61 61 28 = (160225, 17743070, 6306340) := by decide +kernel
private theorem rank_w6_stage1_0 : triRankChunk 141 61 61 28 70 123 0 = 521695 := by decide +kernel
private theorem rank_w6_stage1_1 : triRankChunk 141 61 61 28 70 53 521695 = 4257610 := by decide +kernel
private theorem rank_w6_stage1_2 : triRankChunk 141 61 61 28 53 0 4257610 = 6562875 := by decide +kernel
private theorem rank_w6_stage1 : triRankFastB 141 192 61 61 28 = 6562875 := by
  apply triRankFastB_of_chunk
  rw [show 192 + 1 = 70 + 123 by decide, triRankChunk_add, Nat.zero_add, rank_w6_stage1_0]
  rw [show 123 = 70 + 53 by decide, triRankChunk_add, Nat.zero_add, rank_w6_stage1_1]
  exact rank_w6_stage1_2
private def cML_ug_w6_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 608, 635, 661, 686, 710, 733, 755, 776, 796, 815, 833, 850, 866, 881, 895, 908, 920, 931, 941, 950, 958, 965, 971, 976, 980, 983, 985]
private def rIL_ug_w6_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972]
private theorem cMF_ug_w6_stage1 : cFastB 61 61 28 253 61 61 = 986 := by decide +kernel
private theorem root_ug_w6_stage1 : Nat.sqrt 986 = 31 := by decide +kernel
private theorem cm_ug_w6_stage1 : buildCMid 61 61 28 253 (nmin (192 + 1) 61) 0 = cML_ug_w6_stage1 := by decide +kernel
private theorem rl_ug_w6_stage1 : buildRInf 36 986 200 1 = rIL_ug_w6_stage1 := by decide +kernel
private theorem ug_w6_stage1_0 : pluckerChunk 192 61 61 28 253 36 31 cML_ug_w6_stage1 rIL_ug_w6_stage1 986 26 288 0 0 = (250481, 9726961) := by decide +kernel
private theorem ug_w6_stage1_1 : pluckerChunk 192 61 61 28 253 36 31 cML_ug_w6_stage1 rIL_ug_w6_stage1 986 26 262 250481 9726961 = (1695717, 69614457) := by decide +kernel
private theorem ug_w6_stage1_2 : pluckerChunk 192 61 61 28 253 36 31 cML_ug_w6_stage1 rIL_ug_w6_stage1 986 26 236 1695717 69614457 = (4474765, 206069234) := by decide +kernel
private theorem ug_w6_stage1_3 : pluckerChunk 192 61 61 28 253 36 31 cML_ug_w6_stage1 rIL_ug_w6_stage1 986 26 210 4474765 206069234 = (6760685, 373448459) := by decide +kernel
private theorem ug_w6_stage1_4 : pluckerChunk 192 61 61 28 253 36 31 cML_ug_w6_stage1 rIL_ug_w6_stage1 986 26 184 6760685 373448459 = (8380069, 534053488) := by decide +kernel
private theorem ug_w6_stage1_5 : pluckerChunk 192 61 61 28 253 36 31 cML_ug_w6_stage1 rIL_ug_w6_stage1 986 26 158 8380069 534053488 = (9332917, 653224323) := by decide +kernel
private theorem ug_w6_stage1_6 : pluckerChunk 192 61 61 28 253 36 31 cML_ug_w6_stage1 rIL_ug_w6_stage1 986 26 132 9332917 653224323 = (9647790, 700628929) := by decide +kernel
private theorem ug_w6_stage1_7 : pluckerChunk 192 61 61 28 253 36 31 cML_ug_w6_stage1 rIL_ug_w6_stage1 986 26 106 9647790 700628929 = (9656845, 702222667) := by decide +kernel
private theorem ug_w6_stage1_8 : pluckerChunk 192 61 61 28 253 36 31 cML_ug_w6_stage1 rIL_ug_w6_stage1 986 26 80 9656845 702222667 = (9656845, 702222667) := by decide +kernel
private theorem ug_w6_stage1_9 : pluckerChunk 192 61 61 28 253 36 31 cML_ug_w6_stage1 rIL_ug_w6_stage1 986 26 54 9656845 702222667 = (9656845, 702222667) := by decide +kernel
private theorem ug_w6_stage1_10 : pluckerChunk 192 61 61 28 253 36 31 cML_ug_w6_stage1 rIL_ug_w6_stage1 986 26 28 9656845 702222667 = (9656845, 702222667) := by decide +kernel
private theorem ug_w6_stage1_11 : pluckerChunk 192 61 61 28 253 36 31 cML_ug_w6_stage1 rIL_ug_w6_stage1 986 26 2 9656845 702222667 = (9656845, 702222667) := by decide +kernel
private theorem ug_w6_stage1_12 : pluckerChunk 192 61 61 28 253 36 31 cML_ug_w6_stage1 rIL_ug_w6_stage1 986 2 0 9656845 702222667 = (9656845, 702222667) := by decide +kernel
private theorem ug_w6_stage1 : pluckerUGFast 192 61 61 28 253 36 = (9656845, 702222667) := by
  apply pluckerUGFast_of_chunk cMF_ug_w6_stage1 root_ug_w6_stage1 cm_ug_w6_stage1 rl_ug_w6_stage1
  rw [show 61 + 253 = 26 + 288 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage1_0]
  rw [show 288 = 26 + 262 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage1_1]
  rw [show 262 = 26 + 236 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage1_2]
  rw [show 236 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage1_3]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage1_4]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage1_5]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage1_6]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage1_7]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage1_8]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage1_9]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage1_10]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage1_11]
  exact ug_w6_stage1_12
private def cML_other_w6_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 608, 635, 661, 686, 710, 733, 755, 776, 796, 815, 833, 850, 866, 881, 895, 908, 920, 931, 941, 950, 958, 965, 971, 976, 980, 983, 985]
private def rIL_other_w6_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539, 568, 597, 627, 657, 688, 719, 751, 783, 816, 849, 883, 917, 952]
private theorem cMF_other_w6_stage1 : cFastB 61 61 28 253 61 61 = 986 := by decide +kernel
private theorem root_other_w6_stage1 : Nat.sqrt 986 = 31 := by decide +kernel
private theorem cm_other_w6_stage1 : buildCMid 61 61 28 253 (nmin (192 + 1) 61) 0 = cML_other_w6_stage1 := by decide +kernel
private theorem rl_other_w6_stage1 : buildRInf 13 986 200 1 = rIL_other_w6_stage1 := by decide +kernel
private theorem other_w6_stage1_0 : pluckerChunk 192 61 61 28 253 13 31 cML_other_w6_stage1 rIL_other_w6_stage1 986 26 288 0 0 = (290248, 4594764) := by decide +kernel
private theorem other_w6_stage1_1 : pluckerChunk 192 61 61 28 253 13 31 cML_other_w6_stage1 rIL_other_w6_stage1 986 26 262 290248 4594764 = (1989036, 35883807) := by decide +kernel
private theorem other_w6_stage1_2 : pluckerChunk 192 61 61 28 253 13 31 cML_other_w6_stage1 rIL_other_w6_stage1 986 26 236 1989036 35883807 = (5354986, 120058086) := by decide +kernel
private theorem other_w6_stage1_3 : pluckerChunk 192 61 61 28 253 13 31 cML_other_w6_stage1 rIL_other_w6_stage1 986 26 210 5354986 120058086 = (8306658, 259049515) := by decide +kernel
private theorem other_w6_stage1_4 : pluckerChunk 192 61 61 28 253 13 31 cML_other_w6_stage1 rIL_other_w6_stage1 986 26 184 8306658 259049515 = (10593020, 425824864) := by decide +kernel
private theorem other_w6_stage1_5 : pluckerChunk 192 61 61 28 253 13 31 cML_other_w6_stage1 rIL_other_w6_stage1 986 26 158 10593020 425824864 = (12212846, 585849001) := by decide +kernel
private theorem other_w6_stage1_6 : pluckerChunk 192 61 61 28 253 13 31 cML_other_w6_stage1 rIL_other_w6_stage1 986 26 132 12212846 585849001 = (13166141, 704462618) := by decide +kernel
private theorem other_w6_stage1_7 : pluckerChunk 192 61 61 28 253 13 31 cML_other_w6_stage1 rIL_other_w6_stage1 986 26 106 13166141 704462618 = (13494715, 753532707) := by decide +kernel
private theorem other_w6_stage1_8 : pluckerChunk 192 61 61 28 253 13 31 cML_other_w6_stage1 rIL_other_w6_stage1 986 26 80 13494715 753532707 = (13513426, 756768123) := by decide +kernel
private theorem other_w6_stage1_9 : pluckerChunk 192 61 61 28 253 13 31 cML_other_w6_stage1 rIL_other_w6_stage1 986 26 54 13513426 756768123 = (13513426, 756768123) := by decide +kernel
private theorem other_w6_stage1_10 : pluckerChunk 192 61 61 28 253 13 31 cML_other_w6_stage1 rIL_other_w6_stage1 986 26 28 13513426 756768123 = (13513426, 756768123) := by decide +kernel
private theorem other_w6_stage1_11 : pluckerChunk 192 61 61 28 253 13 31 cML_other_w6_stage1 rIL_other_w6_stage1 986 26 2 13513426 756768123 = (13513426, 756768123) := by decide +kernel
private theorem other_w6_stage1_12 : pluckerChunk 192 61 61 28 253 13 31 cML_other_w6_stage1 rIL_other_w6_stage1 986 2 0 13513426 756768123 = (13513426, 756768123) := by decide +kernel
private theorem other_w6_stage1 : pluckerUGFast 192 61 61 28 253 13 = (13513426, 756768123) := by
  apply pluckerUGFast_of_chunk cMF_other_w6_stage1 root_other_w6_stage1 cm_other_w6_stage1 rl_other_w6_stage1
  rw [show 61 + 253 = 26 + 288 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage1_0]
  rw [show 288 = 26 + 262 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage1_1]
  rw [show 262 = 26 + 236 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage1_2]
  rw [show 236 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage1_3]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage1_4]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage1_5]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage1_6]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage1_7]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage1_8]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage1_9]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage1_10]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage1_11]
  exact other_w6_stage1_12
theorem w6_stage1 : skewCheck 1481 1760 25000 13 ⟨141,192,61,61,28,36,147⟩ = true :=
  skewCheck_of_vals stats_w6_stage1 rank_w6_stage1 other_w6_stage1 ug_w6_stage1 (by decide +kernel)

private theorem stats_w6_stage2 : triStatsFast 177 56 56 26 = (125550, 12810006, 4538412) := by decide +kernel
private theorem rank_w6_stage2_0 : triRankChunk 130 56 56 26 70 108 0 = 482513 := by decide +kernel
private theorem rank_w6_stage2_1 : triRankChunk 130 56 56 26 70 38 482513 = 3773298 := by decide +kernel
private theorem rank_w6_stage2_2 : triRankChunk 130 56 56 26 38 0 3773298 = 4748277 := by decide +kernel
private theorem rank_w6_stage2 : triRankFastB 130 177 56 56 26 = 4748277 := by
  apply triRankFastB_of_chunk
  rw [show 177 + 1 = 70 + 108 by decide, triRankChunk_add, Nat.zero_add, rank_w6_stage2_0]
  rw [show 108 = 70 + 38 by decide, triRankChunk_add, Nat.zero_add, rank_w6_stage2_1]
  exact rank_w6_stage2_2
private def cML_ug_w6_stage2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_ug_w6_stage2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693, 732, 772, 812]
private theorem cMF_ug_w6_stage2 : cFastB 56 56 26 233 56 56 = 837 := by decide +kernel
private theorem root_ug_w6_stage2 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem cm_ug_w6_stage2 : buildCMid 56 56 26 233 (nmin (177 + 1) 56) 0 = cML_ug_w6_stage2 := by decide +kernel
private theorem rl_ug_w6_stage2 : buildRInf 23 837 200 1 = rIL_ug_w6_stage2 := by decide +kernel
private theorem ug_w6_stage2_0 : pluckerChunk 177 56 56 26 233 23 28 cML_ug_w6_stage2 rIL_ug_w6_stage2 837 26 263 0 0 = (247023, 6381444) := by decide +kernel
private theorem ug_w6_stage2_1 : pluckerChunk 177 56 56 26 233 23 28 cML_ug_w6_stage2 rIL_ug_w6_stage2 837 26 237 247023 6381444 = (1670211, 46856742) := by decide +kernel
private theorem ug_w6_stage2_2 : pluckerChunk 177 56 56 26 233 23 28 cML_ug_w6_stage2 rIL_ug_w6_stage2 837 26 211 1670211 46856742 = (4060456, 139684861) := by decide +kernel
private theorem ug_w6_stage2_3 : pluckerChunk 177 56 56 26 233 23 28 cML_ug_w6_stage2 rIL_ug_w6_stage2 837 26 185 4060456 139684861 = (5921003, 259284276) := by decide +kernel
private theorem ug_w6_stage2_4 : pluckerChunk 177 56 56 26 233 23 28 cML_ug_w6_stage2 rIL_ug_w6_stage2 837 26 159 5921003 259284276 = (7215738, 376049223) := by decide +kernel
private theorem ug_w6_stage2_5 : pluckerChunk 177 56 56 26 233 23 28 cML_ug_w6_stage2 rIL_ug_w6_stage2 837 26 133 7215738 376049223 = (7944662, 460557146) := by decide +kernel
private theorem ug_w6_stage2_6 : pluckerChunk 177 56 56 26 233 23 28 cML_ug_w6_stage2 rIL_ug_w6_stage2 837 26 107 7944662 460557146 = (8146173, 488925014) := by decide +kernel
private theorem ug_w6_stage2_7 : pluckerChunk 177 56 56 26 233 23 28 cML_ug_w6_stage2 rIL_ug_w6_stage2 837 26 81 8146173 488925014 = (8148087, 489243998) := by decide +kernel
private theorem ug_w6_stage2_8 : pluckerChunk 177 56 56 26 233 23 28 cML_ug_w6_stage2 rIL_ug_w6_stage2 837 26 55 8148087 489243998 = (8148087, 489243998) := by decide +kernel
private theorem ug_w6_stage2_9 : pluckerChunk 177 56 56 26 233 23 28 cML_ug_w6_stage2 rIL_ug_w6_stage2 837 26 29 8148087 489243998 = (8148087, 489243998) := by decide +kernel
private theorem ug_w6_stage2_10 : pluckerChunk 177 56 56 26 233 23 28 cML_ug_w6_stage2 rIL_ug_w6_stage2 837 26 3 8148087 489243998 = (8148087, 489243998) := by decide +kernel
private theorem ug_w6_stage2_11 : pluckerChunk 177 56 56 26 233 23 28 cML_ug_w6_stage2 rIL_ug_w6_stage2 837 3 0 8148087 489243998 = (8148087, 489243998) := by decide +kernel
private theorem ug_w6_stage2 : pluckerUGFast 177 56 56 26 233 23 = (8148087, 489243998) := by
  apply pluckerUGFast_of_chunk cMF_ug_w6_stage2 root_ug_w6_stage2 cm_ug_w6_stage2 rl_ug_w6_stage2
  rw [show 56 + 233 = 26 + 263 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage2_0]
  rw [show 263 = 26 + 237 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage2_1]
  rw [show 237 = 26 + 211 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage2_2]
  rw [show 211 = 26 + 185 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage2_3]
  rw [show 185 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage2_4]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage2_5]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage2_6]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage2_7]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage2_8]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage2_9]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage2_10]
  exact ug_w6_stage2_11
private def cML_other_w6_stage2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_other_w6_stage2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702, 739, 776, 814]
private theorem cMF_other_w6_stage2 : cFastB 56 56 26 233 56 56 = 837 := by decide +kernel
private theorem root_other_w6_stage2 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem cm_other_w6_stage2 : buildCMid 56 56 26 233 (nmin (177 + 1) 56) 0 = cML_other_w6_stage2 := by decide +kernel
private theorem rl_other_w6_stage2 : buildRInf 20 837 200 1 = rIL_other_w6_stage2 := by decide +kernel
private theorem other_w6_stage2_0 : pluckerChunk 177 56 56 26 233 20 28 cML_other_w6_stage2 rIL_other_w6_stage2 837 26 263 0 0 = (252210, 5758710) := by decide +kernel
private theorem other_w6_stage2_1 : pluckerChunk 177 56 56 26 233 20 28 cML_other_w6_stage2 rIL_other_w6_stage2 837 26 237 252210 5758710 = (1708470, 42801423) := by decide +kernel
private theorem other_w6_stage2_2 : pluckerChunk 177 56 56 26 233 20 28 cML_other_w6_stage2 rIL_other_w6_stage2 837 26 211 1708470 42801423 = (4167623, 130426386) := by decide +kernel
private theorem other_w6_stage2_3 : pluckerChunk 177 56 56 26 233 20 28 cML_other_w6_stage2 rIL_other_w6_stage2 837 26 185 4167623 130426386 = (6100164, 248220075) := by decide +kernel
private theorem other_w6_stage2_4 : pluckerChunk 177 56 56 26 233 20 28 cML_other_w6_stage2 rIL_other_w6_stage2 837 26 159 6100164 248220075 = (7466893, 366922984) := by decide +kernel
private theorem other_w6_stage2_5 : pluckerChunk 177 56 56 26 233 20 28 cML_other_w6_stage2 rIL_other_w6_stage2 837 26 133 7466893 366922984 = (8267810, 457112868) := by decide +kernel
private theorem other_w6_stage2_6 : pluckerChunk 177 56 56 26 233 20 28 cML_other_w6_stage2 rIL_other_w6_stage2 837 26 107 8267810 457112868 = (8527314, 492823633) := by decide +kernel
private theorem other_w6_stage2_7 : pluckerChunk 177 56 56 26 233 20 28 cML_other_w6_stage2 rIL_other_w6_stage2 837 26 81 8527314 492823633 = (8534649, 494012649) := by decide +kernel
private theorem other_w6_stage2_8 : pluckerChunk 177 56 56 26 233 20 28 cML_other_w6_stage2 rIL_other_w6_stage2 837 26 55 8534649 494012649 = (8534649, 494012649) := by decide +kernel
private theorem other_w6_stage2_9 : pluckerChunk 177 56 56 26 233 20 28 cML_other_w6_stage2 rIL_other_w6_stage2 837 26 29 8534649 494012649 = (8534649, 494012649) := by decide +kernel
private theorem other_w6_stage2_10 : pluckerChunk 177 56 56 26 233 20 28 cML_other_w6_stage2 rIL_other_w6_stage2 837 26 3 8534649 494012649 = (8534649, 494012649) := by decide +kernel
private theorem other_w6_stage2_11 : pluckerChunk 177 56 56 26 233 20 28 cML_other_w6_stage2 rIL_other_w6_stage2 837 3 0 8534649 494012649 = (8534649, 494012649) := by decide +kernel
private theorem other_w6_stage2 : pluckerUGFast 177 56 56 26 233 20 = (8534649, 494012649) := by
  apply pluckerUGFast_of_chunk cMF_other_w6_stage2 root_other_w6_stage2 cm_other_w6_stage2 rl_other_w6_stage2
  rw [show 56 + 233 = 26 + 263 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage2_0]
  rw [show 263 = 26 + 237 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage2_1]
  rw [show 237 = 26 + 211 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage2_2]
  rw [show 211 = 26 + 185 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage2_3]
  rw [show 185 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage2_4]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage2_5]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage2_6]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage2_7]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage2_8]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage2_9]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage2_10]
  exact other_w6_stage2_11
theorem w6_stage2 : skewCheck 1481 1760 25000 20 ⟨130,177,56,56,26,23,167⟩ = true :=
  skewCheck_of_vals stats_w6_stage2 rank_w6_stage2 other_w6_stage2 ug_w6_stage2 (by decide +kernel)

private theorem stats_w6_stage3 : triStatsFast 166 52 52 22 = (100533, 9606962, 3345925) := by decide +kernel
private theorem rank_w6_stage3_0 : triRankChunk 122 52 52 22 70 97 0 = 438830 := by decide +kernel
private theorem rank_w6_stage3_1 : triRankChunk 122 52 52 22 70 27 438830 = 3207521 := by decide +kernel
private theorem rank_w6_stage3_2 : triRankChunk 122 52 52 22 27 0 3207521 = 3580121 := by decide +kernel
private theorem rank_w6_stage3 : triRankFastB 122 166 52 52 22 = 3580121 := by
  apply triRankFastB_of_chunk
  rw [show 166 + 1 = 70 + 97 by decide, triRankChunk_add, Nat.zero_add, rank_w6_stage3_0]
  rw [show 97 = 70 + 27 by decide, triRankChunk_add, Nat.zero_add, rank_w6_stage3_1]
  exact rank_w6_stage3_2
private def cML_ug_w6_stage3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 482, 503, 523, 542, 560, 577, 593, 608, 622, 635, 647, 658, 668, 677, 685, 692, 698, 703, 707, 710, 712]
private def rIL_ug_w6_stage3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681]
private theorem cMF_ug_w6_stage3 : cFastB 52 52 22 218 52 52 = 713 := by decide +kernel
private theorem root_ug_w6_stage3 : Nat.sqrt 713 = 26 := by decide +kernel
private theorem cm_ug_w6_stage3 : buildCMid 52 52 22 218 (nmin (166 + 1) 52) 0 = cML_ug_w6_stage3 := by decide +kernel
private theorem rl_ug_w6_stage3 : buildRInf 16 713 200 1 = rIL_ug_w6_stage3 := by decide +kernel
private theorem ug_w6_stage3_0 : pluckerChunk 166 52 52 22 218 16 26 cML_ug_w6_stage3 rIL_ug_w6_stage3 713 26 244 0 0 = (240107, 4522167) := by decide +kernel
private theorem ug_w6_stage3_1 : pluckerChunk 166 52 52 22 218 16 26 cML_ug_w6_stage3 rIL_ug_w6_stage3 713 26 218 240107 4522167 = (1614676, 34051185) := by decide +kernel
private theorem ug_w6_stage3_2 : pluckerChunk 166 52 52 22 218 16 26 cML_ug_w6_stage3 rIL_ug_w6_stage3 713 26 192 1614676 34051185 = (3585372, 101987614) := by decide +kernel
private theorem ug_w6_stage3_3 : pluckerChunk 166 52 52 22 218 16 26 cML_ug_w6_stage3 rIL_ug_w6_stage3 713 26 166 3585372 101987614 = (5076927, 191778224) := by decide +kernel
private theorem ug_w6_stage3_4 : pluckerChunk 166 52 52 22 218 16 26 cML_ug_w6_stage3 rIL_ug_w6_stage3 713 26 140 5076927 191778224 = (6086494, 278637698) := by decide +kernel
private theorem ug_w6_stage3_5 : pluckerChunk 166 52 52 22 218 16 26 cML_ug_w6_stage3 rIL_ug_w6_stage3 713 26 114 6086494 278637698 = (6614154, 337510864) := by decide +kernel
private theorem ug_w6_stage3_6 : pluckerChunk 166 52 52 22 218 16 26 cML_ug_w6_stage3 rIL_ug_w6_stage3 713 26 88 6614154 337510864 = (6722820, 352240450) := by decide +kernel
private theorem ug_w6_stage3_7 : pluckerChunk 166 52 52 22 218 16 26 cML_ug_w6_stage3 rIL_ug_w6_stage3 713 26 62 6722820 352240450 = (6722852, 352245669) := by decide +kernel
private theorem ug_w6_stage3_8 : pluckerChunk 166 52 52 22 218 16 26 cML_ug_w6_stage3 rIL_ug_w6_stage3 713 26 36 6722852 352245669 = (6722852, 352245669) := by decide +kernel
private theorem ug_w6_stage3_9 : pluckerChunk 166 52 52 22 218 16 26 cML_ug_w6_stage3 rIL_ug_w6_stage3 713 26 10 6722852 352245669 = (6722852, 352245669) := by decide +kernel
private theorem ug_w6_stage3_10 : pluckerChunk 166 52 52 22 218 16 26 cML_ug_w6_stage3 rIL_ug_w6_stage3 713 10 0 6722852 352245669 = (6722852, 352245669) := by decide +kernel
private theorem ug_w6_stage3 : pluckerUGFast 166 52 52 22 218 16 = (6722852, 352245669) := by
  apply pluckerUGFast_of_chunk cMF_ug_w6_stage3 root_ug_w6_stage3 cm_ug_w6_stage3 rl_ug_w6_stage3
  rw [show 52 + 218 = 26 + 244 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage3_0]
  rw [show 244 = 26 + 218 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage3_1]
  rw [show 218 = 26 + 192 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage3_2]
  rw [show 192 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage3_3]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage3_4]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage3_5]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage3_6]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage3_7]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage3_8]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage3_9]
  exact ug_w6_stage3_10
private def cML_other_w6_stage3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 299, 322, 345, 368, 391, 414, 437, 460, 482, 503, 523, 542, 560, 577, 593, 608, 622, 635, 647, 658, 668, 677, 685, 692, 698, 703, 707, 710, 712]
private def rIL_other_w6_stage3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685]
private theorem cMF_other_w6_stage3 : cFastB 52 52 22 218 52 52 = 713 := by decide +kernel
private theorem root_other_w6_stage3 : Nat.sqrt 713 = 26 := by decide +kernel
private theorem cm_other_w6_stage3 : buildCMid 52 52 22 218 (nmin (166 + 1) 52) 0 = cML_other_w6_stage3 := by decide +kernel
private theorem rl_other_w6_stage3 : buildRInf 22 713 200 1 = rIL_other_w6_stage3 := by decide +kernel
private theorem other_w6_stage3_0 : pluckerChunk 166 52 52 22 218 22 26 cML_other_w6_stage3 rIL_other_w6_stage3 713 26 244 0 0 = (229733, 5705391) := by decide +kernel
private theorem other_w6_stage3_1 : pluckerChunk 166 52 52 22 218 22 26 cML_other_w6_stage3 rIL_other_w6_stage3 713 26 218 229733 5705391 = (1538362, 41678667) := by decide +kernel
private theorem other_w6_stage3_2 : pluckerChunk 166 52 52 22 218 22 26 cML_other_w6_stage3 rIL_other_w6_stage3 713 26 192 1538362 41678667 = (3386692, 117595581) := by decide +kernel
private theorem other_w6_stage3_3 : pluckerChunk 166 52 52 22 218 22 26 cML_other_w6_stage3 rIL_other_w6_stage3 713 26 166 3386692 117595581 = (4753057, 209133183) := by decide +kernel
private theorem other_w6_stage3_4 : pluckerChunk 166 52 52 22 218 22 26 cML_other_w6_stage3 rIL_other_w6_stage3 713 26 140 4753057 209133183 = (5637434, 291229769) := by decide +kernel
private theorem other_w6_stage3_5 : pluckerChunk 166 52 52 22 218 22 26 cML_other_w6_stage3 rIL_other_w6_stage3 713 26 114 5637434 291229769 = (6041119, 338975630) := by decide +kernel
private theorem other_w6_stage3_6 : pluckerChunk 166 52 52 22 218 22 26 cML_other_w6_stage3 rIL_other_w6_stage3 713 26 88 6041119 338975630 = (6086579, 345422094) := by decide +kernel
private theorem other_w6_stage3_7 : pluckerChunk 166 52 52 22 218 22 26 cML_other_w6_stage3 rIL_other_w6_stage3 713 26 62 6086579 345422094 = (6086579, 345422094) := by decide +kernel
private theorem other_w6_stage3_8 : pluckerChunk 166 52 52 22 218 22 26 cML_other_w6_stage3 rIL_other_w6_stage3 713 26 36 6086579 345422094 = (6086579, 345422094) := by decide +kernel
private theorem other_w6_stage3_9 : pluckerChunk 166 52 52 22 218 22 26 cML_other_w6_stage3 rIL_other_w6_stage3 713 26 10 6086579 345422094 = (6086579, 345422094) := by decide +kernel
private theorem other_w6_stage3_10 : pluckerChunk 166 52 52 22 218 22 26 cML_other_w6_stage3 rIL_other_w6_stage3 713 10 0 6086579 345422094 = (6086579, 345422094) := by decide +kernel
private theorem other_w6_stage3 : pluckerUGFast 166 52 52 22 218 22 = (6086579, 345422094) := by
  apply pluckerUGFast_of_chunk cMF_other_w6_stage3 root_other_w6_stage3 cm_other_w6_stage3 rl_other_w6_stage3
  rw [show 52 + 218 = 26 + 244 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage3_0]
  rw [show 244 = 26 + 218 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage3_1]
  rw [show 218 = 26 + 192 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage3_2]
  rw [show 192 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage3_3]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage3_4]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage3_5]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage3_6]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage3_7]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage3_8]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage3_9]
  exact other_w6_stage3_10
theorem w6_stage3 : skewCheck 1481 1760 25000 22 ⟨122,166,52,52,22,16,169⟩ = true :=
  skewCheck_of_vals stats_w6_stage3 rank_w6_stage3 other_w6_stage3 ug_w6_stage3 (by decide +kernel)

private theorem stats_w6_stage4 : triStatsFast 169 53 53 24 = (107625, 10472750, 3675275) := by decide +kernel
private theorem rank_w6_stage4_0 : triRankChunk 124 53 53 24 70 100 0 = 448843 := by decide +kernel
private theorem rank_w6_stage4_1 : triRankChunk 124 53 53 24 70 30 448843 = 3380970 := by decide +kernel
private theorem rank_w6_stage4_2 : triRankChunk 124 53 53 24 30 0 3380970 = 3884770 := by decide +kernel
private theorem rank_w6_stage4 : triRankFastB 124 169 53 53 24 = 3884770 := by
  apply triRankFastB_of_chunk
  rw [show 169 + 1 = 70 + 100 by decide, triRankChunk_add, Nat.zero_add, rank_w6_stage4_0]
  rw [show 100 = 70 + 30 by decide, triRankChunk_add, Nat.zero_add, rank_w6_stage4_1]
  exact rank_w6_stage4_2
private def cML_ug_w6_stage4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_ug_w6_stage4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748]
private theorem cMF_ug_w6_stage4 : cFastB 53 53 24 222 53 53 = 750 := by decide +kernel
private theorem root_ug_w6_stage4 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem cm_ug_w6_stage4 : buildCMid 53 53 24 222 (nmin (169 + 1) 53) 0 = cML_ug_w6_stage4 := by decide +kernel
private theorem rl_ug_w6_stage4 : buildRInf 16 750 200 1 = rIL_ug_w6_stage4 := by decide +kernel
private theorem ug_w6_stage4_0 : pluckerChunk 169 53 53 24 222 16 27 cML_ug_w6_stage4 rIL_ug_w6_stage4 750 26 249 0 0 = (245294, 4619754) := by decide +kernel
private theorem ug_w6_stage4_1 : pluckerChunk 169 53 53 24 222 16 27 cML_ug_w6_stage4 rIL_ug_w6_stage4 750 26 223 245294 4619754 = (1657049, 34894130) := by decide +kernel
private theorem ug_w6_stage4_2 : pluckerChunk 169 53 53 24 222 16 27 cML_ug_w6_stage4 rIL_ug_w6_stage4 750 26 197 1657049 34894130 = (3796643, 106462515) := by decide +kernel
private theorem ug_w6_stage4_3 : pluckerChunk 169 53 53 24 222 16 27 cML_ug_w6_stage4 rIL_ug_w6_stage4 750 26 171 3796643 106462515 = (5436671, 203319782) := by decide +kernel
private theorem ug_w6_stage4_4 : pluckerChunk 169 53 53 24 222 16 27 cML_ug_w6_stage4 rIL_ug_w6_stage4 750 26 145 5436671 203319782 = (6569699, 299522005) := by decide +kernel
private theorem ug_w6_stage4_5 : pluckerChunk 169 53 53 24 222 16 27 cML_ug_w6_stage4 rIL_ug_w6_stage4 750 26 119 6569699 299522005 = (7195732, 368705550) := by decide +kernel
private theorem ug_w6_stage4_6 : pluckerChunk 169 53 53 24 222 16 27 cML_ug_w6_stage4 rIL_ug_w6_stage4 750 26 93 7195732 368705550 = (7357959, 390588488) := by decide +kernel
private theorem ug_w6_stage4_7 : pluckerChunk 169 53 53 24 222 16 27 cML_ug_w6_stage4 rIL_ug_w6_stage4 750 26 67 7357959 390588488 = (7359167, 390781781) := by decide +kernel
private theorem ug_w6_stage4_8 : pluckerChunk 169 53 53 24 222 16 27 cML_ug_w6_stage4 rIL_ug_w6_stage4 750 26 41 7359167 390781781 = (7359167, 390781781) := by decide +kernel
private theorem ug_w6_stage4_9 : pluckerChunk 169 53 53 24 222 16 27 cML_ug_w6_stage4 rIL_ug_w6_stage4 750 26 15 7359167 390781781 = (7359167, 390781781) := by decide +kernel
private theorem ug_w6_stage4_10 : pluckerChunk 169 53 53 24 222 16 27 cML_ug_w6_stage4 rIL_ug_w6_stage4 750 15 0 7359167 390781781 = (7359167, 390781781) := by decide +kernel
private theorem ug_w6_stage4 : pluckerUGFast 169 53 53 24 222 16 = (7359167, 390781781) := by
  apply pluckerUGFast_of_chunk cMF_ug_w6_stage4 root_ug_w6_stage4 cm_ug_w6_stage4 rl_ug_w6_stage4
  rw [show 53 + 222 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage4_0]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage4_1]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage4_2]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage4_3]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage4_4]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage4_5]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage4_6]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage4_7]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage4_8]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, ug_w6_stage4_9]
  exact ug_w6_stage4_10
private def cML_other_w6_stage4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_other_w6_stage4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 587, 628, 669, 711]
private theorem cMF_other_w6_stage4 : cFastB 53 53 24 222 53 53 = 750 := by decide +kernel
private theorem root_other_w6_stage4 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem cm_other_w6_stage4 : buildCMid 53 53 24 222 (nmin (169 + 1) 53) 0 = cML_other_w6_stage4 := by decide +kernel
private theorem rl_other_w6_stage4 : buildRInf 26 750 200 1 = rIL_other_w6_stage4 := by decide +kernel
private theorem other_w6_stage4_0 : pluckerChunk 169 53 53 24 222 26 27 cML_other_w6_stage4 rIL_other_w6_stage4 750 26 249 0 0 = (228004, 6574504) := by decide +kernel
private theorem other_w6_stage4_1 : pluckerChunk 169 53 53 24 222 26 27 cML_other_w6_stage4 rIL_other_w6_stage4 750 26 223 228004 6574504 = (1529549, 47515610) := by decide +kernel
private theorem other_w6_stage4_2 : pluckerChunk 169 53 53 24 222 26 27 cML_other_w6_stage4 rIL_other_w6_stage4 750 26 197 1529549 47515610 = (3459509, 132832549) := by decide +kernel
private theorem other_w6_stage4_3 : pluckerChunk 169 53 53 24 222 26 27 cML_other_w6_stage4 rIL_other_w6_stage4 750 26 171 3459509 132832549 = (4885063, 232775392) := by decide +kernel
private theorem other_w6_stage4_4 : pluckerChunk 169 53 53 24 222 26 27 cML_other_w6_stage4 rIL_other_w6_stage4 750 26 145 4885063 232775392 = (5803617, 320910543) := by decide +kernel
private theorem other_w6_stage4_5 : pluckerChunk 169 53 53 24 222 26 27 cML_other_w6_stage4 rIL_other_w6_stage4 750 26 119 5803617 320910543 = (6216956, 371091490) := by decide +kernel
private theorem other_w6_stage4_6 : pluckerChunk 169 53 53 24 222 26 27 cML_other_w6_stage4 rIL_other_w6_stage4 750 26 93 6216956 371091490 = (6260798, 377448393) := by decide +kernel
private theorem other_w6_stage4_7 : pluckerChunk 169 53 53 24 222 26 27 cML_other_w6_stage4 rIL_other_w6_stage4 750 26 67 6260798 377448393 = (6260798, 377448393) := by decide +kernel
private theorem other_w6_stage4_8 : pluckerChunk 169 53 53 24 222 26 27 cML_other_w6_stage4 rIL_other_w6_stage4 750 26 41 6260798 377448393 = (6260798, 377448393) := by decide +kernel
private theorem other_w6_stage4_9 : pluckerChunk 169 53 53 24 222 26 27 cML_other_w6_stage4 rIL_other_w6_stage4 750 26 15 6260798 377448393 = (6260798, 377448393) := by decide +kernel
private theorem other_w6_stage4_10 : pluckerChunk 169 53 53 24 222 26 27 cML_other_w6_stage4 rIL_other_w6_stage4 750 15 0 6260798 377448393 = (6260798, 377448393) := by decide +kernel
private theorem other_w6_stage4 : pluckerUGFast 169 53 53 24 222 26 = (6260798, 377448393) := by
  apply pluckerUGFast_of_chunk cMF_other_w6_stage4 root_other_w6_stage4 cm_other_w6_stage4 rl_other_w6_stage4
  rw [show 53 + 222 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage4_0]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage4_1]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage4_2]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage4_3]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage4_4]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage4_5]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage4_6]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage4_7]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage4_8]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, other_w6_stage4_9]
  exact other_w6_stage4_10
theorem w6_stage4 : skewCheck 1481 1760 25000 26 ⟨124,169,53,53,24,16,186⟩ = true :=
  skewCheck_of_vals stats_w6_stage4 rank_w6_stage4 other_w6_stage4 ug_w6_stage4 (by decide +kernel)

theorem w6_window_dimensions : windowCheck win704006 = true :=
  windowCheck_of_rows (W := win704006) (by decide) (by decide) (by decide) r0 r0 r0 r0 r0 r0 r6 r7 r8 r9 r10 r10

#print axioms w6_window_dimensions

end Koala7000.MiddleBanks
