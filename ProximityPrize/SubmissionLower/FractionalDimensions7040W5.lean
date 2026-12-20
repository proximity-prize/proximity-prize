import ProximityPrize.SubmissionLower.FractionalDimensions7040W4
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704005 : WindowCert :=
  { lo := 1181, hi := 1480
    ones := ![
    ⟨197,268,86,86,40,5,226550⟩,
    ⟨197,268,86,86,40,5,226550⟩,
    ⟨197,268,86,86,40,5,226550⟩,
    ⟨197,268,86,86,40,5,226550⟩,
    ⟨197,268,86,86,40,5,226550⟩,
    ⟨197,268,86,86,40,5,226550⟩,
    ⟨211,286,94,94,43,6,5478⟩,
    ⟨241,327,106,106,50,11,477357⟩,
    ⟨255,346,113,113,54,13,53495⟩,
    ⟨203,276,91,91,42,1,790⟩]
    h0 := ⟨89,121,38,38,18,3,127⟩
    h1 := ⟨89,121,38,38,18,3,127⟩
    mI := 0
    skI := ⟨92,204,65,65,31,476,2⟩
    mT := 0
    skT := ⟨92,202,69,69,32,300,2⟩
    mU := 0
    skU := ⟨92,202,69,69,32,300,2⟩
  }

private theorem stats_r0 : triStatsFast 268 86 86 40 = (435502, 67408387, 24217798) := by decide +kernel
private theorem rank_r0_0 : triRankChunk 197 86 86 40 70 199 0 = 727013 := by decide +kernel
private theorem rank_r0_1 : triRankChunk 197 86 86 40 70 129 727013 = 6070679 := by decide +kernel
private theorem rank_r0_2 : triRankChunk 197 86 86 40 70 59 6070679 = 19553267 := by decide +kernel
private theorem rank_r0_3 : triRankChunk 197 86 86 40 59 0 19553267 = 24862830 := by decide +kernel
private theorem rank_r0 : triRankFastB 197 268 86 86 40 = 24862830 := by
  apply triRankFastB_of_chunk
  rw [show 268 + 1 = 70 + 199 by decide, triRankChunk_add, Nat.zero_add, rank_r0_0]
  rw [show 199 = 70 + 129 by decide, triRankChunk_add, Nat.zero_add, rank_r0_1]
  rw [show 129 = 70 + 59 by decide, triRankChunk_add, Nat.zero_add, rank_r0_2]
  exact rank_r0_3
private def cML_ug_r0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1066, 1107, 1147, 1186, 1224, 1261, 1297, 1332, 1366, 1399, 1431, 1462, 1492, 1521, 1549, 1576, 1602, 1627, 1651, 1674, 1696, 1717, 1737, 1756, 1774, 1791, 1807, 1822, 1836, 1849, 1861, 1872, 1882, 1891, 1899, 1906, 1912, 1917, 1921, 1924, 1926]
private def rIL_ug_r0 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677, 1719, 1761, 1804, 1847, 1891]
private theorem cMF_ug_r0 : cFastB 86 86 40 354 86 86 = 1927 := by decide +kernel
private theorem root_ug_r0 : Nat.sqrt 1927 = 43 := by decide +kernel
private theorem cm_ug_r0 : buildCMid 86 86 40 354 (nmin (268 + 1) 86) 0 = cML_ug_r0 := by decide +kernel
private theorem rl_ug_r0 : buildRInf 5 1927 200 1 = rIL_ug_r0 := by decide +kernel
private theorem ug_r0_0 : pluckerChunk 268 86 86 40 354 5 43 cML_ug_r0 rIL_ug_r0 1927 26 414 0 0 = (435484, 3407620) := by decide +kernel
private theorem ug_r0_1 : pluckerChunk 268 86 86 40 354 5 43 cML_ug_r0 rIL_ug_r0 1927 26 388 435484 3407620 = (3060288, 30651531) := by decide +kernel
private theorem ug_r0_2 : pluckerChunk 268 86 86 40 354 5 43 cML_ug_r0 rIL_ug_r0 1927 26 362 3060288 30651531 = (9546329, 116856059) := by decide +kernel
private theorem ug_r0_3 : pluckerChunk 268 86 86 40 354 5 43 cML_ug_r0 rIL_ug_r0 1927 26 336 9546329 116856059 = (19675581, 305300427) := by decide +kernel
private theorem ug_r0_4 : pluckerChunk 268 86 86 40 354 5 43 cML_ug_r0 rIL_ug_r0 1927 26 310 19675581 305300427 = (29281223, 633832043) := by decide +kernel
private theorem ug_r0_5 : pluckerChunk 268 86 86 40 354 5 43 cML_ug_r0 rIL_ug_r0 1927 26 284 29281223 633832043 = (37749683, 1112515199) := by decide +kernel
private theorem ug_r0_6 : pluckerChunk 268 86 86 40 354 5 43 cML_ug_r0 rIL_ug_r0 1927 26 258 37749683 1112515199 = (44933495, 1701585209) := by decide +kernel
private theorem ug_r0_7 : pluckerChunk 268 86 86 40 354 5 43 cML_ug_r0 rIL_ug_r0 1927 26 232 44933495 1701585209 = (50814656, 2335945078) := by decide +kernel
private theorem ug_r0_8 : pluckerChunk 268 86 86 40 354 5 43 cML_ug_r0 rIL_ug_r0 1927 26 206 50814656 2335945078 = (55393165, 2947857015) := by decide +kernel
private theorem ug_r0_9 : pluckerChunk 268 86 86 40 354 5 43 cML_ug_r0 rIL_ug_r0 1927 26 180 55393165 2947857015 = (58669022, 3469583116) := by decide +kernel
private theorem ug_r0_10 : pluckerChunk 268 86 86 40 354 5 43 cML_ug_r0 rIL_ug_r0 1927 26 154 58669022 3469583116 = (60655841, 3836086542) := by decide +kernel
private theorem ug_r0_11 : pluckerChunk 268 86 86 40 354 5 43 cML_ug_r0 rIL_ug_r0 1927 26 128 60655841 3836086542 = (61524085, 4017845731) := by decide +kernel
private theorem ug_r0_12 : pluckerChunk 268 86 86 40 354 5 43 cML_ug_r0 rIL_ug_r0 1927 26 102 61524085 4017845731 = (61686585, 4055894421) := by decide +kernel
private theorem ug_r0_13 : pluckerChunk 268 86 86 40 354 5 43 cML_ug_r0 rIL_ug_r0 1927 26 76 61686585 4055894421 = (61686737, 4055934409) := by decide +kernel
private theorem ug_r0_14 : pluckerChunk 268 86 86 40 354 5 43 cML_ug_r0 rIL_ug_r0 1927 26 50 61686737 4055934409 = (61686737, 4055934409) := by decide +kernel
private theorem ug_r0_15 : pluckerChunk 268 86 86 40 354 5 43 cML_ug_r0 rIL_ug_r0 1927 26 24 61686737 4055934409 = (61686737, 4055934409) := by decide +kernel
private theorem ug_r0_16 : pluckerChunk 268 86 86 40 354 5 43 cML_ug_r0 rIL_ug_r0 1927 24 0 61686737 4055934409 = (61686737, 4055934409) := by decide +kernel
private theorem ug_r0 : pluckerUGFast 268 86 86 40 354 5 = (61686737, 4055934409) := by
  apply pluckerUGFast_of_chunk cMF_ug_r0 root_ug_r0 cm_ug_r0 rl_ug_r0
  rw [show 86 + 354 = 26 + 414 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_0]
  rw [show 414 = 26 + 388 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_1]
  rw [show 388 = 26 + 362 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_2]
  rw [show 362 = 26 + 336 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_3]
  rw [show 336 = 26 + 310 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_4]
  rw [show 310 = 26 + 284 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_5]
  rw [show 284 = 26 + 258 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_6]
  rw [show 258 = 26 + 232 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_7]
  rw [show 232 = 26 + 206 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_8]
  rw [show 206 = 26 + 180 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_9]
  rw [show 180 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_10]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_11]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_12]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_13]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_14]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_15]
  exact ug_r0_16
private theorem r0 : rowCheck 1181 1480 1 ⟨197,268,86,86,40,5,226550⟩ = true :=
  rowCheck_of_vals stats_r0 rank_r0 ug_r0 (by decide +kernel)

private theorem stats_r6 : triStatsFast 286 94 94 43 = (549120, 90986324, 33324808) := by decide +kernel
private theorem rank_r6_0 : triRankChunk 211 94 94 43 70 217 0 = 876964 := by decide +kernel
private theorem rank_r6_1 : triRankChunk 211 94 94 43 70 147 876964 = 6937364 := by decide +kernel
private theorem rank_r6_2 : triRankChunk 211 94 94 43 70 77 6937364 = 22760899 := by decide +kernel
private theorem rank_r6_3 : triRankChunk 211 94 94 43 70 7 22760899 = 33573359 := by decide +kernel
private theorem rank_r6_4 : triRankChunk 211 94 94 43 7 0 33573359 = 33590705 := by decide +kernel
private theorem rank_r6 : triRankFastB 211 286 94 94 43 = 33590705 := by
  apply triRankFastB_of_chunk
  rw [show 286 + 1 = 70 + 217 by decide, triRankChunk_add, Nat.zero_add, rank_r6_0]
  rw [show 217 = 70 + 147 by decide, triRankChunk_add, Nat.zero_add, rank_r6_1]
  rw [show 147 = 70 + 77 by decide, triRankChunk_add, Nat.zero_add, rank_r6_2]
  rw [show 77 = 70 + 7 by decide, triRankChunk_add, Nat.zero_add, rank_r6_3]
  exact rank_r6_4
private def cML_ug_r6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1034, 1078, 1122, 1166, 1210, 1254, 1298, 1342, 1385, 1427, 1468, 1508, 1547, 1585, 1622, 1658, 1693, 1727, 1760, 1792, 1823, 1853, 1882, 1910, 1937, 1963, 1988, 2012, 2035, 2057, 2078, 2098, 2117, 2135, 2152, 2168, 2183, 2197, 2210, 2222, 2233, 2243, 2252, 2260, 2267, 2273, 2278, 2282, 2285, 2287]
private def rIL_ug_r6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873, 1917, 1962, 2007, 2053, 2099, 2146, 2193, 2241]
private theorem cMF_ug_r6 : cFastB 94 94 43 380 94 94 = 2288 := by decide +kernel
private theorem root_ug_r6 : Nat.sqrt 2288 = 47 := by decide +kernel
private theorem cm_ug_r6 : buildCMid 94 94 43 380 (nmin (286 + 1) 94) 0 = cML_ug_r6 := by decide +kernel
private theorem rl_ug_r6 : buildRInf 6 2288 200 1 = rIL_ug_r6 := by decide +kernel
private theorem ug_r6_0 : pluckerChunk 286 94 94 43 380 6 47 cML_ug_r6 rIL_ug_r6 2288 26 448 0 0 = (464877, 4102167) := by decide +kernel
private theorem ug_r6_1 : pluckerChunk 286 94 94 43 380 6 47 cML_ug_r6 rIL_ug_r6 2288 26 422 464877 4102167 = (3277089, 36090051) := by decide +kernel
private theorem ug_r6_2 : pluckerChunk 286 94 94 43 380 6 47 cML_ug_r6 rIL_ug_r6 2288 26 396 3277089 36090051 = (10257949, 135747815) := by decide +kernel
private theorem ug_r6_3 : pluckerChunk 286 94 94 43 380 6 47 cML_ug_r6 rIL_ug_r6 2288 26 370 10257949 135747815 = (22287005, 352759643) := by decide +kernel
private theorem ug_r6_4 : pluckerChunk 286 94 94 43 380 6 47 cML_ug_r6 rIL_ug_r6 2288 26 344 22287005 352759643 = (34752732, 733830421) := by decide +kernel
private theorem ug_r6_5 : pluckerChunk 286 94 94 43 380 6 47 cML_ug_r6 rIL_ug_r6 2288 26 318 34752732 733830421 = (45989575, 1304864789) := by decide +kernel
private theorem ug_r6_6 : pluckerChunk 286 94 94 43 380 6 47 cML_ug_r6 rIL_ug_r6 2288 26 292 45989575 1304864789 = (55751532, 2040530961) := by decide +kernel
private theorem ug_r6_7 : pluckerChunk 286 94 94 43 380 6 47 cML_ug_r6 rIL_ug_r6 2288 26 266 55751532 2040530961 = (63968910, 2872225669) := by decide +kernel
private theorem ug_r6_8 : pluckerChunk 286 94 94 43 380 6 47 cML_ug_r6 rIL_ug_r6 2288 26 240 63968910 2872225669 = (70639600, 3719805025) := by decide +kernel
private theorem ug_r6_9 : pluckerChunk 286 94 94 43 380 6 47 cML_ug_r6 rIL_ug_r6 2288 26 214 70639600 3719805025 = (75763602, 4502841253) := by decide +kernel
private theorem ug_r6_10 : pluckerChunk 286 94 94 43 380 6 47 cML_ug_r6 rIL_ug_r6 2288 26 188 75763602 4502841253 = (79340997, 5140922210) := by decide +kernel
private theorem ug_r6_11 : pluckerChunk 286 94 94 43 380 6 47 cML_ug_r6 rIL_ug_r6 2288 26 162 79340997 5140922210 = (81419528, 5563952424) := by decide +kernel
private theorem ug_r6_12 : pluckerChunk 286 94 94 43 380 6 47 cML_ug_r6 rIL_ug_r6 2288 26 136 81419528 5563952424 = (82269936, 5758405655) := by decide +kernel
private theorem ug_r6_13 : pluckerChunk 286 94 94 43 380 6 47 cML_ug_r6 rIL_ug_r6 2288 26 110 82269936 5758405655 = (82401925, 5791913458) := by decide +kernel
private theorem ug_r6_14 : pluckerChunk 286 94 94 43 380 6 47 cML_ug_r6 rIL_ug_r6 2288 26 84 82401925 5791913458 = (82401925, 5791913458) := by decide +kernel
private theorem ug_r6_15 : pluckerChunk 286 94 94 43 380 6 47 cML_ug_r6 rIL_ug_r6 2288 26 58 82401925 5791913458 = (82401925, 5791913458) := by decide +kernel
private theorem ug_r6_16 : pluckerChunk 286 94 94 43 380 6 47 cML_ug_r6 rIL_ug_r6 2288 26 32 82401925 5791913458 = (82401925, 5791913458) := by decide +kernel
private theorem ug_r6_17 : pluckerChunk 286 94 94 43 380 6 47 cML_ug_r6 rIL_ug_r6 2288 26 6 82401925 5791913458 = (82401925, 5791913458) := by decide +kernel
private theorem ug_r6_18 : pluckerChunk 286 94 94 43 380 6 47 cML_ug_r6 rIL_ug_r6 2288 6 0 82401925 5791913458 = (82401925, 5791913458) := by decide +kernel
private theorem ug_r6 : pluckerUGFast 286 94 94 43 380 6 = (82401925, 5791913458) := by
  apply pluckerUGFast_of_chunk cMF_ug_r6 root_ug_r6 cm_ug_r6 rl_ug_r6
  rw [show 94 + 380 = 26 + 448 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_0]
  rw [show 448 = 26 + 422 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_1]
  rw [show 422 = 26 + 396 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_2]
  rw [show 396 = 26 + 370 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_3]
  rw [show 370 = 26 + 344 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_4]
  rw [show 344 = 26 + 318 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_5]
  rw [show 318 = 26 + 292 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_6]
  rw [show 292 = 26 + 266 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_7]
  rw [show 266 = 26 + 240 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_8]
  rw [show 240 = 26 + 214 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_9]
  rw [show 214 = 26 + 188 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_10]
  rw [show 188 = 26 + 162 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_11]
  rw [show 162 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_12]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_13]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_14]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_15]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_16]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_17]
  exact ug_r6_18
private theorem r6 : rowCheck 1181 1480 1 ⟨211,286,94,94,43,6,5478⟩ = true :=
  rowCheck_of_vals stats_r6 rank_r6 ug_r6 (by decide +kernel)

private theorem stats_r7 : triStatsFast 327 106 106 50 = (799425, 151182411, 54860972) := by decide +kernel
private theorem rank_r7_0 : triRankChunk 241 106 106 50 70 258 0 = 939659 := by decide +kernel
private theorem rank_r7_1 : triRankChunk 241 106 106 50 70 188 939659 = 7564233 := by decide +kernel
private theorem rank_r7_2 : triRankChunk 241 106 106 50 70 118 7564233 = 25695362 := by decide +kernel
private theorem rank_r7_3 : triRankChunk 241 106 106 50 70 48 25695362 = 51847981 := by decide +kernel
private theorem rank_r7_4 : triRankChunk 241 106 106 50 48 0 51847981 = 55880681 := by decide +kernel
private theorem rank_r7 : triRankFastB 241 327 106 106 50 = 55880681 := by
  apply triRankFastB_of_chunk
  rw [show 327 + 1 = 70 + 258 by decide, triRankChunk_add, Nat.zero_add, rank_r7_0]
  rw [show 258 = 70 + 188 by decide, triRankChunk_add, Nat.zero_add, rank_r7_1]
  rw [show 188 = 70 + 118 by decide, triRankChunk_add, Nat.zero_add, rank_r7_2]
  rw [show 118 = 70 + 48 by decide, triRankChunk_add, Nat.zero_add, rank_r7_3]
  exact rank_r7_4
private def cML_ug_r7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1377, 1428, 1479, 1530, 1581, 1632, 1682, 1731, 1779, 1826, 1872, 1917, 1961, 2004, 2046, 2087, 2127, 2166, 2204, 2241, 2277, 2312, 2346, 2379, 2411, 2442, 2472, 2501, 2529, 2556, 2582, 2607, 2631, 2654, 2676, 2697, 2717, 2736, 2754, 2771, 2787, 2802, 2816, 2829, 2841, 2852, 2862, 2871, 2879, 2886, 2892, 2897, 2901, 2904, 2906]
private def rIL_ug_r7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763, 794, 826, 858, 891, 924, 958, 992, 1027, 1062, 1098, 1134, 1171, 1208, 1246, 1284, 1323, 1362, 1402, 1442, 1483, 1524, 1566, 1608, 1651, 1694, 1738, 1782, 1827, 1872, 1918, 1964, 2011, 2058, 2106, 2154, 2203, 2252, 2302, 2352, 2403, 2454, 2506, 2558, 2611, 2664, 2718, 2772, 2827, 2882]
private theorem cMF_ug_r7 : cFastB 106 106 50 433 106 106 = 2907 := by decide +kernel
private theorem root_ug_r7 : Nat.sqrt 2907 = 53 := by decide +kernel
private theorem cm_ug_r7 : buildCMid 106 106 50 433 (nmin (327 + 1) 106) 0 = cML_ug_r7 := by decide +kernel
private theorem rl_ug_r7 : buildRInf 11 2907 200 1 = rIL_ug_r7 := by decide +kernel
private theorem ug_r7_0 : pluckerChunk 327 106 106 50 433 11 53 cML_ug_r7 rIL_ug_r7 2907 26 513 0 0 = (527121, 7286376) := by decide +kernel
private theorem ug_r7_1 : pluckerChunk 327 106 106 50 433 11 53 cML_ug_r7 rIL_ug_r7 2907 26 487 527121 7286376 = (3736197, 59807292) := by decide +kernel
private theorem ug_r7_2 : pluckerChunk 327 106 106 50 433 11 53 cML_ug_r7 rIL_ug_r7 2907 26 461 3736197 59807292 = (11764909, 214362676) := by decide +kernel
private theorem ug_r7_3 : pluckerChunk 327 106 106 50 433 11 53 cML_ug_r7 rIL_ug_r7 2907 26 435 11764909 214362676 = (26331213, 538740250) := by decide +kernel
private theorem ug_r7_4 : pluckerChunk 327 106 106 50 433 11 53 cML_ug_r7 rIL_ug_r7 2907 26 409 26331213 538740250 = (44808269, 1100762346) := by decide +kernel
private theorem ug_r7_5 : pluckerChunk 327 106 106 50 433 11 53 cML_ug_r7 rIL_ug_r7 2907 26 383 44808269 1100762346 = (61857676, 1943076365) := by decide +kernel
private theorem ug_r7_6 : pluckerChunk 327 106 106 50 433 11 53 cML_ug_r7 rIL_ug_r7 2907 26 357 61857676 1943076365 = (77111910, 3054846406) := by decide +kernel
private theorem ug_r7_7 : pluckerChunk 327 106 106 50 433 11 53 cML_ug_r7 rIL_ug_r7 2907 26 331 77111910 3054846406 = (90418671, 4366248368) := by decide +kernel
private theorem ug_r7_8 : pluckerChunk 327 106 106 50 433 11 53 cML_ug_r7 rIL_ug_r7 2907 26 305 90418671 4366248368 = (101760300, 5778097170) := by decide +kernel
private theorem ug_r7_9 : pluckerChunk 327 106 106 50 433 11 53 cML_ug_r7 rIL_ug_r7 2907 26 279 101760300 5778097170 = (111136797, 7188205948) := by decide +kernel
private theorem ug_r7_10 : pluckerChunk 327 106 106 50 433 11 53 cML_ug_r7 rIL_ug_r7 2907 26 253 111136797 7188205948 = (118548162, 8494387838) := by decide +kernel
private theorem ug_r7_11 : pluckerChunk 327 106 106 50 433 11 53 cML_ug_r7 rIL_ug_r7 2907 26 227 118548162 8494387838 = (123994395, 9594455976) := by decide +kernel
private theorem ug_r7_12 : pluckerChunk 327 106 106 50 433 11 53 cML_ug_r7 rIL_ug_r7 2907 26 201 123994395 9594455976 = (127489642, 10389613181) := by decide +kernel
private theorem ug_r7_13 : pluckerChunk 327 106 106 50 433 11 53 cML_ug_r7 rIL_ug_r7 2907 26 175 127489642 10389613181 = (129249426, 10834706820) := by decide +kernel
private theorem ug_r7_14 : pluckerChunk 327 106 106 50 433 11 53 cML_ug_r7 rIL_ug_r7 2907 26 149 129249426 10834706820 = (129781087, 10983060833) := by decide +kernel
private theorem ug_r7_15 : pluckerChunk 327 106 106 50 433 11 53 cML_ug_r7 rIL_ug_r7 2907 26 123 129781087 10983060833 = (129808156, 10991331901) := by decide +kernel
private theorem ug_r7_16 : pluckerChunk 327 106 106 50 433 11 53 cML_ug_r7 rIL_ug_r7 2907 26 97 129808156 10991331901 = (129808156, 10991331901) := by decide +kernel
private theorem ug_r7_17 : pluckerChunk 327 106 106 50 433 11 53 cML_ug_r7 rIL_ug_r7 2907 26 71 129808156 10991331901 = (129808156, 10991331901) := by decide +kernel
private theorem ug_r7_18 : pluckerChunk 327 106 106 50 433 11 53 cML_ug_r7 rIL_ug_r7 2907 26 45 129808156 10991331901 = (129808156, 10991331901) := by decide +kernel
private theorem ug_r7_19 : pluckerChunk 327 106 106 50 433 11 53 cML_ug_r7 rIL_ug_r7 2907 26 19 129808156 10991331901 = (129808156, 10991331901) := by decide +kernel
private theorem ug_r7_20 : pluckerChunk 327 106 106 50 433 11 53 cML_ug_r7 rIL_ug_r7 2907 19 0 129808156 10991331901 = (129808156, 10991331901) := by decide +kernel
private theorem ug_r7 : pluckerUGFast 327 106 106 50 433 11 = (129808156, 10991331901) := by
  apply pluckerUGFast_of_chunk cMF_ug_r7 root_ug_r7 cm_ug_r7 rl_ug_r7
  rw [show 106 + 433 = 26 + 513 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_0]
  rw [show 513 = 26 + 487 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_1]
  rw [show 487 = 26 + 461 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_2]
  rw [show 461 = 26 + 435 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_3]
  rw [show 435 = 26 + 409 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_4]
  rw [show 409 = 26 + 383 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_5]
  rw [show 383 = 26 + 357 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_6]
  rw [show 357 = 26 + 331 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_7]
  rw [show 331 = 26 + 305 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_8]
  rw [show 305 = 26 + 279 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_9]
  rw [show 279 = 26 + 253 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_10]
  rw [show 253 = 26 + 227 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_11]
  rw [show 227 = 26 + 201 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_12]
  rw [show 201 = 26 + 175 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_13]
  rw [show 175 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_14]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_15]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_16]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_17]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_18]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_19]
  exact ug_r7_20
private theorem r7 : rowCheck 1181 1480 1 ⟨241,327,106,106,50,11,477357⟩ = true :=
  rowCheck_of_vals stats_r7 rank_r7 ug_r7 (by decide +kernel)

private theorem stats_r8 : triStatsFast 346 113 113 54 = (958650, 192017650, 70173290) := by decide +kernel
private theorem rank_r8_0 : triRankChunk 255 113 113 54 70 277 0 = 1031445 := by decide +kernel
private theorem rank_r8_1 : triRankChunk 255 113 113 54 70 207 1031445 = 8149123 := by decide +kernel
private theorem rank_r8_2 : triRankChunk 255 113 113 54 70 137 8149123 = 27708664 := by decide +kernel
private theorem rank_r8_3 : triRankChunk 255 113 113 54 70 67 27708664 = 60110096 := by decide +kernel
private theorem rank_r8_4 : triRankChunk 255 113 113 54 67 0 60110096 = 70791264 := by decide +kernel
private theorem rank_r8 : triRankFastB 255 346 113 113 54 = 70791264 := by
  apply triRankFastB_of_chunk
  rw [show 346 + 1 = 70 + 277 by decide, triRankChunk_add, Nat.zero_add, rank_r8_0]
  rw [show 277 = 70 + 207 by decide, triRankChunk_add, Nat.zero_add, rank_r8_1]
  rw [show 207 = 70 + 137 by decide, triRankChunk_add, Nat.zero_add, rank_r8_2]
  rw [show 137 = 70 + 67 by decide, triRankChunk_add, Nat.zero_add, rank_r8_3]
  exact rank_r8_4
private def cML_ug_r8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1595, 1650, 1705, 1760, 1815, 1869, 1922, 1974, 2025, 2075, 2124, 2172, 2219, 2265, 2310, 2354, 2397, 2439, 2480, 2520, 2559, 2597, 2634, 2670, 2705, 2739, 2772, 2804, 2835, 2865, 2894, 2922, 2949, 2975, 3000, 3024, 3047, 3069, 3090, 3110, 3129, 3147, 3164, 3180, 3195, 3209, 3222, 3234, 3245, 3255, 3264, 3272, 3279, 3285, 3290, 3294, 3297, 3299]
private def rIL_ug_r8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539, 568, 597, 627, 657, 688, 719, 751, 783, 816, 849, 883, 917, 952, 987, 1023, 1059, 1096, 1133, 1171, 1209, 1248, 1287, 1327, 1367, 1408, 1449, 1491, 1533, 1576, 1619, 1663, 1707, 1752, 1797, 1843, 1889, 1936, 1983, 2031, 2079, 2128, 2177, 2227, 2277, 2328, 2379, 2431, 2483, 2536, 2589, 2643, 2697, 2752, 2807, 2863, 2919, 2976, 3033, 3091, 3149, 3208, 3267]
private theorem cMF_ug_r8 : cFastB 113 113 54 459 113 113 = 3300 := by decide +kernel
private theorem root_ug_r8 : Nat.sqrt 3300 = 57 := by decide +kernel
private theorem cm_ug_r8 : buildCMid 113 113 54 459 (nmin (346 + 1) 113) 0 = cML_ug_r8 := by decide +kernel
private theorem rl_ug_r8 : buildRInf 13 3300 200 1 = rIL_ug_r8 := by decide +kernel
private theorem ug_r8_0 : pluckerChunk 346 113 113 54 459 13 57 cML_ug_r8 rIL_ug_r8 3300 26 546 0 0 = (556514, 8805432) := by decide +kernel
private theorem ug_r8_1 : pluckerChunk 346 113 113 54 459 13 57 cML_ug_r8 rIL_ug_r8 3300 26 520 556514 8805432 = (3952998, 71175525) := by decide +kernel
private theorem ug_r8_2 : pluckerChunk 346 113 113 54 459 13 57 cML_ug_r8 rIL_ug_r8 3300 26 494 3952998 71175525 = (12476529, 252219261) := by decide +kernel
private theorem ug_r8_3 : pluckerChunk 346 113 113 54 459 13 57 cML_ug_r8 rIL_ug_r8 3300 26 468 12476529 252219261 = (27995289, 628491225) := by decide +kernel
private theorem ug_r8_4 : pluckerChunk 346 113 113 54 459 13 57 cML_ug_r8 rIL_ug_r8 3300 26 442 27995289 628491225 = (49816108, 1280127449) := by decide +kernel
private theorem ug_r8_5 : pluckerChunk 346 113 113 54 459 13 57 cML_ug_r8 rIL_ug_r8 3300 26 416 49816108 1280127449 = (70720583, 2262213437) := by decide +kernel
private theorem ug_r8_6 : pluckerChunk 346 113 113 54 459 13 57 cML_ug_r8 rIL_ug_r8 3300 26 390 70720583 2262213437 = (89668014, 3578925425) := by decide +kernel
private theorem ug_r8_7 : pluckerChunk 346 113 113 54 459 13 57 cML_ug_r8 rIL_ug_r8 3300 26 364 89668014 3578925425 = (106436000, 5167852419) := by decide +kernel
private theorem ug_r8_8 : pluckerChunk 346 113 113 54 459 13 57 cML_ug_r8 rIL_ug_r8 3300 26 338 106436000 5167852419 = (120973666, 6922617015) := by decide +kernel
private theorem ug_r8_9 : pluckerChunk 346 113 113 54 459 13 57 cML_ug_r8 rIL_ug_r8 3300 26 312 120973666 6922617015 = (133280532, 8727292043) := by decide +kernel
private theorem ug_r8_10 : pluckerChunk 346 113 113 54 459 13 57 cML_ug_r8 rIL_ug_r8 3300 26 286 133280532 8727292043 = (143356598, 10465875903) := by decide +kernel
private theorem ug_r8_11 : pluckerChunk 346 113 113 54 459 13 57 cML_ug_r8 rIL_ug_r8 3300 26 260 143356598 10465875903 = (151201864, 12022366995) := by decide +kernel
private theorem ug_r8_12 : pluckerChunk 346 113 113 54 459 13 57 cML_ug_r8 rIL_ug_r8 3300 26 234 151201864 12022366995 = (156816369, 13280772980) := by decide +kernel
private theorem ug_r8_13 : pluckerChunk 346 113 113 54 459 13 57 cML_ug_r8 rIL_ug_r8 3300 26 208 156816369 13280772980 = (160253840, 14139041955) := by decide +kernel
private theorem ug_r8_14 : pluckerChunk 346 113 113 54 459 13 57 cML_ug_r8 rIL_ug_r8 3300 26 182 160253840 14139041955 = (161863617, 14582359960) := by decide +kernel
private theorem ug_r8_15 : pluckerChunk 346 113 113 54 459 13 57 cML_ug_r8 rIL_ug_r8 3300 26 156 161863617 14582359960 = (162269438, 14704960055) := by decide +kernel
private theorem ug_r8_16 : pluckerChunk 346 113 113 54 459 13 57 cML_ug_r8 rIL_ug_r8 3300 26 130 162269438 14704960055 = (162277923, 14707761170) := by decide +kernel
private theorem ug_r8_17 : pluckerChunk 346 113 113 54 459 13 57 cML_ug_r8 rIL_ug_r8 3300 26 104 162277923 14707761170 = (162277923, 14707761170) := by decide +kernel
private theorem ug_r8_18 : pluckerChunk 346 113 113 54 459 13 57 cML_ug_r8 rIL_ug_r8 3300 26 78 162277923 14707761170 = (162277923, 14707761170) := by decide +kernel
private theorem ug_r8_19 : pluckerChunk 346 113 113 54 459 13 57 cML_ug_r8 rIL_ug_r8 3300 26 52 162277923 14707761170 = (162277923, 14707761170) := by decide +kernel
private theorem ug_r8_20 : pluckerChunk 346 113 113 54 459 13 57 cML_ug_r8 rIL_ug_r8 3300 26 26 162277923 14707761170 = (162277923, 14707761170) := by decide +kernel
private theorem ug_r8_21 : pluckerChunk 346 113 113 54 459 13 57 cML_ug_r8 rIL_ug_r8 3300 26 0 162277923 14707761170 = (162277923, 14707761170) := by decide +kernel
private theorem ug_r8 : pluckerUGFast 346 113 113 54 459 13 = (162277923, 14707761170) := by
  apply pluckerUGFast_of_chunk cMF_ug_r8 root_ug_r8 cm_ug_r8 rl_ug_r8
  rw [show 113 + 459 = 26 + 546 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_0]
  rw [show 546 = 26 + 520 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_1]
  rw [show 520 = 26 + 494 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_2]
  rw [show 494 = 26 + 468 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_3]
  rw [show 468 = 26 + 442 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_4]
  rw [show 442 = 26 + 416 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_5]
  rw [show 416 = 26 + 390 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_6]
  rw [show 390 = 26 + 364 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_7]
  rw [show 364 = 26 + 338 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_8]
  rw [show 338 = 26 + 312 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_9]
  rw [show 312 = 26 + 286 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_10]
  rw [show 286 = 26 + 260 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_11]
  rw [show 260 = 26 + 234 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_12]
  rw [show 234 = 26 + 208 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_13]
  rw [show 208 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_14]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_15]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_16]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_17]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_18]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_19]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_20]
  exact ug_r8_21
private theorem r8 : rowCheck 1181 1480 1 ⟨255,346,113,113,54,13,53495⟩ = true :=
  rowCheck_of_vals stats_r8 rank_r8 ug_r8 (by decide +kernel)

private theorem stats_r9 : triStatsFast 276 91 91 42 = (497725, 79619875, 29253889) := by decide +kernel
private theorem rank_r9_0 : triRankChunk 203 91 91 42 70 207 0 = 836055 := by decide +kernel
private theorem rank_r9_1 : triRankChunk 203 91 91 42 70 137 836055 = 6680019 := by decide +kernel
private theorem rank_r9_2 : triRankChunk 203 91 91 42 70 67 6680019 = 21623905 := by decide +kernel
private theorem rank_r9_3 : triRankChunk 203 91 91 42 67 0 21623905 = 29158605 := by decide +kernel
private theorem rank_r9 : triRankFastB 203 276 91 91 42 = 29158605 := by
  apply triRankFastB_of_chunk
  rw [show 276 + 1 = 70 + 207 by decide, triRankChunk_add, Nat.zero_add, rank_r9_0]
  rw [show 207 = 70 + 137 by decide, triRankChunk_add, Nat.zero_add, rank_r9_1]
  rw [show 137 = 70 + 67 by decide, triRankChunk_add, Nat.zero_add, rank_r9_2]
  exact rank_r9_3
private def cML_ug_r9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 989, 1032, 1075, 1118, 1161, 1204, 1247, 1289, 1330, 1370, 1409, 1447, 1484, 1520, 1555, 1589, 1622, 1654, 1685, 1715, 1744, 1772, 1799, 1825, 1850, 1874, 1897, 1919, 1940, 1960, 1979, 1997, 2014, 2030, 2045, 2059, 2072, 2084, 2095, 2105, 2114, 2122, 2129, 2135, 2140, 2144, 2147, 2149]
private def rIL_ug_r9 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269, 286, 303, 321, 339, 358, 377, 397, 417, 438, 459, 481, 503, 526, 549, 573, 597, 622, 647, 673, 699, 726, 753, 781, 809, 838, 867, 897, 927, 958, 989, 1021, 1053, 1086, 1119, 1153, 1187, 1222, 1257, 1293, 1329, 1366, 1403, 1441, 1479, 1518, 1557, 1597, 1637, 1678, 1719, 1761, 1803, 1846, 1889, 1933, 1977, 2022, 2067, 2113]
private theorem cMF_ug_r9 : cFastB 91 91 42 367 91 91 = 2150 := by decide +kernel
private theorem root_ug_r9 : Nat.sqrt 2150 = 46 := by decide +kernel
private theorem cm_ug_r9 : buildCMid 91 91 42 367 (nmin (276 + 1) 91) 0 = cML_ug_r9 := by decide +kernel
private theorem rl_ug_r9 : buildRInf 1 2150 200 1 = rIL_ug_r9 := by decide +kernel
private theorem ug_r9_0 : pluckerChunk 276 91 91 42 367 1 46 cML_ug_r9 rIL_ug_r9 2150 26 432 0 0 = (456232, 1744812) := by decide +kernel
private theorem ug_r9_1 : pluckerChunk 276 91 91 42 367 1 46 cML_ug_r9 rIL_ug_r9 2150 26 406 456232 1744812 = (3213324, 19323951) := by decide +kernel
private theorem ug_r9_2 : pluckerChunk 276 91 91 42 367 1 46 cML_ug_r9 rIL_ug_r9 2150 26 380 3213324 19323951 = (10048649, 82755915) := by decide +kernel
private theorem ug_r9_3 : pluckerChunk 276 91 91 42 367 1 46 cML_ug_r9 rIL_ug_r9 2150 26 354 10048649 82755915 = (21502034, 233727903) := by decide +kernel
private theorem ug_r9_4 : pluckerChunk 276 91 91 42 367 1 46 cML_ug_r9 rIL_ug_r9 2150 26 328 21502034 233727903 = (33088959, 516164085) := by decide +kernel
private theorem ug_r9_5 : pluckerChunk 276 91 91 42 367 1 46 cML_ug_r9 rIL_ug_r9 2150 26 302 33088959 516164085 = (43639083, 964162017) := by decide +kernel
private theorem ug_r9_6 : pluckerChunk 276 91 91 42 367 1 46 cML_ug_r9 rIL_ug_r9 2150 26 276 43639083 964162017 = (52852892, 1572492911) := by decide +kernel
private theorem ug_r9_7 : pluckerChunk 276 91 91 42 367 1 46 cML_ug_r9 rIL_ug_r9 2150 26 250 52852892 1572492911 = (60620496, 2285071518) := by decide +kernel
private theorem ug_r9_8 : pluckerChunk 276 91 91 42 367 1 46 cML_ug_r9 rIL_ug_r9 2150 26 224 60620496 2285071518 = (66934700, 3027315033) := by decide +kernel
private theorem ug_r9_9 : pluckerChunk 276 91 91 42 367 1 46 cML_ug_r9 rIL_ug_r9 2150 26 198 66934700 3027315033 = (71795504, 3723646656) := by decide +kernel
private theorem ug_r9_10 : pluckerChunk 276 91 91 42 367 1 46 cML_ug_r9 rIL_ug_r9 2150 26 172 71795504 3723646656 = (75203493, 4298597116) := by decide +kernel
private theorem ug_r9_11 : pluckerChunk 276 91 91 42 367 1 46 cML_ug_r9 rIL_ug_r9 2150 26 146 75203493 4298597116 = (77208002, 4686879441) := by decide +kernel
private theorem ug_r9_12 : pluckerChunk 276 91 91 42 367 1 46 cML_ug_r9 rIL_ug_r9 2150 26 120 77208002 4686879441 = (78046411, 4870146148) := by decide +kernel
private theorem ug_r9_13 : pluckerChunk 276 91 91 42 367 1 46 cML_ug_r9 rIL_ug_r9 2150 26 94 78046411 4870146148 = (78184484, 4903771918) := by decide +kernel
private theorem ug_r9_14 : pluckerChunk 276 91 91 42 367 1 46 cML_ug_r9 rIL_ug_r9 2150 26 68 78184484 4903771918 = (78184484, 4903771918) := by decide +kernel
private theorem ug_r9_15 : pluckerChunk 276 91 91 42 367 1 46 cML_ug_r9 rIL_ug_r9 2150 26 42 78184484 4903771918 = (78184484, 4903771918) := by decide +kernel
private theorem ug_r9_16 : pluckerChunk 276 91 91 42 367 1 46 cML_ug_r9 rIL_ug_r9 2150 26 16 78184484 4903771918 = (78184484, 4903771918) := by decide +kernel
private theorem ug_r9_17 : pluckerChunk 276 91 91 42 367 1 46 cML_ug_r9 rIL_ug_r9 2150 16 0 78184484 4903771918 = (78184484, 4903771918) := by decide +kernel
private theorem ug_r9 : pluckerUGFast 276 91 91 42 367 1 = (78184484, 4903771918) := by
  apply pluckerUGFast_of_chunk cMF_ug_r9 root_ug_r9 cm_ug_r9 rl_ug_r9
  rw [show 91 + 367 = 26 + 432 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_0]
  rw [show 432 = 26 + 406 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_1]
  rw [show 406 = 26 + 380 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_2]
  rw [show 380 = 26 + 354 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_3]
  rw [show 354 = 26 + 328 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_4]
  rw [show 328 = 26 + 302 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_5]
  rw [show 302 = 26 + 276 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_6]
  rw [show 276 = 26 + 250 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_7]
  rw [show 250 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_8]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_9]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_10]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_11]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_12]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_13]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_14]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_15]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_16]
  exact ug_r9_17
private theorem r9 : rowCheck 1181 1480 1 ⟨203,276,91,91,42,1,790⟩ = true :=
  rowCheck_of_vals stats_r9 rank_r9 ug_r9 (by decide +kernel)

private theorem stats_r10 : triStatsFast 121 38 38 18 = (41097, 2863490, 1006696) := by decide +kernel
private theorem rank_r10_0 : triRankChunk 89 38 38 18 70 52 0 = 346768 := by decide +kernel
private theorem rank_r10_1 : triRankChunk 89 38 38 18 52 0 346768 = 1071086 := by decide +kernel
private theorem rank_r10 : triRankFastB 89 121 38 38 18 = 1071086 := by
  apply triRankFastB_of_chunk
  rw [show 121 + 1 = 70 + 52 by decide, triRankChunk_add, Nat.zero_add, rank_r10_0]
  exact rank_r10_1
private def cML_ug_r10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 246, 263, 279, 294, 308, 321, 333, 344, 354, 363, 371, 378, 384, 389, 393, 396, 398]
private def rIL_ug_r10 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271, 288, 306, 324, 343, 362, 382]
private theorem cMF_ug_r10 : cFastB 38 38 18 159 38 38 = 399 := by decide +kernel
private theorem root_ug_r10 : Nat.sqrt 399 = 19 := by decide +kernel
private theorem cm_ug_r10 : buildCMid 38 38 18 159 (nmin (121 + 1) 38) 0 = cML_ug_r10 := by decide +kernel
private theorem rl_ug_r10 : buildRInf 3 399 200 1 = rIL_ug_r10 := by decide +kernel
private theorem ug_r10_0 : pluckerChunk 121 38 38 18 159 3 19 cML_ug_r10 rIL_ug_r10 399 26 171 0 0 = (184779, 1079112) := by decide +kernel
private theorem ug_r10_1 : pluckerChunk 121 38 38 18 159 3 19 cML_ug_r10 rIL_ug_r10 399 26 145 184779 1079112 = (1028726, 9667025) := by decide +kernel
private theorem ug_r10_2 : pluckerChunk 121 38 38 18 159 3 19 cML_ug_r10 rIL_ug_r10 399 26 119 1028726 9667025 = (1796481, 31353261) := by decide +kernel
private theorem ug_r10_3 : pluckerChunk 121 38 38 18 159 3 19 cML_ug_r10 rIL_ug_r10 399 26 93 1796481 31353261 = (2296552, 58127593) := by decide +kernel
private theorem ug_r10_4 : pluckerChunk 121 38 38 18 159 3 19 cML_ug_r10 rIL_ug_r10 399 26 67 2296552 58127593 = (2527985, 76212004) := by decide +kernel
private theorem ug_r10_5 : pluckerChunk 121 38 38 18 159 3 19 cML_ug_r10 rIL_ug_r10 399 26 41 2527985 76212004 = (2558697, 79266414) := by decide +kernel
private theorem ug_r10_6 : pluckerChunk 121 38 38 18 159 3 19 cML_ug_r10 rIL_ug_r10 399 26 15 2558697 79266414 = (2558697, 79266414) := by decide +kernel
private theorem ug_r10_7 : pluckerChunk 121 38 38 18 159 3 19 cML_ug_r10 rIL_ug_r10 399 15 0 2558697 79266414 = (2558697, 79266414) := by decide +kernel
private theorem ug_r10 : pluckerUGFast 121 38 38 18 159 3 = (2558697, 79266414) := by
  apply pluckerUGFast_of_chunk cMF_ug_r10 root_ug_r10 cm_ug_r10 rl_ug_r10
  rw [show 38 + 159 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_0]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_1]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_2]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_3]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_4]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_5]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_6]
  exact ug_r10_7
private theorem r10 : rowCheck 1181 1480 2 ⟨89,121,38,38,18,3,127⟩ = true :=
  rowCheck_of_vals stats_r10 rank_r10 ug_r10 (by decide +kernel)

private theorem stats_w5_stage0 : triStatsFast 204 65 65 31 = (193200, 22741040, 8122720) := by decide +kernel
private theorem rank_w5_stage0_0 : triRankChunk 150 65 65 31 70 135 0 = 561312 := by decide +kernel
private theorem rank_w5_stage0_1 : triRankChunk 150 65 65 31 70 65 561312 = 4616379 := by decide +kernel
private theorem rank_w5_stage0_2 : triRankChunk 150 65 65 31 65 0 4616379 = 8424939 := by decide +kernel
private theorem rank_w5_stage0 : triRankFastB 150 204 65 65 31 = 8424939 := by
  apply triRankFastB_of_chunk
  rw [show 204 + 1 = 70 + 135 by decide, triRankChunk_add, Nat.zero_add, rank_w5_stage0_0]
  rw [show 135 = 70 + 65 by decide, triRankChunk_add, Nat.zero_add, rank_w5_stage0_1]
  exact rank_w5_stage0_2
private def cML_ug_w5_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 655, 685, 714, 742, 769, 795, 820, 844, 867, 889, 910, 930, 949, 967, 984, 1000, 1015, 1029, 1042, 1054, 1065, 1075, 1084, 1092, 1099, 1105, 1110, 1114, 1117, 1119]
private def rIL_ug_w5_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083]
private theorem cMF_ug_w5_stage0 : cFastB 65 65 31 269 65 65 = 1120 := by decide +kernel
private theorem root_ug_w5_stage0 : Nat.sqrt 1120 = 33 := by decide +kernel
private theorem cm_ug_w5_stage0 : buildCMid 65 65 31 269 (nmin (204 + 1) 65) 0 = cML_ug_w5_stage0 := by decide +kernel
private theorem rl_ug_w5_stage0 : buildRInf 49 1120 200 1 = rIL_ug_w5_stage0 := by decide +kernel
private theorem ug_w5_stage0_0 : pluckerChunk 204 65 65 31 269 49 33 cML_ug_w5_stage0 rIL_ug_w5_stage0 1120 26 308 0 0 = (248752, 12893628) := by decide +kernel
private theorem ug_w5_stage0_1 : pluckerChunk 204 65 65 31 269 49 33 cML_ug_w5_stage0 rIL_ug_w5_stage0 1120 26 282 248752 12893628 = (1682964, 90970503) := by decide +kernel
private theorem ug_w5_stage0_2 : pluckerChunk 204 65 65 31 269 49 33 cML_ug_w5_stage0 rIL_ug_w5_stage0 1120 26 256 1682964 90970503 = (4678290, 271458939) := by decide +kernel
private theorem ug_w5_stage0_3 : pluckerChunk 204 65 65 31 269 49 33 cML_ug_w5_stage0 rIL_ug_w5_stage0 1120 26 230 4678290 271458939 = (7292096, 487600839) := by decide +kernel
private theorem ug_w5_stage0_4 : pluckerChunk 204 65 65 31 269 49 33 cML_ug_w5_stage0 rIL_ug_w5_stage0 1120 26 204 7292096 487600839 = (9148782, 689372331) := by decide +kernel
private theorem ug_w5_stage0_5 : pluckerChunk 204 65 65 31 269 49 33 cML_ug_w5_stage0 rIL_ug_w5_stage0 1120 26 178 9148782 689372331 = (10248348, 837402713) := by decide +kernel
private theorem ug_w5_stage0_6 : pluckerChunk 204 65 65 31 269 49 33 cML_ug_w5_stage0 rIL_ug_w5_stage0 1120 26 152 10248348 837402713 = (10624009, 897644748) := by decide +kernel
private theorem ug_w5_stage0_7 : pluckerChunk 204 65 65 31 269 49 33 cML_ug_w5_stage0 rIL_ug_w5_stage0 1120 26 126 10624009 897644748 = (10638076, 900260772) := by decide +kernel
private theorem ug_w5_stage0_8 : pluckerChunk 204 65 65 31 269 49 33 cML_ug_w5_stage0 rIL_ug_w5_stage0 1120 26 100 10638076 900260772 = (10638076, 900260772) := by decide +kernel
private theorem ug_w5_stage0_9 : pluckerChunk 204 65 65 31 269 49 33 cML_ug_w5_stage0 rIL_ug_w5_stage0 1120 26 74 10638076 900260772 = (10638076, 900260772) := by decide +kernel
private theorem ug_w5_stage0_10 : pluckerChunk 204 65 65 31 269 49 33 cML_ug_w5_stage0 rIL_ug_w5_stage0 1120 26 48 10638076 900260772 = (10638076, 900260772) := by decide +kernel
private theorem ug_w5_stage0_11 : pluckerChunk 204 65 65 31 269 49 33 cML_ug_w5_stage0 rIL_ug_w5_stage0 1120 26 22 10638076 900260772 = (10638076, 900260772) := by decide +kernel
private theorem ug_w5_stage0_12 : pluckerChunk 204 65 65 31 269 49 33 cML_ug_w5_stage0 rIL_ug_w5_stage0 1120 22 0 10638076 900260772 = (10638076, 900260772) := by decide +kernel
private theorem ug_w5_stage0 : pluckerUGFast 204 65 65 31 269 49 = (10638076, 900260772) := by
  apply pluckerUGFast_of_chunk cMF_ug_w5_stage0 root_ug_w5_stage0 cm_ug_w5_stage0 rl_ug_w5_stage0
  rw [show 65 + 269 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage0_0]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage0_1]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage0_2]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage0_3]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage0_4]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage0_5]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage0_6]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage0_7]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage0_8]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage0_9]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage0_10]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage0_11]
  exact ug_w5_stage0_12
private def cML_other_w5_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 655, 685, 714, 742, 769, 795, 820, 844, 867, 889, 910, 930, 949, 967, 984, 1000, 1015, 1029, 1042, 1054, 1065, 1075, 1084, 1092, 1099, 1105, 1110, 1114, 1117, 1119]
private def rIL_other_w5_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364, 387, 411, 435, 460, 485, 511, 537, 564, 591, 619, 647, 676, 705, 735, 765, 796, 827, 859, 891, 924, 957, 991, 1025, 1060, 1095]
private theorem cMF_other_w5_stage0 : cFastB 65 65 31 269 65 65 = 1120 := by decide +kernel
private theorem root_other_w5_stage0 : Nat.sqrt 1120 = 33 := by decide +kernel
private theorem cm_other_w5_stage0 : buildCMid 65 65 31 269 (nmin (204 + 1) 65) 0 = cML_other_w5_stage0 := by decide +kernel
private theorem rl_other_w5_stage0 : buildRInf 10 1120 200 1 = rIL_other_w5_stage0 := by decide +kernel
private theorem other_w5_stage0_0 : pluckerChunk 204 65 65 31 269 10 33 cML_other_w5_stage0 rIL_other_w5_stage0 1120 26 308 0 0 = (316183, 4056345) := by decide +kernel
private theorem other_w5_stage0_1 : pluckerChunk 204 65 65 31 269 10 33 cML_other_w5_stage0 rIL_other_w5_stage0 1120 26 282 316183 4056345 = (2180331, 32780319) := by decide +kernel
private theorem other_w5_stage0_2 : pluckerChunk 204 65 65 31 269 10 33 cML_other_w5_stage0 rIL_other_w5_stage0 1120 26 256 2180331 32780319 = (6230125, 114407211) := by decide +kernel
private theorem other_w5_stage0_3 : pluckerChunk 204 65 65 31 269 10 33 cML_other_w5_stage0 rIL_other_w5_stage0 1120 26 230 6230125 114407211 = (10123770, 264536093) := by decide +kernel
private theorem other_w5_stage0_4 : pluckerChunk 204 65 65 31 269 10 33 cML_other_w5_stage0 rIL_other_w5_stage0 1120 26 204 10123770 264536093 = (13276530, 465712263) := by decide +kernel
private theorem other_w5_stage0_5 : pluckerChunk 204 65 65 31 269 10 33 cML_other_w5_stage0 rIL_other_w5_stage0 1120 26 178 13276530 465712263 = (15672170, 680543633) := by decide +kernel
private theorem other_w5_stage0_6 : pluckerChunk 204 65 65 31 269 10 33 cML_other_w5_stage0 rIL_other_w5_stage0 1120 26 152 15672170 680543633 = (17310690, 869659963) := by decide +kernel
private theorem other_w5_stage0_7 : pluckerChunk 204 65 65 31 269 10 33 cML_other_w5_stage0 rIL_other_w5_stage0 1120 26 126 17310690 869659963 = (18194486, 994053825) := by decide +kernel
private theorem other_w5_stage0_8 : pluckerChunk 204 65 65 31 269 10 33 cML_other_w5_stage0 rIL_other_w5_stage0 1120 26 100 18194486 994053825 = (18444905, 1035444061) := by decide +kernel
private theorem other_w5_stage0_9 : pluckerChunk 204 65 65 31 269 10 33 cML_other_w5_stage0 rIL_other_w5_stage0 1120 26 74 18444905 1035444061 = (18451925, 1036773133) := by decide +kernel
private theorem other_w5_stage0_10 : pluckerChunk 204 65 65 31 269 10 33 cML_other_w5_stage0 rIL_other_w5_stage0 1120 26 48 18451925 1036773133 = (18451925, 1036773133) := by decide +kernel
private theorem other_w5_stage0_11 : pluckerChunk 204 65 65 31 269 10 33 cML_other_w5_stage0 rIL_other_w5_stage0 1120 26 22 18451925 1036773133 = (18451925, 1036773133) := by decide +kernel
private theorem other_w5_stage0_12 : pluckerChunk 204 65 65 31 269 10 33 cML_other_w5_stage0 rIL_other_w5_stage0 1120 22 0 18451925 1036773133 = (18451925, 1036773133) := by decide +kernel
private theorem other_w5_stage0 : pluckerUGFast 204 65 65 31 269 10 = (18451925, 1036773133) := by
  apply pluckerUGFast_of_chunk cMF_other_w5_stage0 root_other_w5_stage0 cm_other_w5_stage0 rl_other_w5_stage0
  rw [show 65 + 269 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage0_0]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage0_1]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage0_2]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage0_3]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage0_4]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage0_5]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage0_6]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage0_7]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage0_8]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage0_9]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage0_10]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage0_11]
  exact other_w5_stage0_12
theorem w5_stage0 : skewCheck 1181 1480 25000 10 ⟨150,204,65,65,31,49,149⟩ = true :=
  skewCheck_of_vals stats_w5_stage0 rank_w5_stage0 other_w5_stage0 ug_w5_stage0 (by decide +kernel)

private theorem stats_w5_stage1 : triStatsFast 199 63 63 30 = (177599, 20375401, 7236826) := by decide +kernel
private theorem rank_w5_stage1_0 : triRankChunk 146 63 63 30 70 130 0 = 530788 := by decide +kernel
private theorem rank_w5_stage1_1 : triRankChunk 146 63 63 30 70 60 530788 = 4405223 := by decide +kernel
private theorem rank_w5_stage1_2 : triRankChunk 146 63 63 30 60 0 4405223 = 7525391 := by decide +kernel
private theorem rank_w5_stage1 : triRankFastB 146 199 63 63 30 = 7525391 := by
  apply triRankFastB_of_chunk
  rw [show 199 + 1 = 70 + 130 by decide, triRankChunk_add, Nat.zero_add, rank_w5_stage1_0]
  rw [show 130 = 70 + 60 by decide, triRankChunk_add, Nat.zero_add, rank_w5_stage1_1]
  exact rank_w5_stage1_2
private def cML_ug_w5_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 619, 648, 676, 703, 729, 754, 778, 801, 823, 844, 864, 883, 901, 918, 934, 949, 963, 976, 988, 999, 1009, 1018, 1026, 1033, 1039, 1044, 1048, 1051, 1053]
private def rIL_ug_w5_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem cMF_ug_w5_stage1 : cFastB 63 63 30 262 63 63 = 1054 := by decide +kernel
private theorem root_ug_w5_stage1 : Nat.sqrt 1054 = 32 := by decide +kernel
private theorem cm_ug_w5_stage1 : buildCMid 63 63 30 262 (nmin (199 + 1) 63) 0 = cML_ug_w5_stage1 := by decide +kernel
private theorem rl_ug_w5_stage1 : buildRInf 38 1054 200 1 = rIL_ug_w5_stage1 := by decide +kernel
private theorem ug_w5_stage1_0 : pluckerChunk 199 63 63 30 262 38 32 cML_ug_w5_stage1 rIL_ug_w5_stage1 1054 26 299 0 0 = (259126, 10580758) := by decide +kernel
private theorem ug_w5_stage1_1 : pluckerChunk 199 63 63 30 262 38 32 cML_ug_w5_stage1 rIL_ug_w5_stage1 1054 26 273 259126 10580758 = (1759482, 75745851) := by decide +kernel
private theorem ug_w5_stage1_2 : pluckerChunk 199 63 63 30 262 38 32 cML_ug_w5_stage1 rIL_ug_w5_stage1 1054 26 247 1759482 75745851 = (4797570, 227961016) := by decide +kernel
private theorem ug_w5_stage1_3 : pluckerChunk 199 63 63 30 262 38 32 cML_ug_w5_stage1 rIL_ug_w5_stage1 1054 26 221 4797570 227961016 = (7400664, 419116539) := by decide +kernel
private theorem ug_w5_stage1_4 : pluckerChunk 199 63 63 30 262 38 32 cML_ug_w5_stage1 rIL_ug_w5_stage1 1054 26 195 7400664 419116539 = (9291254, 607050922) := by decide +kernel
private theorem ug_w5_stage1_5 : pluckerChunk 199 63 63 30 262 38 32 cML_ug_w5_stage1 rIL_ug_w5_stage1 1054 26 169 9291254 607050922 = (10469340, 754713956) := by decide +kernel
private theorem ug_w5_stage1_6 : pluckerChunk 199 63 63 30 262 38 32 cML_ug_w5_stage1 rIL_ug_w5_stage1 1054 26 143 10469340 754713956 = (10947077, 826886845) := by decide +kernel
private theorem ug_w5_stage1_7 : pluckerChunk 199 63 63 30 262 38 32 cML_ug_w5_stage1 rIL_ug_w5_stage1 1054 26 117 10947077 826886845 = (10984425, 833452345) := by decide +kernel
private theorem ug_w5_stage1_8 : pluckerChunk 199 63 63 30 262 38 32 cML_ug_w5_stage1 rIL_ug_w5_stage1 1054 26 91 10984425 833452345 = (10984425, 833452345) := by decide +kernel
private theorem ug_w5_stage1_9 : pluckerChunk 199 63 63 30 262 38 32 cML_ug_w5_stage1 rIL_ug_w5_stage1 1054 26 65 10984425 833452345 = (10984425, 833452345) := by decide +kernel
private theorem ug_w5_stage1_10 : pluckerChunk 199 63 63 30 262 38 32 cML_ug_w5_stage1 rIL_ug_w5_stage1 1054 26 39 10984425 833452345 = (10984425, 833452345) := by decide +kernel
private theorem ug_w5_stage1_11 : pluckerChunk 199 63 63 30 262 38 32 cML_ug_w5_stage1 rIL_ug_w5_stage1 1054 26 13 10984425 833452345 = (10984425, 833452345) := by decide +kernel
private theorem ug_w5_stage1_12 : pluckerChunk 199 63 63 30 262 38 32 cML_ug_w5_stage1 rIL_ug_w5_stage1 1054 13 0 10984425 833452345 = (10984425, 833452345) := by decide +kernel
private theorem ug_w5_stage1 : pluckerUGFast 199 63 63 30 262 38 = (10984425, 833452345) := by
  apply pluckerUGFast_of_chunk cMF_ug_w5_stage1 root_ug_w5_stage1 cm_ug_w5_stage1 rl_ug_w5_stage1
  rw [show 63 + 262 = 26 + 299 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage1_0]
  rw [show 299 = 26 + 273 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage1_1]
  rw [show 273 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage1_2]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage1_3]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage1_4]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage1_5]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage1_6]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage1_7]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage1_8]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage1_9]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage1_10]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage1_11]
  exact ug_w5_stage1_12
private def cML_other_w5_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 619, 648, 676, 703, 729, 754, 778, 801, 823, 844, 864, 883, 901, 918, 934, 949, 963, 976, 988, 999, 1009, 1018, 1026, 1033, 1039, 1044, 1048, 1051, 1053]
private def rIL_other_w5_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741, 774, 807, 841, 875, 910, 945, 981, 1017]
private theorem cMF_other_w5_stage1 : cFastB 63 63 30 262 63 63 = 1054 := by decide +kernel
private theorem root_other_w5_stage1 : Nat.sqrt 1054 = 32 := by decide +kernel
private theorem cm_other_w5_stage1 : buildCMid 63 63 30 262 (nmin (199 + 1) 63) 0 = cML_other_w5_stage1 := by decide +kernel
private theorem rl_other_w5_stage1 : buildRInf 14 1054 200 1 = rIL_other_w5_stage1 := by decide +kernel
private theorem other_w5_stage1_0 : pluckerChunk 199 63 63 30 262 14 32 cML_other_w5_stage1 rIL_other_w5_stage1 1054 26 299 0 0 = (300622, 5059438) := by decide +kernel
private theorem other_w5_stage1_1 : pluckerChunk 199 63 63 30 262 14 32 cML_other_w5_stage1 rIL_other_w5_stage1 1054 26 273 300622 5059438 = (2065554, 39324363) := by decide +kernel
private theorem other_w5_stage1_2 : pluckerChunk 199 63 63 30 262 14 32 cML_other_w5_stage1 rIL_other_w5_stage1 1054 26 247 2065554 39324363 = (5735969, 131889466) := by decide +kernel
private theorem other_w5_stage1_3 : pluckerChunk 199 63 63 30 262 14 32 cML_other_w5_stage1 rIL_other_w5_stage1 1054 26 221 5735969 131889466 = (9073373, 287027054) := by decide +kernel
private theorem other_w5_stage1_4 : pluckerChunk 199 63 63 30 262 14 32 cML_other_w5_stage1 rIL_other_w5_stage1 1054 26 195 9073373 287027054 = (11700335, 477013175) := by decide +kernel
private theorem other_w5_stage1_5 : pluckerChunk 199 63 63 30 262 14 32 cML_other_w5_stage1 rIL_other_w5_stage1 1054 26 169 11700335 477013175 = (13614793, 665019292) := by decide +kernel
private theorem other_w5_stage1_6 : pluckerChunk 199 63 63 30 262 14 32 cML_other_w5_stage1 rIL_other_w5_stage1 1054 26 143 13614793 665019292 = (14816747, 813995197) := by decide +kernel
private theorem other_w5_stage1_7 : pluckerChunk 199 63 63 30 262 14 32 cML_other_w5_stage1 rIL_other_w5_stage1 1054 26 117 14816747 813995197 = (15323477, 889582096) := by decide +kernel
private theorem other_w5_stage1_8 : pluckerChunk 199 63 63 30 262 14 32 cML_other_w5_stage1 rIL_other_w5_stage1 1054 26 91 15323477 889582096 = (15384164, 900077569) := by decide +kernel
private theorem other_w5_stage1_9 : pluckerChunk 199 63 63 30 262 14 32 cML_other_w5_stage1 rIL_other_w5_stage1 1054 26 65 15384164 900077569 = (15384164, 900077569) := by decide +kernel
private theorem other_w5_stage1_10 : pluckerChunk 199 63 63 30 262 14 32 cML_other_w5_stage1 rIL_other_w5_stage1 1054 26 39 15384164 900077569 = (15384164, 900077569) := by decide +kernel
private theorem other_w5_stage1_11 : pluckerChunk 199 63 63 30 262 14 32 cML_other_w5_stage1 rIL_other_w5_stage1 1054 26 13 15384164 900077569 = (15384164, 900077569) := by decide +kernel
private theorem other_w5_stage1_12 : pluckerChunk 199 63 63 30 262 14 32 cML_other_w5_stage1 rIL_other_w5_stage1 1054 13 0 15384164 900077569 = (15384164, 900077569) := by decide +kernel
private theorem other_w5_stage1 : pluckerUGFast 199 63 63 30 262 14 = (15384164, 900077569) := by
  apply pluckerUGFast_of_chunk cMF_other_w5_stage1 root_other_w5_stage1 cm_other_w5_stage1 rl_other_w5_stage1
  rw [show 63 + 262 = 26 + 299 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage1_0]
  rw [show 299 = 26 + 273 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage1_1]
  rw [show 273 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage1_2]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage1_3]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage1_4]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage1_5]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage1_6]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage1_7]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage1_8]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage1_9]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage1_10]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage1_11]
  exact other_w5_stage1_12
theorem w5_stage1 : skewCheck 1181 1480 25000 14 ⟨146,199,63,63,30,38,154⟩ = true :=
  skewCheck_of_vals stats_w5_stage1 rank_w5_stage1 other_w5_stage1 ug_w5_stage1 (by decide +kernel)

private theorem stats_w5_stage2 : triStatsFast 183 57 57 27 = (134974, 14210462, 4974634) := by decide +kernel
private theorem rank_w5_stage2_0 : triRankChunk 134 57 57 27 70 114 0 = 466187 := by decide +kernel
private theorem rank_w5_stage2_1 : triRankChunk 134 57 57 27 70 44 466187 = 3829042 := by decide +kernel
private theorem rank_w5_stage2_2 : triRankChunk 134 57 57 27 44 0 3829042 = 5253521 := by decide +kernel
private theorem rank_w5_stage2 : triRankFastB 134 183 57 57 27 = 5253521 := by
  apply triRankFastB_of_chunk
  rw [show 183 + 1 = 70 + 114 by decide, triRankChunk_add, Nat.zero_add, rank_w5_stage2_0]
  rw [show 114 = 70 + 44 by decide, triRankChunk_add, Nat.zero_add, rank_w5_stage2_1]
  exact rank_w5_stage2_2
private def cML_ug_w5_stage2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 517, 543, 568, 592, 615, 637, 658, 678, 697, 715, 732, 748, 763, 777, 790, 802, 813, 823, 832, 840, 847, 853, 858, 862, 865, 867]
private def rIL_ug_w5_stage2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 546, 585, 625, 665, 706, 747, 789, 831]
private theorem cMF_ug_w5_stage2 : cFastB 57 57 27 240 57 57 = 868 := by decide +kernel
private theorem root_ug_w5_stage2 : Nat.sqrt 868 = 29 := by decide +kernel
private theorem cm_ug_w5_stage2 : buildCMid 57 57 27 240 (nmin (183 + 1) 57) 0 = cML_ug_w5_stage2 := by decide +kernel
private theorem rl_ug_w5_stage2 : buildRInf 25 868 200 1 = rIL_ug_w5_stage2 := by decide +kernel
private theorem ug_w5_stage2_0 : pluckerChunk 183 57 57 27 240 25 29 cML_ug_w5_stage2 rIL_ug_w5_stage2 868 26 271 0 0 = (253939, 7067850) := by decide +kernel
private theorem ug_w5_stage2_1 : pluckerChunk 183 57 57 27 240 25 29 cML_ug_w5_stage2 rIL_ug_w5_stage2 868 26 245 253939 7067850 = (1721223, 51725976) := by decide +kernel
private theorem ug_w5_stage2_2 : pluckerChunk 183 57 57 27 240 25 29 cML_ug_w5_stage2 rIL_ug_w5_stage2 868 26 219 1721223 51725976 = (4277875, 154602140) := by decide +kernel
private theorem ug_w5_stage2_3 : pluckerChunk 183 57 57 27 240 25 29 cML_ug_w5_stage2 rIL_ug_w5_stage2 868 26 193 4277875 154602140 = (6304679, 287357568) := by decide +kernel
private theorem ug_w5_stage2_4 : pluckerChunk 183 57 57 27 240 25 29 cML_ug_w5_stage2 rIL_ug_w5_stage2 868 26 167 6304679 287357568 = (7744715, 419008412) := by decide +kernel
private theorem ug_w5_stage2_5 : pluckerChunk 183 57 57 27 240 25 29 cML_ug_w5_stage2 rIL_ug_w5_stage2 868 26 141 7744715 419008412 = (8597983, 519042715) := by decide +kernel
private theorem ug_w5_stage2_6 : pluckerChunk 183 57 57 27 240 25 29 cML_ug_w5_stage2 rIL_ug_w5_stage2 868 26 115 8597983 519042715 = (8885219, 559956923) := by decide +kernel
private theorem ug_w5_stage2_7 : pluckerChunk 183 57 57 27 240 25 29 cML_ug_w5_stage2 rIL_ug_w5_stage2 868 26 89 8885219 559956923 = (8894054, 561434501) := by decide +kernel
private theorem ug_w5_stage2_8 : pluckerChunk 183 57 57 27 240 25 29 cML_ug_w5_stage2 rIL_ug_w5_stage2 868 26 63 8894054 561434501 = (8894054, 561434501) := by decide +kernel
private theorem ug_w5_stage2_9 : pluckerChunk 183 57 57 27 240 25 29 cML_ug_w5_stage2 rIL_ug_w5_stage2 868 26 37 8894054 561434501 = (8894054, 561434501) := by decide +kernel
private theorem ug_w5_stage2_10 : pluckerChunk 183 57 57 27 240 25 29 cML_ug_w5_stage2 rIL_ug_w5_stage2 868 26 11 8894054 561434501 = (8894054, 561434501) := by decide +kernel
private theorem ug_w5_stage2_11 : pluckerChunk 183 57 57 27 240 25 29 cML_ug_w5_stage2 rIL_ug_w5_stage2 868 11 0 8894054 561434501 = (8894054, 561434501) := by decide +kernel
private theorem ug_w5_stage2 : pluckerUGFast 183 57 57 27 240 25 = (8894054, 561434501) := by
  apply pluckerUGFast_of_chunk cMF_ug_w5_stage2 root_ug_w5_stage2 cm_ug_w5_stage2 rl_ug_w5_stage2
  rw [show 57 + 240 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage2_0]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage2_1]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage2_2]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage2_3]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage2_4]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage2_5]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage2_6]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage2_7]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage2_8]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage2_9]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage2_10]
  exact ug_w5_stage2_11
private def cML_other_w5_stage2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 517, 543, 568, 592, 615, 637, 658, 678, 697, 715, 732, 748, 763, 777, 790, 802, 813, 823, 832, 840, 847, 853, 858, 862, 865, 867]
private def rIL_other_w5_stage2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702, 739, 776, 814, 852]
private theorem cMF_other_w5_stage2 : cFastB 57 57 27 240 57 57 = 868 := by decide +kernel
private theorem root_other_w5_stage2 : Nat.sqrt 868 = 29 := by decide +kernel
private theorem cm_other_w5_stage2 : buildCMid 57 57 27 240 (nmin (183 + 1) 57) 0 = cML_other_w5_stage2 := by decide +kernel
private theorem rl_other_w5_stage2 : buildRInf 20 868 200 1 = rIL_other_w5_stage2 := by decide +kernel
private theorem other_w5_stage2_0 : pluckerChunk 183 57 57 27 240 20 29 cML_other_w5_stage2 rIL_other_w5_stage2 868 26 271 0 0 = (262584, 5995380) := by decide +kernel
private theorem other_w5_stage2_1 : pluckerChunk 183 57 57 27 240 20 29 cML_other_w5_stage2 rIL_other_w5_stage2 868 26 245 262584 5995380 = (1784988, 44712051) := by decide +kernel
private theorem other_w5_stage2_2 : pluckerChunk 183 57 57 27 240 20 29 cML_other_w5_stage2 rIL_other_w5_stage2 868 26 219 1784988 44712051 = (4458960, 138155315) := by decide +kernel
private theorem other_w5_stage2_3 : pluckerChunk 183 57 57 27 240 20 29 cML_other_w5_stage2 rIL_other_w5_stage2 868 26 193 4458960 138155315 = (6609134, 267172853) := by decide +kernel
private theorem other_w5_stage2_4 : pluckerChunk 183 57 57 27 240 20 29 cML_other_w5_stage2 rIL_other_w5_stage2 868 26 167 6609134 267172853 = (8172540, 401501047) := by decide +kernel
private theorem other_w5_stage2_5 : pluckerChunk 183 57 57 27 240 20 29 cML_other_w5_stage2 rIL_other_w5_stage2 868 26 141 8172540 401501047 = (9149178, 510627961) := by decide +kernel
private theorem other_w5_stage2_6 : pluckerChunk 183 57 57 27 240 20 29 cML_other_w5_stage2 rIL_other_w5_stage2 868 26 115 9149178 510627961 = (9547193, 565184986) := by decide +kernel
private theorem other_w5_stage2_7 : pluckerChunk 183 57 57 27 240 20 29 cML_other_w5_stage2 rIL_other_w5_stage2 868 26 89 9547193 565184986 = (9579305, 570352493) := by decide +kernel
private theorem other_w5_stage2_8 : pluckerChunk 183 57 57 27 240 20 29 cML_other_w5_stage2 rIL_other_w5_stage2 868 26 63 9579305 570352493 = (9579305, 570352493) := by decide +kernel
private theorem other_w5_stage2_9 : pluckerChunk 183 57 57 27 240 20 29 cML_other_w5_stage2 rIL_other_w5_stage2 868 26 37 9579305 570352493 = (9579305, 570352493) := by decide +kernel
private theorem other_w5_stage2_10 : pluckerChunk 183 57 57 27 240 20 29 cML_other_w5_stage2 rIL_other_w5_stage2 868 26 11 9579305 570352493 = (9579305, 570352493) := by decide +kernel
private theorem other_w5_stage2_11 : pluckerChunk 183 57 57 27 240 20 29 cML_other_w5_stage2 rIL_other_w5_stage2 868 11 0 9579305 570352493 = (9579305, 570352493) := by decide +kernel
private theorem other_w5_stage2 : pluckerUGFast 183 57 57 27 240 20 = (9579305, 570352493) := by
  apply pluckerUGFast_of_chunk cMF_other_w5_stage2 root_other_w5_stage2 cm_other_w5_stage2 rl_other_w5_stage2
  rw [show 57 + 240 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage2_0]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage2_1]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage2_2]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage2_3]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage2_4]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage2_5]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage2_6]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage2_7]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage2_8]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage2_9]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage2_10]
  exact other_w5_stage2_11
theorem w5_stage2 : skewCheck 1181 1480 25000 20 ⟨134,183,57,57,27,25,181⟩ = true :=
  skewCheck_of_vals stats_w5_stage2 rank_w5_stage2 other_w5_stage2 ug_w5_stage2 (by decide +kernel)

private theorem stats_w5_stage3 : triStatsFast 183 57 57 25 = (133419, 14046032, 4889287) := by decide +kernel
private theorem rank_w5_stage3_0 : triRankChunk 134 57 57 25 70 114 0 = 460548 := by decide +kernel
private theorem rank_w5_stage3_1 : triRankChunk 134 57 57 25 70 44 460548 = 3784429 := by decide +kernel
private theorem rank_w5_stage3_2 : triRankChunk 134 57 57 25 44 0 3784429 = 5193668 := by decide +kernel
private theorem rank_w5_stage3 : triRankFastB 134 183 57 57 25 = 5193668 := by
  apply triRankFastB_of_chunk
  rw [show 183 + 1 = 70 + 114 by decide, triRankChunk_add, Nat.zero_add, rank_w5_stage3_0]
  rw [show 114 = 70 + 44 by decide, triRankChunk_add, Nat.zero_add, rank_w5_stage3_1]
  exact rank_w5_stage3_2
private def cML_ug_w5_stage3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 558, 582, 605, 627, 648, 668, 687, 705, 722, 738, 753, 767, 780, 792, 803, 813, 822, 830, 837, 843, 848, 852, 855, 857]
private def rIL_ug_w5_stage3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702, 739, 776, 814, 852]
private theorem cMF_ug_w5_stage3 : cFastB 57 57 25 240 57 57 = 858 := by decide +kernel
private theorem root_ug_w5_stage3 : Nat.sqrt 858 = 29 := by decide +kernel
private theorem cm_ug_w5_stage3 : buildCMid 57 57 25 240 (nmin (183 + 1) 57) 0 = cML_ug_w5_stage3 := by decide +kernel
private theorem rl_ug_w5_stage3 : buildRInf 20 858 200 1 = rIL_ug_w5_stage3 := by decide +kernel
private theorem ug_w5_stage3_0 : pluckerChunk 183 57 57 25 240 20 29 cML_ug_w5_stage3 rIL_ug_w5_stage3 858 26 271 0 0 = (262584, 5995380) := by decide +kernel
private theorem ug_w5_stage3_1 : pluckerChunk 183 57 57 25 240 20 29 cML_ug_w5_stage3 rIL_ug_w5_stage3 858 26 245 262584 5995380 = (1784988, 44712051) := by decide +kernel
private theorem ug_w5_stage3_2 : pluckerChunk 183 57 57 25 240 20 29 cML_ug_w5_stage3 rIL_ug_w5_stage3 858 26 219 1784988 44712051 = (4428207, 137454201) := by decide +kernel
private theorem ug_w5_stage3_3 : pluckerChunk 183 57 57 25 240 20 29 cML_ug_w5_stage3 rIL_ug_w5_stage3 858 26 193 4428207 137454201 = (6550171, 265138264) := by decide +kernel
private theorem ug_w5_stage3_4 : pluckerChunk 183 57 57 25 240 20 29 cML_ug_w5_stage3 rIL_ug_w5_stage3 858 26 167 6550171 265138264 = (8092127, 397893003) := by decide +kernel
private theorem ug_w5_stage3_5 : pluckerChunk 183 57 57 25 240 20 29 cML_ug_w5_stage3 rIL_ug_w5_stage3 858 26 141 8092127 397893003 = (9054075, 505558002) := by decide +kernel
private theorem ug_w5_stage3_6 : pluckerChunk 183 57 57 25 240 20 29 cML_ug_w5_stage3 rIL_ug_w5_stage3 858 26 115 9054075 505558002 = (9444160, 559113516) := by decide +kernel
private theorem ug_w5_stage3_7 : pluckerChunk 183 57 57 25 240 20 29 cML_ug_w5_stage3 rIL_ug_w5_stage3 858 26 89 9444160 559113516 = (9474742, 564043420) := by decide +kernel
private theorem ug_w5_stage3_8 : pluckerChunk 183 57 57 25 240 20 29 cML_ug_w5_stage3 rIL_ug_w5_stage3 858 26 63 9474742 564043420 = (9474742, 564043420) := by decide +kernel
private theorem ug_w5_stage3_9 : pluckerChunk 183 57 57 25 240 20 29 cML_ug_w5_stage3 rIL_ug_w5_stage3 858 26 37 9474742 564043420 = (9474742, 564043420) := by decide +kernel
private theorem ug_w5_stage3_10 : pluckerChunk 183 57 57 25 240 20 29 cML_ug_w5_stage3 rIL_ug_w5_stage3 858 26 11 9474742 564043420 = (9474742, 564043420) := by decide +kernel
private theorem ug_w5_stage3_11 : pluckerChunk 183 57 57 25 240 20 29 cML_ug_w5_stage3 rIL_ug_w5_stage3 858 11 0 9474742 564043420 = (9474742, 564043420) := by decide +kernel
private theorem ug_w5_stage3 : pluckerUGFast 183 57 57 25 240 20 = (9474742, 564043420) := by
  apply pluckerUGFast_of_chunk cMF_ug_w5_stage3 root_ug_w5_stage3 cm_ug_w5_stage3 rl_ug_w5_stage3
  rw [show 57 + 240 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage3_0]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage3_1]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage3_2]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage3_3]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage3_4]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage3_5]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage3_6]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage3_7]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage3_8]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage3_9]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, ug_w5_stage3_10]
  exact ug_w5_stage3_11
private def cML_other_w5_stage3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 558, 582, 605, 627, 648, 668, 687, 705, 722, 738, 753, 767, 780, 792, 803, 813, 822, 830, 837, 843, 848, 852, 855, 857]
private def rIL_other_w5_stage3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 546, 585, 625, 665, 706, 747, 789, 831]
private theorem cMF_other_w5_stage3 : cFastB 57 57 25 240 57 57 = 858 := by decide +kernel
private theorem root_other_w5_stage3 : Nat.sqrt 858 = 29 := by decide +kernel
private theorem cm_other_w5_stage3 : buildCMid 57 57 25 240 (nmin (183 + 1) 57) 0 = cML_other_w5_stage3 := by decide +kernel
private theorem rl_other_w5_stage3 : buildRInf 25 858 200 1 = rIL_other_w5_stage3 := by decide +kernel
private theorem other_w5_stage3_0 : pluckerChunk 183 57 57 25 240 25 29 cML_other_w5_stage3 rIL_other_w5_stage3 858 26 271 0 0 = (253939, 7067850) := by decide +kernel
private theorem other_w5_stage3_1 : pluckerChunk 183 57 57 25 240 25 29 cML_other_w5_stage3 rIL_other_w5_stage3 858 26 245 253939 7067850 = (1721223, 51725976) := by decide +kernel
private theorem other_w5_stage3_2 : pluckerChunk 183 57 57 25 240 25 29 cML_other_w5_stage3 rIL_other_w5_stage3 858 26 219 1721223 51725976 = (4248590, 153752030) := by decide +kernel
private theorem other_w5_stage3_3 : pluckerChunk 183 57 57 25 240 25 29 cML_other_w5_stage3 rIL_other_w5_stage3 858 26 193 4248590 153752030 = (6249004, 285078043) := by decide +kernel
private theorem other_w5_stage3_4 : pluckerChunk 183 57 57 25 240 25 29 cML_other_w5_stage3 rIL_other_w5_stage3 858 26 167 6249004 285078043 = (7669410, 415154132) := by decide +kernel
private theorem other_w5_stage3_5 : pluckerChunk 183 57 57 25 240 25 29 cML_other_w5_stage3 rIL_other_w5_stage3 858 26 141 7669410 415154132 = (8509808, 513819860) := by decide +kernel
private theorem other_w5_stage3_6 : pluckerChunk 183 57 57 25 240 25 29 cML_other_w5_stage3 rIL_other_w5_stage3 858 26 115 8509808 513819860 = (8790934, 553920101) := by decide +kernel
private theorem other_w5_stage3_7 : pluckerChunk 183 57 57 25 240 25 29 cML_other_w5_stage3 rIL_other_w5_stage3 858 26 89 8790934 553920101 = (8799219, 555307994) := by decide +kernel
private theorem other_w5_stage3_8 : pluckerChunk 183 57 57 25 240 25 29 cML_other_w5_stage3 rIL_other_w5_stage3 858 26 63 8799219 555307994 = (8799219, 555307994) := by decide +kernel
private theorem other_w5_stage3_9 : pluckerChunk 183 57 57 25 240 25 29 cML_other_w5_stage3 rIL_other_w5_stage3 858 26 37 8799219 555307994 = (8799219, 555307994) := by decide +kernel
private theorem other_w5_stage3_10 : pluckerChunk 183 57 57 25 240 25 29 cML_other_w5_stage3 rIL_other_w5_stage3 858 26 11 8799219 555307994 = (8799219, 555307994) := by decide +kernel
private theorem other_w5_stage3_11 : pluckerChunk 183 57 57 25 240 25 29 cML_other_w5_stage3 rIL_other_w5_stage3 858 11 0 8799219 555307994 = (8799219, 555307994) := by decide +kernel
private theorem other_w5_stage3 : pluckerUGFast 183 57 57 25 240 25 = (8799219, 555307994) := by
  apply pluckerUGFast_of_chunk cMF_other_w5_stage3 root_other_w5_stage3 cm_other_w5_stage3 rl_other_w5_stage3
  rw [show 57 + 240 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage3_0]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage3_1]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage3_2]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage3_3]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage3_4]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage3_5]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage3_6]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage3_7]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage3_8]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage3_9]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, other_w5_stage3_10]
  exact other_w5_stage3_11
theorem w5_stage3 : skewCheck 1181 1480 25000 25 ⟨134,183,57,57,25,20,188⟩ = true :=
  skewCheck_of_vals stats_w5_stage3 rank_w5_stage3 other_w5_stage3 ug_w5_stage3 (by decide +kernel)

theorem w5_window_dimensions : windowCheck win704005 = true :=
  windowCheck_of_rows (W := win704005) (by decide) (by decide) (by decide) r0 r0 r0 r0 r0 r0 r6 r7 r8 r9 r10 r10

#print axioms w5_window_dimensions

end Koala7000.MiddleBanks
