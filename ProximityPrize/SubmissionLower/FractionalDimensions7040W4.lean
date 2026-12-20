import ProximityPrize.SubmissionLower.FractionalDimensions7040W3
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704004 : WindowCert :=
  { lo := 876, hi := 1180
    ones := ![
    ⟨195,265,85,85,39,6,61854⟩,
    ⟨195,265,85,85,39,6,61854⟩,
    ⟨195,265,85,85,39,6,61854⟩,
    ⟨195,265,85,85,39,6,61854⟩,
    ⟨195,265,85,85,39,6,61854⟩,
    ⟨195,265,85,85,39,6,61854⟩,
    ⟨196,266,87,87,41,5,2706⟩,
    ⟨232,316,102,102,48,11,3404⟩,
    ⟨248,337,110,110,50,16,96236⟩,
    ⟨244,331,109,109,51,14,5776⟩]
    h0 := ⟨98,133,43,43,20,2,122⟩
    h1 := ⟨98,133,43,43,20,2,122⟩
    mI := 0
    skI := ⟨98,204,65,65,29,497,3⟩
    mT := 0
    skT := ⟨98,202,69,69,32,300,3⟩
    mU := 0
    skU := ⟨98,202,69,69,32,300,3⟩
  }

private theorem stats_r0 : triStatsFast 265 85 85 39 = (420180, 64304460, 23072220) := by decide +kernel
private theorem rank_r0_0 : triRankChunk 195 85 85 39 70 196 0 = 723460 := by decide +kernel
private theorem rank_r0_1 : triRankChunk 195 85 85 39 70 126 723460 = 6018600 := by decide +kernel
private theorem rank_r0_2 : triRankChunk 195 85 85 39 70 56 6018600 = 19178735 := by decide +kernel
private theorem rank_r0_3 : triRankChunk 195 85 85 39 56 0 19178735 = 23782115 := by decide +kernel
private theorem rank_r0 : triRankFastB 195 265 85 85 39 = 23782115 := by
  apply triRankFastB_of_chunk
  rw [show 265 + 1 = 70 + 196 by decide, triRankChunk_add, Nat.zero_add, rank_r0_0]
  rw [show 196 = 70 + 126 by decide, triRankChunk_add, Nat.zero_add, rank_r0_1]
  rw [show 126 = 70 + 56 by decide, triRankChunk_add, Nat.zero_add, rank_r0_2]
  exact rank_r0_3
private def cML_ug_r0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1020, 1060, 1100, 1139, 1177, 1214, 1250, 1285, 1319, 1352, 1384, 1415, 1445, 1474, 1502, 1529, 1555, 1580, 1604, 1627, 1649, 1670, 1690, 1709, 1727, 1744, 1760, 1775, 1789, 1802, 1814, 1825, 1835, 1844, 1852, 1859, 1865, 1870, 1874, 1877, 1879]
private def rIL_ug_r0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421, 443, 466, 489, 513, 537, 562, 587, 613, 639, 666, 693, 721, 749, 778, 807, 837, 867, 898, 929, 961, 993, 1026, 1059, 1093, 1127, 1162, 1197, 1233, 1269, 1306, 1343, 1381, 1419, 1458, 1497, 1537, 1577, 1618, 1659, 1701, 1743, 1786, 1829, 1873]
private theorem cMF_ug_r0 : cFastB 85 85 39 350 85 85 = 1880 := by decide +kernel
private theorem root_ug_r0 : Nat.sqrt 1880 = 43 := by decide +kernel
private theorem cm_ug_r0 : buildCMid 85 85 39 350 (nmin (265 + 1) 85) 0 = cML_ug_r0 := by decide +kernel
private theorem rl_ug_r0 : buildRInf 6 1880 200 1 = rIL_ug_r0 := by decide +kernel
private theorem ug_r0_0 : pluckerChunk 265 85 85 39 350 6 43 cML_ug_r0 rIL_ug_r0 1880 26 409 0 0 = (428568, 3782148) := by decide +kernel
private theorem ug_r0_1 : pluckerChunk 265 85 85 39 350 6 43 cML_ug_r0 rIL_ug_r0 1880 26 383 428568 3782148 = (3009276, 33152235) := by decide +kernel
private theorem ug_r0_2 : pluckerChunk 265 85 85 39 350 6 43 cML_ug_r0 rIL_ug_r0 1880 26 357 3009276 33152235 = (9378889, 124203464) := by decide +kernel
private theorem ug_r0_3 : pluckerChunk 265 85 85 39 350 6 43 cML_ug_r0 rIL_ug_r0 1880 26 331 9378889 124203464 = (19129836, 320100922) := by decide +kernel
private theorem ug_r0_4 : pluckerChunk 265 85 85 39 350 6 43 cML_ug_r0 rIL_ug_r0 1880 26 305 19129836 320100922 = (28250073, 655787804) := by decide +kernel
private theorem ug_r0_5 : pluckerChunk 265 85 85 39 350 6 43 cML_ug_r0 rIL_ug_r0 1880 26 279 28250073 655787804 = (36226522, 1133312545) := by decide +kernel
private theorem ug_r0_6 : pluckerChunk 265 85 85 39 350 6 43 cML_ug_r0 rIL_ug_r0 1880 26 253 36226522 1133312545 = (42941880, 1707662139) := by decide +kernel
private theorem ug_r0_7 : pluckerChunk 265 85 85 39 350 6 43 cML_ug_r0 rIL_ug_r0 1880 26 227 42941880 1707662139 = (48386358, 2314125789) := by decide +kernel
private theorem ug_r0_8 : pluckerChunk 265 85 85 39 350 6 43 cML_ug_r0 rIL_ug_r0 1880 26 201 48386358 2314125789 = (52559956, 2886617735) := by decide +kernel
private theorem ug_r0_9 : pluckerChunk 265 85 85 39 350 6 43 cML_ug_r0 rIL_ug_r0 1880 26 175 52559956 2886617735 = (55462674, 3359052217) := by decide +kernel
private theorem ug_r0_10 : pluckerChunk 265 85 85 39 350 6 43 cML_ug_r0 rIL_ug_r0 1880 26 149 55462674 3359052217 = (57120412, 3670546941) := by decide +kernel
private theorem ug_r0_11 : pluckerChunk 265 85 85 39 350 6 43 cML_ug_r0 rIL_ug_r0 1880 26 123 57120412 3670546941 = (57754045, 3805406593) := by decide +kernel
private theorem ug_r0_12 : pluckerChunk 265 85 85 39 350 6 43 cML_ug_r0 rIL_ug_r0 1880 26 97 57754045 3805406593 = (57828900, 3823172241) := by decide +kernel
private theorem ug_r0_13 : pluckerChunk 265 85 85 39 350 6 43 cML_ug_r0 rIL_ug_r0 1880 26 71 57828900 3823172241 = (57828900, 3823172241) := by decide +kernel
private theorem ug_r0_14 : pluckerChunk 265 85 85 39 350 6 43 cML_ug_r0 rIL_ug_r0 1880 26 45 57828900 3823172241 = (57828900, 3823172241) := by decide +kernel
private theorem ug_r0_15 : pluckerChunk 265 85 85 39 350 6 43 cML_ug_r0 rIL_ug_r0 1880 26 19 57828900 3823172241 = (57828900, 3823172241) := by decide +kernel
private theorem ug_r0_16 : pluckerChunk 265 85 85 39 350 6 43 cML_ug_r0 rIL_ug_r0 1880 19 0 57828900 3823172241 = (57828900, 3823172241) := by decide +kernel
private theorem ug_r0 : pluckerUGFast 265 85 85 39 350 6 = (57828900, 3823172241) := by
  apply pluckerUGFast_of_chunk cMF_ug_r0 root_ug_r0 cm_ug_r0 rl_ug_r0
  rw [show 85 + 350 = 26 + 409 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_0]
  rw [show 409 = 26 + 383 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_1]
  rw [show 383 = 26 + 357 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_2]
  rw [show 357 = 26 + 331 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_3]
  rw [show 331 = 26 + 305 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_4]
  rw [show 305 = 26 + 279 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_5]
  rw [show 279 = 26 + 253 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_6]
  rw [show 253 = 26 + 227 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_7]
  rw [show 227 = 26 + 201 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_8]
  rw [show 201 = 26 + 175 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_9]
  rw [show 175 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_10]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_11]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_12]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_13]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_14]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_15]
  exact ug_r0_16
private theorem r0 : rowCheck 876 1180 1 ⟨195,265,85,85,39,6,61854⟩ = true :=
  rowCheck_of_vals stats_r0 rank_r0 ug_r0 (by decide +kernel)

private theorem stats_r6 : triStatsFast 266 87 87 41 = (441189, 67947383, 24824653) := by decide +kernel
private theorem rank_r6_0 : triRankChunk 196 87 87 41 70 197 0 = 795003 := by decide +kernel
private theorem rank_r6_1 : triRankChunk 196 87 87 41 70 127 795003 = 6390965 := by decide +kernel
private theorem rank_r6_2 : triRankChunk 196 87 87 41 70 57 6390965 = 20179269 := by decide +kernel
private theorem rank_r6_3 : triRankChunk 196 87 87 41 57 0 20179269 = 25056780 := by decide +kernel
private theorem rank_r6 : triRankFastB 196 266 87 87 41 = 25056780 := by
  apply triRankFastB_of_chunk
  rw [show 266 + 1 = 70 + 197 by decide, triRankChunk_add, Nat.zero_add, rank_r6_0]
  rw [show 197 = 70 + 127 by decide, triRankChunk_add, Nat.zero_add, rank_r6_1]
  rw [show 127 = 70 + 57 by decide, triRankChunk_add, Nat.zero_add, rank_r6_2]
  exact rank_r6_3
private def cML_ug_r6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1154, 1194, 1233, 1271, 1308, 1344, 1379, 1413, 1446, 1478, 1509, 1539, 1568, 1596, 1623, 1649, 1674, 1698, 1721, 1743, 1764, 1784, 1803, 1821, 1838, 1854, 1869, 1883, 1896, 1908, 1919, 1929, 1938, 1946, 1953, 1959, 1964, 1968, 1971, 1973]
private def rIL_ug_r6 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215, 1251, 1287, 1324, 1361, 1399, 1437, 1476, 1515, 1555, 1595, 1636, 1677, 1719, 1761, 1804, 1847, 1891, 1935]
private theorem cMF_ug_r6 : cFastB 87 87 41 353 87 87 = 1974 := by decide +kernel
private theorem root_ug_r6 : Nat.sqrt 1974 = 44 := by decide +kernel
private theorem cm_ug_r6 : buildCMid 87 87 41 353 (nmin (266 + 1) 87) 0 = cML_ug_r6 := by decide +kernel
private theorem rl_ug_r6 : buildRInf 5 1974 200 1 = rIL_ug_r6 := by decide +kernel
private theorem ug_r6_0 : pluckerChunk 266 87 87 41 353 5 44 cML_ug_r6 rIL_ug_r6 1974 26 414 0 0 = (432026, 3380600) := by decide +kernel
private theorem ug_r6_1 : pluckerChunk 266 87 87 41 353 5 44 cML_ug_r6 rIL_ug_r6 1974 26 388 432026 3380600 = (3034782, 30397245) := by decide +kernel
private theorem ug_r6_2 : pluckerChunk 266 87 87 41 353 5 44 cML_ug_r6 rIL_ug_r6 1974 26 362 3034782 30397245 = (9462609, 115840317) := by decide +kernel
private theorem ug_r6_3 : pluckerChunk 266 87 87 41 353 5 44 cML_ug_r6 rIL_ug_r6 1974 26 336 9462609 115840317 = (19660174, 302663259) := by decide +kernel
private theorem ug_r6_4 : pluckerChunk 266 87 87 41 353 5 44 cML_ug_r6 rIL_ug_r6 1974 26 310 19660174 302663259 = (29412531, 628684849) := by decide +kernel
private theorem ug_r6_5 : pluckerChunk 266 87 87 41 353 5 44 cML_ug_r6 rIL_ug_r6 1974 26 284 29412531 628684849 = (38015597, 1105546342) := by decide +kernel
private theorem ug_r6_6 : pluckerChunk 266 87 87 41 353 5 44 cML_ug_r6 rIL_ug_r6 1974 26 258 38015597 1105546342 = (45307334, 1694671881) := by decide +kernel
private theorem ug_r6_7 : pluckerChunk 266 87 87 41 353 5 44 cML_ug_r6 rIL_ug_r6 1974 26 232 45307334 1694671881 = (51264662, 2330028044) := by decide +kernel
private theorem ug_r6_8 : pluckerChunk 266 87 87 41 353 5 44 cML_ug_r6 rIL_ug_r6 1974 26 206 51264662 2330028044 = (55887566, 2942226475) := by decide +kernel
private theorem ug_r6_9 : pluckerChunk 266 87 87 41 353 5 44 cML_ug_r6 rIL_ug_r6 1974 26 180 55887566 2942226475 = (59176046, 3461877126) := by decide +kernel
private theorem ug_r6_10 : pluckerChunk 266 87 87 41 353 5 44 cML_ug_r6 rIL_ug_r6 1974 26 154 59176046 3461877126 = (61148531, 3823218542) := by decide +kernel
private theorem ug_r6_11 : pluckerChunk 266 87 87 41 353 5 44 cML_ug_r6 rIL_ug_r6 1974 26 128 61148531 3823218542 = (61994194, 3999179687) := by decide +kernel
private theorem ug_r6_12 : pluckerChunk 266 87 87 41 353 5 44 cML_ug_r6 rIL_ug_r6 1974 26 102 61994194 3999179687 = (62143577, 4033969357) := by decide +kernel
private theorem ug_r6_13 : pluckerChunk 266 87 87 41 353 5 44 cML_ug_r6 rIL_ug_r6 1974 26 76 62143577 4033969357 = (62143616, 4033979606) := by decide +kernel
private theorem ug_r6_14 : pluckerChunk 266 87 87 41 353 5 44 cML_ug_r6 rIL_ug_r6 1974 26 50 62143616 4033979606 = (62143616, 4033979606) := by decide +kernel
private theorem ug_r6_15 : pluckerChunk 266 87 87 41 353 5 44 cML_ug_r6 rIL_ug_r6 1974 26 24 62143616 4033979606 = (62143616, 4033979606) := by decide +kernel
private theorem ug_r6_16 : pluckerChunk 266 87 87 41 353 5 44 cML_ug_r6 rIL_ug_r6 1974 24 0 62143616 4033979606 = (62143616, 4033979606) := by decide +kernel
private theorem ug_r6 : pluckerUGFast 266 87 87 41 353 5 = (62143616, 4033979606) := by
  apply pluckerUGFast_of_chunk cMF_ug_r6 root_ug_r6 cm_ug_r6 rl_ug_r6
  rw [show 87 + 353 = 26 + 414 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_0]
  rw [show 414 = 26 + 388 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_1]
  rw [show 388 = 26 + 362 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_2]
  rw [show 362 = 26 + 336 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_3]
  rw [show 336 = 26 + 310 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_4]
  rw [show 310 = 26 + 284 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_5]
  rw [show 284 = 26 + 258 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_6]
  rw [show 258 = 26 + 232 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_7]
  rw [show 232 = 26 + 206 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_8]
  rw [show 206 = 26 + 180 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_9]
  rw [show 180 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_10]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_11]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_12]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_13]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_14]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_15]
  exact ug_r6_16
private theorem r6 : rowCheck 876 1180 1 ⟨196,266,87,87,41,5,2706⟩ = true :=
  rowCheck_of_vals stats_r6 rank_r6 ug_r6 (by decide +kernel)

private theorem stats_r7 : triStatsFast 316 102 102 48 = (716870, 130936575, 47333510) := by decide +kernel
private theorem rank_r7_0 : triRankChunk 232 102 102 48 70 247 0 = 858276 := by decide +kernel
private theorem rank_r7_1 : triRankChunk 232 102 102 48 70 177 858276 = 7105770 := by decide +kernel
private theorem rank_r7_2 : triRankChunk 232 102 102 48 70 107 7105770 = 24255231 := by decide +kernel
private theorem rank_r7_3 : triRankChunk 232 102 102 48 70 37 24255231 = 46157026 := by decide +kernel
private theorem rank_r7_4 : triRankChunk 232 102 102 48 37 0 46157026 = 48030521 := by decide +kernel
private theorem rank_r7 : triRankFastB 232 316 102 102 48 = 48030521 := by
  apply triRankFastB_of_chunk
  rw [show 316 + 1 = 70 + 247 by decide, triRankChunk_add, Nat.zero_add, rank_r7_0]
  rw [show 247 = 70 + 177 by decide, triRankChunk_add, Nat.zero_add, rank_r7_1]
  rw [show 177 = 70 + 107 by decide, triRankChunk_add, Nat.zero_add, rank_r7_2]
  rw [show 107 = 70 + 37 by decide, triRankChunk_add, Nat.zero_add, rank_r7_3]
  exact rank_r7_4
private def cML_ug_r7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1274, 1323, 1372, 1421, 1470, 1519, 1567, 1614, 1660, 1705, 1749, 1792, 1834, 1875, 1915, 1954, 1992, 2029, 2065, 2100, 2134, 2167, 2199, 2230, 2260, 2289, 2317, 2344, 2370, 2395, 2419, 2442, 2464, 2485, 2505, 2524, 2542, 2559, 2575, 2590, 2604, 2617, 2629, 2640, 2650, 2659, 2667, 2674, 2680, 2685, 2689, 2692, 2694]
private def rIL_ug_r7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427, 452, 478, 504, 531, 558, 586, 614, 643, 672, 702, 732, 763, 794, 826, 858, 891, 924, 958, 992, 1027, 1062, 1098, 1134, 1171, 1208, 1246, 1284, 1323, 1362, 1402, 1442, 1483, 1524, 1566, 1608, 1651, 1694, 1738, 1782, 1827, 1872, 1918, 1964, 2011, 2058, 2106, 2154, 2203, 2252, 2302, 2352, 2403, 2454, 2506, 2558, 2611, 2664]
private theorem cMF_ug_r7 : cFastB 102 102 48 418 102 102 = 2695 := by decide +kernel
private theorem root_ug_r7 : Nat.sqrt 2695 = 51 := by decide +kernel
private theorem cm_ug_r7 : buildCMid 102 102 48 418 (nmin (316 + 1) 102) 0 = cML_ug_r7 := by decide +kernel
private theorem rl_ug_r7 : buildRInf 11 2695 200 1 = rIL_ug_r7 := by decide +kernel
private theorem ug_r7_0 : pluckerChunk 316 102 102 48 418 11 51 cML_ug_r7 rIL_ug_r7 2695 26 494 0 0 = (508102, 7023652) := by decide +kernel
private theorem ug_r7_1 : pluckerChunk 316 102 102 48 418 11 51 cML_ug_r7 rIL_ug_r7 2695 26 468 508102 7023652 = (3595914, 57567021) := by decide +kernel
private theorem ug_r7_2 : pluckerChunk 316 102 102 48 418 11 51 cML_ug_r7 rIL_ug_r7 2695 26 442 3595914 57567021 = (11304449, 206013335) := by decide +kernel
private theorem ug_r7_3 : pluckerChunk 316 102 102 48 418 11 51 cML_ug_r7 rIL_ug_r7 2695 26 416 11304449 206013335 = (25235113, 516874040) := by decide +kernel
private theorem ug_r7_4 : pluckerChunk 316 102 102 48 418 11 51 cML_ug_r7 rIL_ug_r7 2695 26 390 25235113 516874040 = (41604251, 1051066031) := by decide +kernel
private theorem ug_r7_5 : pluckerChunk 316 102 102 48 418 11 51 cML_ug_r7 rIL_ug_r7 2695 26 364 41604251 1051066031 = (56531561, 1840240336) := by decide +kernel
private theorem ug_r7_6 : pluckerChunk 316 102 102 48 418 11 51 cML_ug_r7 rIL_ug_r7 2695 26 338 56531561 1840240336 = (69740529, 2859492327) := by decide +kernel
private theorem ug_r7_7 : pluckerChunk 316 102 102 48 418 11 51 cML_ug_r7 rIL_ug_r7 2695 26 312 69740529 2859492327 = (81132650, 4033120536) := by decide +kernel
private theorem ug_r7_8 : pluckerChunk 316 102 102 48 418 11 51 cML_ug_r7 rIL_ug_r7 2695 26 286 81132650 4033120536 = (90702951, 5267167597) := by decide +kernel
private theorem ug_r7_9 : pluckerChunk 316 102 102 48 418 11 51 cML_ug_r7 rIL_ug_r7 2695 26 260 90702951 5267167597 = (98451432, 6466898870) := by decide +kernel
private theorem ug_r7_10 : pluckerChunk 316 102 102 48 418 11 51 cML_ug_r7 rIL_ug_r7 2695 26 234 98451432 6466898870 = (104378093, 7537579715) := by decide +kernel
private theorem ug_r7_11 : pluckerChunk 316 102 102 48 418 11 51 cML_ug_r7 rIL_ug_r7 2695 26 208 104378093 7537579715 = (108483084, 8384508436) := by decide +kernel
private theorem ug_r7_12 : pluckerChunk 316 102 102 48 418 11 51 cML_ug_r7 rIL_ug_r7 2695 26 182 108483084 8384508436 = (110831220, 8928628495) := by decide +kernel
private theorem ug_r7_13 : pluckerChunk 316 102 102 48 418 11 51 cML_ug_r7 rIL_ug_r7 2695 26 156 110831220 8928628495 = (111772615, 9170873235) := by decide +kernel
private theorem ug_r7_14 : pluckerChunk 316 102 102 48 418 11 51 cML_ug_r7 rIL_ug_r7 2695 26 130 111772615 9170873235 = (111913626, 9210808856) := by decide +kernel
private theorem ug_r7_15 : pluckerChunk 316 102 102 48 418 11 51 cML_ug_r7 rIL_ug_r7 2695 26 104 111913626 9210808856 = (111913626, 9210808856) := by decide +kernel
private theorem ug_r7_16 : pluckerChunk 316 102 102 48 418 11 51 cML_ug_r7 rIL_ug_r7 2695 26 78 111913626 9210808856 = (111913626, 9210808856) := by decide +kernel
private theorem ug_r7_17 : pluckerChunk 316 102 102 48 418 11 51 cML_ug_r7 rIL_ug_r7 2695 26 52 111913626 9210808856 = (111913626, 9210808856) := by decide +kernel
private theorem ug_r7_18 : pluckerChunk 316 102 102 48 418 11 51 cML_ug_r7 rIL_ug_r7 2695 26 26 111913626 9210808856 = (111913626, 9210808856) := by decide +kernel
private theorem ug_r7_19 : pluckerChunk 316 102 102 48 418 11 51 cML_ug_r7 rIL_ug_r7 2695 26 0 111913626 9210808856 = (111913626, 9210808856) := by decide +kernel
private theorem ug_r7 : pluckerUGFast 316 102 102 48 418 11 = (111913626, 9210808856) := by
  apply pluckerUGFast_of_chunk cMF_ug_r7 root_ug_r7 cm_ug_r7 rl_ug_r7
  rw [show 102 + 418 = 26 + 494 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_0]
  rw [show 494 = 26 + 468 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_1]
  rw [show 468 = 26 + 442 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_2]
  rw [show 442 = 26 + 416 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_3]
  rw [show 416 = 26 + 390 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_4]
  rw [show 390 = 26 + 364 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_5]
  rw [show 364 = 26 + 338 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_6]
  rw [show 338 = 26 + 312 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_7]
  rw [show 312 = 26 + 286 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_8]
  rw [show 286 = 26 + 260 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_9]
  rw [show 260 = 26 + 234 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_10]
  rw [show 234 = 26 + 208 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_11]
  rw [show 208 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_12]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_13]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_14]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_15]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_16]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_17]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_18]
  exact ug_r7_19
private theorem r7 : rowCheck 876 1180 1 ⟨232,316,102,102,48,11,3404⟩ = true :=
  rowCheck_of_vals stats_r7 rank_r7 ug_r7 (by decide +kernel)

private theorem stats_r8 : triStatsFast 337 110 110 50 = (880413, 171741718, 62540280) := by decide +kernel
private theorem rank_r8_0 : triRankChunk 248 110 110 50 70 268 0 = 980985 := by decide +kernel
private theorem rank_r8_1 : triRankChunk 248 110 110 50 70 198 980985 = 7826256 := by decide +kernel
private theorem rank_r8_2 : triRankChunk 248 110 110 50 70 128 7826256 = 26643816 := by decide +kernel
private theorem rank_r8_3 : triRankChunk 248 110 110 50 70 58 26643816 = 56110732 := by decide +kernel
private theorem rank_r8_4 : triRankChunk 248 110 110 50 58 0 56110732 = 63118217 := by decide +kernel
private theorem rank_r8 : triRankFastB 248 337 110 110 50 = 63118217 := by
  apply triRankFastB_of_chunk
  rw [show 337 + 1 = 70 + 268 by decide, triRankChunk_add, Nat.zero_add, rank_r8_0]
  rw [show 268 = 70 + 198 by decide, triRankChunk_add, Nat.zero_add, rank_r8_1]
  rw [show 198 = 70 + 128 by decide, triRankChunk_add, Nat.zero_add, rank_r8_2]
  rw [show 128 = 70 + 58 by decide, triRankChunk_add, Nat.zero_add, rank_r8_3]
  exact rank_r8_4
private def cML_ug_r8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1377, 1428, 1479, 1530, 1581, 1632, 1683, 1734, 1785, 1836, 1886, 1935, 1983, 2030, 2076, 2121, 2165, 2208, 2250, 2291, 2331, 2370, 2408, 2445, 2481, 2516, 2550, 2583, 2615, 2646, 2676, 2705, 2733, 2760, 2786, 2811, 2835, 2858, 2880, 2901, 2921, 2940, 2958, 2975, 2991, 3006, 3020, 3033, 3045, 3056, 3066, 3075, 3083, 3090, 3096, 3101, 3105, 3108, 3110]
private def rIL_ug_r8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748, 782, 817, 852, 888, 924, 961, 998, 1036, 1074, 1113, 1152, 1192, 1232, 1273, 1314, 1356, 1398, 1441, 1484, 1528, 1572, 1617, 1662, 1708, 1754, 1801, 1848, 1896, 1944, 1993, 2042, 2092, 2142, 2193, 2244, 2296, 2348, 2401, 2454, 2508, 2562, 2617, 2672, 2728, 2784, 2841, 2898, 2956, 3014, 3073]
private theorem cMF_ug_r8 : cFastB 110 110 50 447 110 110 = 3111 := by decide +kernel
private theorem root_ug_r8 : Nat.sqrt 3111 = 55 := by decide +kernel
private theorem cm_ug_r8 : buildCMid 110 110 50 447 (nmin (337 + 1) 110) 0 = cML_ug_r8 := by decide +kernel
private theorem rl_ug_r8 : buildRInf 16 3111 200 1 = rIL_ug_r8 := by decide +kernel
private theorem ug_r8_0 : pluckerChunk 337 110 110 50 447 16 55 cML_ug_r8 rIL_ug_r8 3111 26 531 0 0 = (535766, 10084626) := by decide +kernel
private theorem ug_r8_1 : pluckerChunk 337 110 110 50 447 16 55 cML_ug_r8 rIL_ug_r8 3111 26 505 535766 10084626 = (3799962, 79825407) := by decide +kernel
private theorem ug_r8_2 : pluckerChunk 337 110 110 50 447 16 55 cML_ug_r8 rIL_ug_r8 3111 26 479 3799962 79825407 = (11974209, 278028876) := by decide +kernel
private theorem ug_r8_3 : pluckerChunk 337 110 110 50 447 16 55 cML_ug_r8 rIL_ug_r8 3111 26 453 11974209 278028876 = (26820373, 682775310) := by decide +kernel
private theorem ug_r8_4 : pluckerChunk 337 110 110 50 447 16 55 cML_ug_r8 rIL_ug_r8 3111 26 427 26820373 682775310 = (46713449, 1369633546) := by decide +kernel
private theorem ug_r8_5 : pluckerChunk 337 110 110 50 447 16 55 cML_ug_r8 rIL_ug_r8 3111 26 401 46713449 1369633546 = (65233352, 2372105139) := by decide +kernel
private theorem ug_r8_6 : pluckerChunk 337 110 110 50 447 16 55 cML_ug_r8 rIL_ug_r8 3111 26 375 65233352 2372105139 = (81793728, 3666125003) := by decide +kernel
private theorem ug_r8_7 : pluckerChunk 337 110 110 50 447 16 55 cML_ug_r8 rIL_ug_r8 3111 26 349 81793728 3666125003 = (96261545, 5170208727) := by decide +kernel
private theorem ug_r8_8 : pluckerChunk 337 110 110 50 447 16 55 cML_ug_r8 rIL_ug_r8 3111 26 323 96261545 5170208727 = (108626326, 6776780811) := by decide +kernel
private theorem ug_r8_9 : pluckerChunk 337 110 110 50 447 16 55 cML_ug_r8 rIL_ug_r8 3111 26 297 108626326 6776780811 = (118888071, 8376483383) := by decide +kernel
private theorem ug_r8_10 : pluckerChunk 337 110 110 50 447 16 55 cML_ug_r8 rIL_ug_r8 3111 26 271 118888071 8376483383 = (127046780, 9859958571) := by decide +kernel
private theorem ug_r8_11 : pluckerChunk 337 110 110 50 447 16 55 cML_ug_r8 rIL_ug_r8 3111 26 245 127046780 9859958571 = (133102453, 11117848503) := by decide +kernel
private theorem ug_r8_12 : pluckerChunk 337 110 110 50 447 16 55 cML_ug_r8 rIL_ug_r8 3111 26 219 133102453 11117848503 = (137060310, 12042058313) := by decide +kernel
private theorem ug_r8_13 : pluckerChunk 337 110 110 50 447 16 55 cML_ug_r8 rIL_ug_r8 3111 26 193 137060310 12042058313 = (139097891, 12570472407) := by decide +kernel
private theorem ug_r8_14 : pluckerChunk 337 110 110 50 447 16 55 cML_ug_r8 rIL_ug_r8 3111 26 167 139097891 12570472407 = (139751700, 12757360329) := by decide +kernel
private theorem ug_r8_15 : pluckerChunk 337 110 110 50 447 16 55 cML_ug_r8 rIL_ug_r8 3111 26 141 139751700 12757360329 = (139795644, 12771097575) := by decide +kernel
private theorem ug_r8_16 : pluckerChunk 337 110 110 50 447 16 55 cML_ug_r8 rIL_ug_r8 3111 26 115 139795644 12771097575 = (139795644, 12771097575) := by decide +kernel
private theorem ug_r8_17 : pluckerChunk 337 110 110 50 447 16 55 cML_ug_r8 rIL_ug_r8 3111 26 89 139795644 12771097575 = (139795644, 12771097575) := by decide +kernel
private theorem ug_r8_18 : pluckerChunk 337 110 110 50 447 16 55 cML_ug_r8 rIL_ug_r8 3111 26 63 139795644 12771097575 = (139795644, 12771097575) := by decide +kernel
private theorem ug_r8_19 : pluckerChunk 337 110 110 50 447 16 55 cML_ug_r8 rIL_ug_r8 3111 26 37 139795644 12771097575 = (139795644, 12771097575) := by decide +kernel
private theorem ug_r8_20 : pluckerChunk 337 110 110 50 447 16 55 cML_ug_r8 rIL_ug_r8 3111 26 11 139795644 12771097575 = (139795644, 12771097575) := by decide +kernel
private theorem ug_r8_21 : pluckerChunk 337 110 110 50 447 16 55 cML_ug_r8 rIL_ug_r8 3111 11 0 139795644 12771097575 = (139795644, 12771097575) := by decide +kernel
private theorem ug_r8 : pluckerUGFast 337 110 110 50 447 16 = (139795644, 12771097575) := by
  apply pluckerUGFast_of_chunk cMF_ug_r8 root_ug_r8 cm_ug_r8 rl_ug_r8
  rw [show 110 + 447 = 26 + 531 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_0]
  rw [show 531 = 26 + 505 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_1]
  rw [show 505 = 26 + 479 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_2]
  rw [show 479 = 26 + 453 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_3]
  rw [show 453 = 26 + 427 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_4]
  rw [show 427 = 26 + 401 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_5]
  rw [show 401 = 26 + 375 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_6]
  rw [show 375 = 26 + 349 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_7]
  rw [show 349 = 26 + 323 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_8]
  rw [show 323 = 26 + 297 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_9]
  rw [show 297 = 26 + 271 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_10]
  rw [show 271 = 26 + 245 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_11]
  rw [show 245 = 26 + 219 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_12]
  rw [show 219 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_13]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_14]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_15]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_16]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_17]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_18]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_19]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_20]
  exact ug_r8_21
private theorem r8 : rowCheck 876 1180 1 ⟨248,337,110,110,50,16,96236⟩ = true :=
  rowCheck_of_vals stats_r8 rank_r8 ug_r8 (by decide +kernel)

private theorem stats_r9 : triStatsFast 331 109 109 51 = (851370, 163311174, 60028098) := by decide +kernel
private theorem rank_r9_0 : triRankChunk 244 109 109 51 70 262 0 = 1023750 := by decide +kernel
private theorem rank_r9_1 : triRankChunk 244 109 109 51 70 192 1023750 = 7995811 := by decide +kernel
private theorem rank_r9_2 : triRankChunk 244 109 109 51 70 122 7995811 = 26949650 := by decide +kernel
private theorem rank_r9_3 : triRankChunk 244 109 109 51 70 52 26949650 = 54994433 := by decide +kernel
private theorem rank_r9_4 : triRankChunk 244 109 109 51 52 0 54994433 = 60097856 := by decide +kernel
private theorem rank_r9 : triRankFastB 244 331 109 109 51 = 60097856 := by
  apply triRankFastB_of_chunk
  rw [show 331 + 1 = 70 + 262 by decide, triRankChunk_add, Nat.zero_add, rank_r9_0]
  rw [show 262 = 70 + 192 by decide, triRankChunk_add, Nat.zero_add, rank_r9_1]
  rw [show 192 = 70 + 122 by decide, triRankChunk_add, Nat.zero_add, rank_r9_2]
  rw [show 122 = 70 + 52 by decide, triRankChunk_add, Nat.zero_add, rank_r9_3]
  exact rank_r9_4
private def cML_ug_r9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1430, 1482, 1534, 1586, 1638, 1690, 1742, 1793, 1843, 1892, 1940, 1987, 2033, 2078, 2122, 2165, 2207, 2248, 2288, 2327, 2365, 2402, 2438, 2473, 2507, 2540, 2572, 2603, 2633, 2662, 2690, 2717, 2743, 2768, 2792, 2815, 2837, 2858, 2878, 2897, 2915, 2932, 2948, 2963, 2977, 2990, 3002, 3013, 3023, 3032, 3040, 3047, 3053, 3058, 3062, 3065, 3067]
private def rIL_ug_r9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709, 741, 774, 807, 841, 875, 910, 945, 981, 1017, 1054, 1091, 1129, 1167, 1206, 1245, 1285, 1325, 1366, 1407, 1449, 1491, 1534, 1577, 1621, 1665, 1710, 1755, 1801, 1847, 1894, 1941, 1989, 2037, 2086, 2135, 2185, 2235, 2286, 2337, 2389, 2441, 2494, 2547, 2601, 2655, 2710, 2765, 2821, 2877, 2934, 2991, 3049]
private theorem cMF_ug_r9 : cFastB 109 109 51 440 109 109 = 3068 := by decide +kernel
private theorem root_ug_r9 : Nat.sqrt 3068 = 55 := by decide +kernel
private theorem cm_ug_r9 : buildCMid 109 109 51 440 (nmin (331 + 1) 109) 0 = cML_ug_r9 := by decide +kernel
private theorem rl_ug_r9 : buildRInf 14 3068 200 1 = rIL_ug_r9 := by decide +kernel
private theorem ug_r9_0 : pluckerChunk 331 109 109 51 440 14 55 cML_ug_r9 rIL_ug_r9 3068 26 523 0 0 = (528850, 8896810) := by decide +kernel
private theorem ug_r9_1 : pluckerChunk 331 109 109 51 440 14 55 cML_ug_r9 rIL_ug_r9 3068 26 497 528850 8896810 = (3748950, 71257803) := by decide +kernel
private theorem ug_r9_2 : pluckerChunk 331 109 109 51 440 14 55 cML_ug_r9 rIL_ug_r9 3068 26 471 3748950 71257803 = (11806769, 250542014) := by decide +kernel
private theorem ug_r9_3 : pluckerChunk 331 109 109 51 440 14 55 cML_ug_r9 rIL_ug_r9 3068 26 445 11806769 250542014 = (26429881, 620016578) := by decide +kernel
private theorem ug_r9_4 : pluckerChunk 331 109 109 51 440 14 55 cML_ug_r9 rIL_ug_r9 3068 26 419 26429881 620016578 = (45826176, 1252036112) := by decide +kernel
private theorem ug_r9_5 : pluckerChunk 331 109 109 51 440 14 55 cML_ug_r9 rIL_ug_r9 3068 26 393 45826176 1252036112 = (63835441, 2184632865) := by decide +kernel
private theorem ug_r9_6 : pluckerChunk 331 109 109 51 440 14 55 cML_ug_r9 rIL_ug_r9 3068 26 367 63835441 2184632865 = (79936080, 3399606160) := by decide +kernel
private theorem ug_r9_7 : pluckerChunk 331 109 109 51 440 14 55 cML_ug_r9 rIL_ug_r9 3068 26 341 79936080 3399606160 = (93978264, 4820563386) := by decide +kernel
private theorem ug_r9_8 : pluckerChunk 331 109 109 51 440 14 55 cML_ug_r9 rIL_ug_r9 3068 26 315 93978264 4820563386 = (105946480, 6342264892) := by decide +kernel
private theorem ug_r9_9 : pluckerChunk 331 109 109 51 440 14 55 cML_ug_r9 rIL_ug_r9 3068 26 289 105946480 6342264892 = (115840728, 7856864342) := by decide +kernel
private theorem ug_r9_10 : pluckerChunk 331 109 109 51 440 14 55 cML_ug_r9 rIL_ug_r9 3068 26 263 115840728 7856864342 = (123661008, 9256515400) := by decide +kernel
private theorem ug_r9_11 : pluckerChunk 331 109 109 51 440 14 55 cML_ug_r9 rIL_ug_r9 3068 26 237 123661008 9256515400 = (129407320, 10433371730) := by decide +kernel
private theorem ug_r9_12 : pluckerChunk 331 109 109 51 440 14 55 cML_ug_r9 rIL_ug_r9 3068 26 211 129407320 10433371730 = (133091749, 11282493232) := by decide +kernel
private theorem ug_r9_13 : pluckerChunk 331 109 109 51 440 14 55 cML_ug_r9 rIL_ug_r9 3068 26 185 133091749 11282493232 = (134936644, 11755019182) := by decide +kernel
private theorem ug_r9_14 : pluckerChunk 331 109 109 51 440 14 55 cML_ug_r9 rIL_ug_r9 3068 26 159 134936644 11755019182 = (135489703, 11911281301) := by decide +kernel
private theorem ug_r9_15 : pluckerChunk 331 109 109 51 440 14 55 cML_ug_r9 rIL_ug_r9 3068 26 133 135489703 11911281301 = (135517304, 11919821034) := by decide +kernel
private theorem ug_r9_16 : pluckerChunk 331 109 109 51 440 14 55 cML_ug_r9 rIL_ug_r9 3068 26 107 135517304 11919821034 = (135517304, 11919821034) := by decide +kernel
private theorem ug_r9_17 : pluckerChunk 331 109 109 51 440 14 55 cML_ug_r9 rIL_ug_r9 3068 26 81 135517304 11919821034 = (135517304, 11919821034) := by decide +kernel
private theorem ug_r9_18 : pluckerChunk 331 109 109 51 440 14 55 cML_ug_r9 rIL_ug_r9 3068 26 55 135517304 11919821034 = (135517304, 11919821034) := by decide +kernel
private theorem ug_r9_19 : pluckerChunk 331 109 109 51 440 14 55 cML_ug_r9 rIL_ug_r9 3068 26 29 135517304 11919821034 = (135517304, 11919821034) := by decide +kernel
private theorem ug_r9_20 : pluckerChunk 331 109 109 51 440 14 55 cML_ug_r9 rIL_ug_r9 3068 26 3 135517304 11919821034 = (135517304, 11919821034) := by decide +kernel
private theorem ug_r9_21 : pluckerChunk 331 109 109 51 440 14 55 cML_ug_r9 rIL_ug_r9 3068 3 0 135517304 11919821034 = (135517304, 11919821034) := by decide +kernel
private theorem ug_r9 : pluckerUGFast 331 109 109 51 440 14 = (135517304, 11919821034) := by
  apply pluckerUGFast_of_chunk cMF_ug_r9 root_ug_r9 cm_ug_r9 rl_ug_r9
  rw [show 109 + 440 = 26 + 523 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_0]
  rw [show 523 = 26 + 497 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_1]
  rw [show 497 = 26 + 471 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_2]
  rw [show 471 = 26 + 445 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_3]
  rw [show 445 = 26 + 419 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_4]
  rw [show 419 = 26 + 393 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_5]
  rw [show 393 = 26 + 367 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_6]
  rw [show 367 = 26 + 341 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_7]
  rw [show 341 = 26 + 315 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_8]
  rw [show 315 = 26 + 289 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_9]
  rw [show 289 = 26 + 263 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_10]
  rw [show 263 = 26 + 237 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_11]
  rw [show 237 = 26 + 211 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_12]
  rw [show 211 = 26 + 185 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_13]
  rw [show 185 = 26 + 159 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_14]
  rw [show 159 = 26 + 133 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_15]
  rw [show 133 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_16]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_17]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_18]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_19]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_20]
  exact ug_r9_21
private theorem r9 : rowCheck 876 1180 1 ⟨244,331,109,109,51,14,5776⟩ = true :=
  rowCheck_of_vals stats_r9 rank_r9 ug_r9 (by decide +kernel)

private theorem stats_r10 : triStatsFast 133 43 43 20 = (56700, 4358760, 1570170) := by decide +kernel
private theorem rank_r10_0 : triRankChunk 98 43 43 20 70 64 0 = 405666 := by decide +kernel
private theorem rank_r10_1 : triRankChunk 98 43 43 20 64 0 405666 = 1621305 := by decide +kernel
private theorem rank_r10 : triRankFastB 98 133 43 43 20 = 1621305 := by
  apply triRankFastB_of_chunk
  rw [show 133 + 1 = 70 + 64 by decide, triRankChunk_add, Nat.zero_add, rank_r10_0]
  exact rank_r10_1
private def cML_ug_r10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 314, 333, 351, 368, 384, 399, 413, 426, 438, 449, 459, 468, 476, 483, 489, 494, 498, 501, 503]
private def rIL_ug_r10 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497]
private theorem cMF_ug_r10 : cFastB 43 43 20 176 43 43 = 504 := by decide +kernel
private theorem root_ug_r10 : Nat.sqrt 504 = 22 := by decide +kernel
private theorem cm_ug_r10 : buildCMid 43 43 20 176 (nmin (133 + 1) 43) 0 = cML_ug_r10 := by decide +kernel
private theorem rl_ug_r10 : buildRInf 2 504 200 1 = rIL_ug_r10 := by decide +kernel
private theorem ug_r10_0 : pluckerChunk 133 43 43 20 176 2 22 cML_ug_r10 rIL_ug_r10 504 26 193 0 0 = (207256, 1002532) := by decide +kernel
private theorem ug_r10_1 : pluckerChunk 133 43 43 20 176 2 22 cML_ug_r10 rIL_ug_r10 504 26 167 207256 1002532 = (1289346, 9700719) := by decide +kernel
private theorem ug_r10_2 : pluckerChunk 133 43 43 20 176 2 22 cML_ug_r10 rIL_ug_r10 504 26 141 1289346 9700719 = (2474546, 35296644) := by decide +kernel
private theorem ug_r10_3 : pluckerChunk 133 43 43 20 176 2 22 cML_ug_r10 rIL_ug_r10 504 26 115 2474546 35296644 = (3335167, 74731131) := by decide +kernel
private theorem ug_r10_4 : pluckerChunk 133 43 43 20 176 2 22 cML_ug_r10 rIL_ug_r10 504 26 89 3335167 74731131 = (3855089, 111730379) := by decide +kernel
private theorem ug_r10_5 : pluckerChunk 133 43 43 20 176 2 22 cML_ug_r10 rIL_ug_r10 504 26 63 3855089 111730379 = (4048095, 130077747) := by decide +kernel
private theorem ug_r10_6 : pluckerChunk 133 43 43 20 176 2 22 cML_ug_r10 rIL_ug_r10 504 26 37 4048095 130077747 = (4060471, 131515470) := by decide +kernel
private theorem ug_r10_7 : pluckerChunk 133 43 43 20 176 2 22 cML_ug_r10 rIL_ug_r10 504 26 11 4060471 131515470 = (4060471, 131515470) := by decide +kernel
private theorem ug_r10_8 : pluckerChunk 133 43 43 20 176 2 22 cML_ug_r10 rIL_ug_r10 504 11 0 4060471 131515470 = (4060471, 131515470) := by decide +kernel
private theorem ug_r10 : pluckerUGFast 133 43 43 20 176 2 = (4060471, 131515470) := by
  apply pluckerUGFast_of_chunk cMF_ug_r10 root_ug_r10 cm_ug_r10 rl_ug_r10
  rw [show 43 + 176 = 26 + 193 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_0]
  rw [show 193 = 26 + 167 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_1]
  rw [show 167 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_2]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_3]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_4]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_5]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_6]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_7]
  exact ug_r10_8
private theorem r10 : rowCheck 876 1180 2 ⟨98,133,43,43,20,2,122⟩ = true :=
  rowCheck_of_vals stats_r10 rank_r10 ug_r10 (by decide +kernel)

private theorem stats_w4_stage0 : triStatsFast 204 65 65 29 = (191475, 22537070, 8014240) := by decide +kernel
private theorem rank_w4_stage0_0 : triRankChunk 150 65 65 29 70 135 0 = 555908 := by decide +kernel
private theorem rank_w4_stage0_1 : triRankChunk 150 65 65 29 70 65 555908 = 4575010 := by decide +kernel
private theorem rank_w4_stage0_2 : triRankChunk 150 65 65 29 65 0 4575010 = 8350490 := by decide +kernel
private theorem rank_w4_stage0 : triRankFastB 150 204 65 65 29 = 8350490 := by
  apply triRankFastB_of_chunk
  rw [show 204 + 1 = 70 + 135 by decide, triRankChunk_add, Nat.zero_add, rank_w4_stage0_0]
  rw [show 135 = 70 + 65 by decide, triRankChunk_add, Nat.zero_add, rank_w4_stage0_1]
  exact rank_w4_stage0_2
private def cML_ug_w4_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 704, 732, 759, 785, 810, 834, 857, 879, 900, 920, 939, 957, 974, 990, 1005, 1019, 1032, 1044, 1055, 1065, 1074, 1082, 1089, 1095, 1100, 1104, 1107, 1109]
private def rIL_ug_w4_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083]
private theorem cMF_ug_w4_stage0 : cFastB 65 65 29 269 65 65 = 1110 := by decide +kernel
private theorem root_ug_w4_stage0 : Nat.sqrt 1110 = 33 := by decide +kernel
private theorem cm_ug_w4_stage0 : buildCMid 65 65 29 269 (nmin (204 + 1) 65) 0 = cML_ug_w4_stage0 := by decide +kernel
private theorem rl_ug_w4_stage0 : buildRInf 39 1110 200 1 = rIL_ug_w4_stage0 := by decide +kernel
private theorem ug_w4_stage0_0 : pluckerChunk 204 65 65 29 269 39 33 cML_ug_w4_stage0 rIL_ug_w4_stage0 1110 26 308 0 0 = (266042, 11129068) := by decide +kernel
private theorem ug_w4_stage0_1 : pluckerChunk 204 65 65 29 269 39 33 cML_ug_w4_stage0 rIL_ug_w4_stage0 1110 26 282 266042 11129068 = (1810494, 79748313) := by decide +kernel
private theorem ug_w4_stage0_2 : pluckerChunk 204 65 65 29 269 39 33 cML_ug_w4_stage0 rIL_ug_w4_stage0 1110 26 256 1810494 79748313 = (5048555, 242669490) := by decide +kernel
private theorem ug_w4_stage0_3 : pluckerChunk 204 65 65 29 269 39 33 cML_ug_w4_stage0 rIL_ug_w4_stage0 1110 26 230 5048555 242669490 = (7924311, 452092665) := by decide +kernel
private theorem ug_w4_stage0_4 : pluckerChunk 204 65 65 29 269 39 33 cML_ug_w4_stage0 rIL_ug_w4_stage0 1110 26 204 7924311 452092665 = (10049707, 662108692) := by decide +kernel
private theorem ug_w4_stage0_5 : pluckerChunk 204 65 65 29 269 39 33 cML_ug_w4_stage0 rIL_ug_w4_stage0 1110 26 178 10049707 662108692 = (11424743, 833698851) := by decide +kernel
private theorem ug_w4_stage0_6 : pluckerChunk 204 65 65 29 269 39 33 cML_ug_w4_stage0 rIL_ug_w4_stage0 1110 26 152 11424743 833698851 = (12054639, 928616636) := by decide +kernel
private theorem ug_w4_stage0_7 : pluckerChunk 204 65 65 29 269 39 33 cML_ug_w4_stage0 rIL_ug_w4_stage0 1110 26 126 12054639 928616636 = (12136501, 942987925) := by decide +kernel
private theorem ug_w4_stage0_8 : pluckerChunk 204 65 65 29 269 39 33 cML_ug_w4_stage0 rIL_ug_w4_stage0 1110 26 100 12136501 942987925 = (12136501, 942987925) := by decide +kernel
private theorem ug_w4_stage0_9 : pluckerChunk 204 65 65 29 269 39 33 cML_ug_w4_stage0 rIL_ug_w4_stage0 1110 26 74 12136501 942987925 = (12136501, 942987925) := by decide +kernel
private theorem ug_w4_stage0_10 : pluckerChunk 204 65 65 29 269 39 33 cML_ug_w4_stage0 rIL_ug_w4_stage0 1110 26 48 12136501 942987925 = (12136501, 942987925) := by decide +kernel
private theorem ug_w4_stage0_11 : pluckerChunk 204 65 65 29 269 39 33 cML_ug_w4_stage0 rIL_ug_w4_stage0 1110 26 22 12136501 942987925 = (12136501, 942987925) := by decide +kernel
private theorem ug_w4_stage0_12 : pluckerChunk 204 65 65 29 269 39 33 cML_ug_w4_stage0 rIL_ug_w4_stage0 1110 22 0 12136501 942987925 = (12136501, 942987925) := by decide +kernel
private theorem ug_w4_stage0 : pluckerUGFast 204 65 65 29 269 39 = (12136501, 942987925) := by
  apply pluckerUGFast_of_chunk cMF_ug_w4_stage0 root_ug_w4_stage0 cm_ug_w4_stage0 rl_ug_w4_stage0
  rw [show 65 + 269 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, ug_w4_stage0_0]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, ug_w4_stage0_1]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, ug_w4_stage0_2]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, ug_w4_stage0_3]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, ug_w4_stage0_4]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, ug_w4_stage0_5]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, ug_w4_stage0_6]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, ug_w4_stage0_7]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, ug_w4_stage0_8]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, ug_w4_stage0_9]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, ug_w4_stage0_10]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, ug_w4_stage0_11]
  exact ug_w4_stage0_12
private def cML_other_w4_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 704, 732, 759, 785, 810, 834, 857, 879, 900, 920, 939, 957, 974, 990, 1005, 1019, 1032, 1044, 1055, 1065, 1074, 1082, 1089, 1095, 1100, 1104, 1107, 1109]
private def rIL_other_w4_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696, 729, 762, 796, 830, 865, 900, 936, 972, 1009, 1046, 1084]
private theorem cMF_other_w4_stage0 : cFastB 65 65 29 269 65 65 = 1110 := by decide +kernel
private theorem root_other_w4_stage0 : Nat.sqrt 1110 = 33 := by decide +kernel
private theorem cm_other_w4_stage0 : buildCMid 65 65 29 269 (nmin (204 + 1) 65) 0 = cML_other_w4_stage0 := by decide +kernel
private theorem rl_other_w4_stage0 : buildRInf 15 1110 200 1 = rIL_other_w4_stage0 := by decide +kernel
private theorem other_w4_stage0_0 : pluckerChunk 204 65 65 29 269 15 33 cML_other_w4_stage0 rIL_other_w4_stage0 1110 26 308 0 0 = (307538, 5483260) := by decide +kernel
private theorem other_w4_stage0_1 : pluckerChunk 204 65 65 29 269 15 33 cML_other_w4_stage0 rIL_other_w4_stage0 1110 26 282 307538 5483260 = (2116566, 42408609) := by decide +kernel
private theorem other_w4_stage0_2 : pluckerChunk 204 65 65 29 269 15 33 cML_other_w4_stage0 rIL_other_w4_stage0 1110 26 256 2116566 42408609 = (5999682, 141966311) := by decide +kernel
private theorem other_w4_stage0_3 : pluckerChunk 204 65 65 29 269 15 33 cML_other_w4_stage0 rIL_other_w4_stage0 1110 26 230 5999682 141966311 = (9642496, 309901074) := by decide +kernel
private theorem other_w4_stage0_4 : pluckerChunk 204 65 65 29 269 15 33 cML_other_w4_stage0 rIL_other_w4_stage0 1110 26 204 9642496 309901074 = (12538064, 518129445) := by decide +kernel
private theorem other_w4_stage0_5 : pluckerChunk 204 65 65 29 269 15 33 cML_other_w4_stage0 rIL_other_w4_stage0 1110 26 178 12538064 518129445 = (14683272, 727980892) := by decide +kernel
private theorem other_w4_stage0_6 : pluckerChunk 204 65 65 29 269 15 33 cML_other_w4_stage0 rIL_other_w4_stage0 1110 26 152 14683272 727980892 = (16078120, 900436695) := by decide +kernel
private theorem other_w4_stage0_7 : pluckerChunk 204 65 65 29 269 15 33 cML_other_w4_stage0 rIL_other_w4_stage0 1110 26 126 16078120 900436695 = (16730748, 997737431) := by decide +kernel
private theorem other_w4_stage0_8 : pluckerChunk 204 65 65 29 269 15 33 cML_other_w4_stage0 rIL_other_w4_stage0 1110 26 100 16730748 997737431 = (16841560, 1016959872) := by decide +kernel
private theorem other_w4_stage0_9 : pluckerChunk 204 65 65 29 269 15 33 cML_other_w4_stage0 rIL_other_w4_stage0 1110 26 74 16841560 1016959872 = (16841560, 1016959872) := by decide +kernel
private theorem other_w4_stage0_10 : pluckerChunk 204 65 65 29 269 15 33 cML_other_w4_stage0 rIL_other_w4_stage0 1110 26 48 16841560 1016959872 = (16841560, 1016959872) := by decide +kernel
private theorem other_w4_stage0_11 : pluckerChunk 204 65 65 29 269 15 33 cML_other_w4_stage0 rIL_other_w4_stage0 1110 26 22 16841560 1016959872 = (16841560, 1016959872) := by decide +kernel
private theorem other_w4_stage0_12 : pluckerChunk 204 65 65 29 269 15 33 cML_other_w4_stage0 rIL_other_w4_stage0 1110 22 0 16841560 1016959872 = (16841560, 1016959872) := by decide +kernel
private theorem other_w4_stage0 : pluckerUGFast 204 65 65 29 269 15 = (16841560, 1016959872) := by
  apply pluckerUGFast_of_chunk cMF_other_w4_stage0 root_other_w4_stage0 cm_other_w4_stage0 rl_other_w4_stage0
  rw [show 65 + 269 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, other_w4_stage0_0]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, other_w4_stage0_1]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, other_w4_stage0_2]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, other_w4_stage0_3]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, other_w4_stage0_4]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, other_w4_stage0_5]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, other_w4_stage0_6]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, other_w4_stage0_7]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, other_w4_stage0_8]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, other_w4_stage0_9]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, other_w4_stage0_10]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, other_w4_stage0_11]
  exact other_w4_stage0_12
theorem w4_stage0 : skewCheck 876 1180 25000 15 ⟨150,204,65,65,29,39,159⟩ = true :=
  skewCheck_of_vals stats_w4_stage0 rank_w4_stage0 other_w4_stage0 ug_w4_stage0 (by decide +kernel)

private theorem stats_w4_stage1 : triStatsFast 189 60 60 27 = (152320, 16602166, 5887532) := by decide +kernel
private theorem rank_w4_stage1_0 : triRankChunk 139 60 60 27 70 120 0 = 516523 := by decide +kernel
private theorem rank_w4_stage1_1 : triRankChunk 139 60 60 27 70 50 516523 = 4174020 := by decide +kernel
private theorem rank_w4_stage1_2 : triRankChunk 139 60 60 27 50 0 4174020 = 6164459 := by decide +kernel
private theorem rank_w4_stage1 : triRankFastB 139 189 60 60 27 = 6164459 := by
  apply triRankFastB_of_chunk
  rw [show 189 + 1 = 70 + 120 by decide, triRankChunk_add, Nat.zero_add, rank_w4_stage1_0]
  rw [show 120 = 70 + 50 by decide, triRankChunk_add, Nat.zero_add, rank_w4_stage1_1]
  exact rank_w4_stage1_2
private def cML_ug_w4_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 601, 627, 652, 676, 699, 721, 742, 762, 781, 799, 816, 832, 847, 861, 874, 886, 897, 907, 916, 924, 931, 937, 942, 946, 949, 951]
private def rIL_ug_w4_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 546, 585, 625, 665, 706, 747, 789, 831, 874, 917]
private theorem cMF_ug_w4_stage1 : cFastB 60 60 27 249 60 60 = 952 := by decide +kernel
private theorem root_ug_w4_stage1 : Nat.sqrt 952 = 30 := by decide +kernel
private theorem cm_ug_w4_stage1 : buildCMid 60 60 27 249 (nmin (189 + 1) 60) 0 = cML_ug_w4_stage1 := by decide +kernel
private theorem rl_ug_w4_stage1 : buildRInf 25 952 200 1 = rIL_ug_w4_stage1 := by decide +kernel
private theorem ug_w4_stage1_0 : pluckerChunk 189 60 60 27 249 25 30 cML_ug_w4_stage1 rIL_ug_w4_stage1 952 26 283 0 0 = (264313, 7356390) := by decide +kernel
private theorem ug_w4_stage1_1 : pluckerChunk 189 60 60 27 249 25 30 cML_ug_w4_stage1 rIL_ug_w4_stage1 952 26 257 264313 7356390 = (1797741, 54019194) := by decide +kernel
private theorem ug_w4_stage1_2 : pluckerChunk 189 60 60 27 249 25 30 cML_ug_w4_stage1 rIL_ug_w4_stage1 952 26 231 1797741 54019194 = (4696783, 165690837) := by decide +kernel
private theorem ug_w4_stage1_3 : pluckerChunk 189 60 60 27 249 25 30 cML_ug_w4_stage1 rIL_ug_w4_stage1 952 26 205 4696783 165690837 = (7096713, 316662827) := by decide +kernel
private theorem ug_w4_stage1_4 : pluckerChunk 189 60 60 27 249 25 30 cML_ug_w4_stage1 rIL_ug_w4_stage1 952 26 179 7096713 316662827 = (8853091, 472730505) := by decide +kernel
private theorem ug_w4_stage1_5 : pluckerChunk 189 60 60 27 249 25 30 cML_ug_w4_stage1 rIL_ug_w4_stage1 952 26 153 8853091 472730505 = (9965917, 600429167) := by decide +kernel
private theorem ug_w4_stage1_6 : pluckerChunk 189 60 60 27 249 25 30 cML_ug_w4_stage1 rIL_ug_w4_stage1 952 26 127 9965917 600429167 = (10441752, 667218979) := by decide +kernel
private theorem ug_w4_stage1_7 : pluckerChunk 189 60 60 27 249 25 30 cML_ug_w4_stage1 rIL_ug_w4_stage1 952 26 101 10441752 667218979 = (10487562, 674761933) := by decide +kernel
private theorem ug_w4_stage1_8 : pluckerChunk 189 60 60 27 249 25 30 cML_ug_w4_stage1 rIL_ug_w4_stage1 952 26 75 10487562 674761933 = (10487562, 674761933) := by decide +kernel
private theorem ug_w4_stage1_9 : pluckerChunk 189 60 60 27 249 25 30 cML_ug_w4_stage1 rIL_ug_w4_stage1 952 26 49 10487562 674761933 = (10487562, 674761933) := by decide +kernel
private theorem ug_w4_stage1_10 : pluckerChunk 189 60 60 27 249 25 30 cML_ug_w4_stage1 rIL_ug_w4_stage1 952 26 23 10487562 674761933 = (10487562, 674761933) := by decide +kernel
private theorem ug_w4_stage1_11 : pluckerChunk 189 60 60 27 249 25 30 cML_ug_w4_stage1 rIL_ug_w4_stage1 952 23 0 10487562 674761933 = (10487562, 674761933) := by decide +kernel
private theorem ug_w4_stage1 : pluckerUGFast 189 60 60 27 249 25 = (10487562, 674761933) := by
  apply pluckerUGFast_of_chunk cMF_ug_w4_stage1 root_ug_w4_stage1 cm_ug_w4_stage1 rl_ug_w4_stage1
  rw [show 60 + 249 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, ug_w4_stage1_0]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, ug_w4_stage1_1]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, ug_w4_stage1_2]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, ug_w4_stage1_3]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, ug_w4_stage1_4]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, ug_w4_stage1_5]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, ug_w4_stage1_6]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, ug_w4_stage1_7]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, ug_w4_stage1_8]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, ug_w4_stage1_9]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, ug_w4_stage1_10]
  exact ug_w4_stage1_11
private def cML_other_w4_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 601, 627, 652, 676, 699, 721, 742, 762, 781, 799, 816, 832, 847, 861, 874, 886, 897, 907, 916, 924, 931, 937, 942, 946, 949, 951]
private def rIL_other_w4_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713, 751, 789, 828, 867, 907, 947]
private theorem cMF_other_w4_stage1 : cFastB 60 60 27 249 60 60 = 952 := by decide +kernel
private theorem root_other_w4_stage1 : Nat.sqrt 952 = 30 := by decide +kernel
private theorem cm_other_w4_stage1 : buildCMid 60 60 27 249 (nmin (189 + 1) 60) 0 = cML_other_w4_stage1 := by decide +kernel
private theorem rl_other_w4_stage1 : buildRInf 21 952 200 1 = rIL_other_w4_stage1 := by decide +kernel
private theorem other_w4_stage1_0 : pluckerChunk 189 60 60 27 249 21 30 cML_other_w4_stage1 rIL_other_w4_stage1 952 26 283 0 0 = (271229, 6463834) := by decide +kernel
private theorem other_w4_stage1_1 : pluckerChunk 189 60 60 27 249 21 30 cML_other_w4_stage1 rIL_other_w4_stage1 952 26 257 271229 6463834 = (1848753, 48152994) := by decide +kernel
private theorem other_w4_stage1_2 : pluckerChunk 189 60 60 27 249 21 30 cML_other_w4_stage1 rIL_other_w4_stage1 952 26 231 1848753 48152994 = (4847766, 151056734) := by decide +kernel
private theorem other_w4_stage1_3 : pluckerChunk 189 60 60 27 249 21 30 cML_other_w4_stage1 rIL_other_w4_stage1 952 26 205 4847766 151056734 = (7356844, 297759992) := by decide +kernel
private theorem other_w4_stage1_4 : pluckerChunk 189 60 60 27 249 21 30 cML_other_w4_stage1 rIL_other_w4_stage1 952 26 179 7356844 297759992 = (9222370, 455234634) := by decide +kernel
private theorem other_w4_stage1_5 : pluckerChunk 189 60 60 27 249 21 30 cML_other_w4_stage1 rIL_other_w4_stage1 952 26 153 9222370 455234634 = (10444344, 590015956) := by decide +kernel
private theorem other_w4_stage1_6 : pluckerChunk 189 60 60 27 249 21 30 cML_other_w4_stage1 rIL_other_w4_stage1 952 26 127 10444344 590015956 = (11025167, 668965644) := by decide +kernel
private theorem other_w4_stage1_7 : pluckerChunk 189 60 60 27 249 21 30 cML_other_w4_stage1 rIL_other_w4_stage1 952 26 101 11025167 668965644 = (11112755, 683000275) := by decide +kernel
private theorem other_w4_stage1_8 : pluckerChunk 189 60 60 27 249 21 30 cML_other_w4_stage1 rIL_other_w4_stage1 952 26 75 11112755 683000275 = (11112755, 683000275) := by decide +kernel
private theorem other_w4_stage1_9 : pluckerChunk 189 60 60 27 249 21 30 cML_other_w4_stage1 rIL_other_w4_stage1 952 26 49 11112755 683000275 = (11112755, 683000275) := by decide +kernel
private theorem other_w4_stage1_10 : pluckerChunk 189 60 60 27 249 21 30 cML_other_w4_stage1 rIL_other_w4_stage1 952 26 23 11112755 683000275 = (11112755, 683000275) := by decide +kernel
private theorem other_w4_stage1_11 : pluckerChunk 189 60 60 27 249 21 30 cML_other_w4_stage1 rIL_other_w4_stage1 952 23 0 11112755 683000275 = (11112755, 683000275) := by decide +kernel
private theorem other_w4_stage1 : pluckerUGFast 189 60 60 27 249 21 = (11112755, 683000275) := by
  apply pluckerUGFast_of_chunk cMF_other_w4_stage1 root_other_w4_stage1 cm_other_w4_stage1 rl_other_w4_stage1
  rw [show 60 + 249 = 26 + 283 by decide, pluckerChunk_add, Nat.zero_add, other_w4_stage1_0]
  rw [show 283 = 26 + 257 by decide, pluckerChunk_add, Nat.zero_add, other_w4_stage1_1]
  rw [show 257 = 26 + 231 by decide, pluckerChunk_add, Nat.zero_add, other_w4_stage1_2]
  rw [show 231 = 26 + 205 by decide, pluckerChunk_add, Nat.zero_add, other_w4_stage1_3]
  rw [show 205 = 26 + 179 by decide, pluckerChunk_add, Nat.zero_add, other_w4_stage1_4]
  rw [show 179 = 26 + 153 by decide, pluckerChunk_add, Nat.zero_add, other_w4_stage1_5]
  rw [show 153 = 26 + 127 by decide, pluckerChunk_add, Nat.zero_add, other_w4_stage1_6]
  rw [show 127 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, other_w4_stage1_7]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, other_w4_stage1_8]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, other_w4_stage1_9]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, other_w4_stage1_10]
  exact other_w4_stage1_11
theorem w4_stage1 : skewCheck 876 1180 25000 21 ⟨139,189,60,60,27,25,181⟩ = true :=
  skewCheck_of_vals stats_w4_stage1 rank_w4_stage1 other_w4_stage1 ug_w4_stage1 (by decide +kernel)

private theorem stats_w4_stage2 : triStatsFast 191 60 60 27 = (154224, 16964878, 5963048) := by decide +kernel
private theorem rank_w4_stage2_0 : triRankChunk 140 60 60 27 70 122 0 = 494237 := by decide +kernel
private theorem rank_w4_stage2_1 : triRankChunk 140 60 60 27 70 52 494237 = 4098099 := by decide +kernel
private theorem rank_w4_stage2_2 : triRankChunk 140 60 60 27 52 0 4098099 = 6269251 := by decide +kernel
private theorem rank_w4_stage2 : triRankFastB 140 191 60 60 27 = 6269251 := by
  apply triRankFastB_of_chunk
  rw [show 191 + 1 = 70 + 122 by decide, triRankChunk_add, Nat.zero_add, rank_w4_stage2_0]
  rw [show 122 = 70 + 52 by decide, triRankChunk_add, Nat.zero_add, rank_w4_stage2_1]
  exact rank_w4_stage2_2
private def cML_ug_w4_stage2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 601, 627, 652, 676, 699, 721, 742, 762, 781, 799, 816, 832, 847, 861, 874, 886, 897, 907, 916, 924, 931, 937, 942, 946, 949, 951]
private def rIL_ug_w4_stage2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597, 630, 663, 697, 731, 766, 801, 837, 873, 910, 947]
private theorem cMF_ug_w4_stage2 : cFastB 60 60 27 251 60 60 = 952 := by decide +kernel
private theorem root_ug_w4_stage2 : Nat.sqrt 952 = 30 := by decide +kernel
private theorem cm_ug_w4_stage2 : buildCMid 60 60 27 251 (nmin (191 + 1) 60) 0 = cML_ug_w4_stage2 := by decide +kernel
private theorem rl_ug_w4_stage2 : buildRInf 17 952 200 1 = rIL_ug_w4_stage2 := by decide +kernel
private theorem ug_w4_stage2_0 : pluckerChunk 191 60 60 27 251 17 30 cML_ug_w4_stage2 rIL_ug_w4_stage2 952 26 285 0 0 = (281603, 5584466) := by decide +kernel
private theorem ug_w4_stage2_1 : pluckerChunk 191 60 60 27 251 17 30 cML_ug_w4_stage2 rIL_ug_w4_stage2 952 26 259 281603 5584466 = (1925271, 42439056) := by decide +kernel
private theorem ug_w4_stage2_2 : pluckerChunk 191 60 60 27 251 17 30 cML_ug_w4_stage2 rIL_ug_w4_stage2 952 26 233 1925271 42439056 = (5074921, 136856825) := by decide +kernel
private theorem ug_w4_stage2_3 : pluckerChunk 191 60 60 27 251 17 30 cML_ug_w4_stage2 rIL_ug_w4_stage2 952 26 207 5074921 136856825 = (7752528, 280409286) := by decide +kernel
private theorem ug_w4_stage2_4 : pluckerChunk 191 60 60 27 251 17 30 cML_ug_w4_stage2 rIL_ug_w4_stage2 952 26 181 7752528 280409286 = (9786612, 442208378) := by decide +kernel
private theorem ug_w4_stage2_5 : pluckerChunk 191 60 60 27 251 17 30 cML_ug_w4_stage2 rIL_ug_w4_stage2 952 26 155 9786612 442208378 = (11177144, 588792062) := by decide +kernel
private theorem ug_w4_stage2_6 : pluckerChunk 191 60 60 27 251 17 30 cML_ug_w4_stage2 rIL_ug_w4_stage2 952 26 129 11177144 588792062 = (11924380, 686728386) := by decide +kernel
private theorem ug_w4_stage2_7 : pluckerChunk 191 60 60 27 251 17 30 cML_ug_w4_stage2 rIL_ug_w4_stage2 952 26 103 11924380 686728386 = (12108013, 715342958) := by decide +kernel
private theorem ug_w4_stage2_8 : pluckerChunk 191 60 60 27 251 17 30 cML_ug_w4_stage2 rIL_ug_w4_stage2 952 26 77 12108013 715342958 = (12109402, 715595198) := by decide +kernel
private theorem ug_w4_stage2_9 : pluckerChunk 191 60 60 27 251 17 30 cML_ug_w4_stage2 rIL_ug_w4_stage2 952 26 51 12109402 715595198 = (12109402, 715595198) := by decide +kernel
private theorem ug_w4_stage2_10 : pluckerChunk 191 60 60 27 251 17 30 cML_ug_w4_stage2 rIL_ug_w4_stage2 952 26 25 12109402 715595198 = (12109402, 715595198) := by decide +kernel
private theorem ug_w4_stage2_11 : pluckerChunk 191 60 60 27 251 17 30 cML_ug_w4_stage2 rIL_ug_w4_stage2 952 25 0 12109402 715595198 = (12109402, 715595198) := by decide +kernel
private theorem ug_w4_stage2 : pluckerUGFast 191 60 60 27 251 17 = (12109402, 715595198) := by
  apply pluckerUGFast_of_chunk cMF_ug_w4_stage2 root_ug_w4_stage2 cm_ug_w4_stage2 rl_ug_w4_stage2
  rw [show 60 + 251 = 26 + 285 by decide, pluckerChunk_add, Nat.zero_add, ug_w4_stage2_0]
  rw [show 285 = 26 + 259 by decide, pluckerChunk_add, Nat.zero_add, ug_w4_stage2_1]
  rw [show 259 = 26 + 233 by decide, pluckerChunk_add, Nat.zero_add, ug_w4_stage2_2]
  rw [show 233 = 26 + 207 by decide, pluckerChunk_add, Nat.zero_add, ug_w4_stage2_3]
  rw [show 207 = 26 + 181 by decide, pluckerChunk_add, Nat.zero_add, ug_w4_stage2_4]
  rw [show 181 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, ug_w4_stage2_5]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, ug_w4_stage2_6]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, ug_w4_stage2_7]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, ug_w4_stage2_8]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, ug_w4_stage2_9]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, ug_w4_stage2_10]
  exact ug_w4_stage2_11
private def cML_other_w4_stage2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 601, 627, 652, 676, 699, 721, 742, 762, 781, 799, 816, 832, 847, 861, 874, 886, 897, 907, 916, 924, 931, 937, 942, 946, 949, 951]
private def rIL_other_w4_stage2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 866, 916]
private theorem cMF_other_w4_stage2 : cFastB 60 60 27 251 60 60 = 952 := by decide +kernel
private theorem root_other_w4_stage2 : Nat.sqrt 952 = 30 := by decide +kernel
private theorem cm_other_w4_stage2 : buildCMid 60 60 27 251 (nmin (191 + 1) 60) 0 = cML_other_w4_stage2 := by decide +kernel
private theorem rl_other_w4_stage2 : buildRInf 32 952 200 1 = rIL_other_w4_stage2 := by decide +kernel
private theorem other_w4_stage2_0 : pluckerChunk 191 60 60 27 251 32 30 cML_other_w4_stage2 rIL_other_w4_stage2 952 26 285 0 0 = (255668, 8905616) := by decide +kernel
private theorem other_w4_stage2_1 : pluckerChunk 191 60 60 27 251 32 30 cML_other_w4_stage2 rIL_other_w4_stage2 952 26 259 255668 8905616 = (1733976, 64246011) := by decide +kernel
private theorem other_w4_stage2_2 : pluckerChunk 191 60 60 27 251 32 30 cML_other_w4_stage2 rIL_other_w4_stage2 952 26 233 1733976 64246011 = (4511293, 191026680) := by decide +kernel
private theorem other_w4_stage2_3 : pluckerChunk 191 60 60 27 251 32 30 cML_other_w4_stage2 rIL_other_w4_stage2 952 26 207 4511293 191026680 = (6782367, 350290434) := by decide +kernel
private theorem other_w4_stage2_4 : pluckerChunk 191 60 60 27 251 32 30 cML_other_w4_stage2 rIL_other_w4_stage2 952 26 181 6782367 350290434 = (8409889, 506662260) := by decide +kernel
private theorem other_w4_stage2_5 : pluckerChunk 191 60 60 27 251 32 30 cML_other_w4_stage2 rIL_other_w4_stage2 952 26 155 8409889 506662260 = (9393859, 626677448) := by decide +kernel
private theorem other_w4_stage2_6 : pluckerChunk 191 60 60 27 251 32 30 cML_other_w4_stage2 rIL_other_w4_stage2 952 26 129 9393859 626677448 = (9751767, 679467123) := by decide +kernel
private theorem other_w4_stage2_7 : pluckerChunk 191 60 60 27 251 32 30 cML_other_w4_stage2 rIL_other_w4_stage2 952 26 103 9751767 679467123 = (9768125, 682286133) := by decide +kernel
private theorem other_w4_stage2_8 : pluckerChunk 191 60 60 27 251 32 30 cML_other_w4_stage2 rIL_other_w4_stage2 952 26 77 9768125 682286133 = (9768125, 682286133) := by decide +kernel
private theorem other_w4_stage2_9 : pluckerChunk 191 60 60 27 251 32 30 cML_other_w4_stage2 rIL_other_w4_stage2 952 26 51 9768125 682286133 = (9768125, 682286133) := by decide +kernel
private theorem other_w4_stage2_10 : pluckerChunk 191 60 60 27 251 32 30 cML_other_w4_stage2 rIL_other_w4_stage2 952 26 25 9768125 682286133 = (9768125, 682286133) := by decide +kernel
private theorem other_w4_stage2_11 : pluckerChunk 191 60 60 27 251 32 30 cML_other_w4_stage2 rIL_other_w4_stage2 952 25 0 9768125 682286133 = (9768125, 682286133) := by decide +kernel
private theorem other_w4_stage2 : pluckerUGFast 191 60 60 27 251 32 = (9768125, 682286133) := by
  apply pluckerUGFast_of_chunk cMF_other_w4_stage2 root_other_w4_stage2 cm_other_w4_stage2 rl_other_w4_stage2
  rw [show 60 + 251 = 26 + 285 by decide, pluckerChunk_add, Nat.zero_add, other_w4_stage2_0]
  rw [show 285 = 26 + 259 by decide, pluckerChunk_add, Nat.zero_add, other_w4_stage2_1]
  rw [show 259 = 26 + 233 by decide, pluckerChunk_add, Nat.zero_add, other_w4_stage2_2]
  rw [show 233 = 26 + 207 by decide, pluckerChunk_add, Nat.zero_add, other_w4_stage2_3]
  rw [show 207 = 26 + 181 by decide, pluckerChunk_add, Nat.zero_add, other_w4_stage2_4]
  rw [show 181 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, other_w4_stage2_5]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, other_w4_stage2_6]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, other_w4_stage2_7]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, other_w4_stage2_8]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, other_w4_stage2_9]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, other_w4_stage2_10]
  exact other_w4_stage2_11
theorem w4_stage2 : skewCheck 876 1180 25000 32 ⟨140,191,60,60,27,17,197⟩ = true :=
  skewCheck_of_vals stats_w4_stage2 rank_w4_stage2 other_w4_stage2 ug_w4_stage2 (by decide +kernel)

theorem w4_window_dimensions : windowCheck win704004 = true :=
  windowCheck_of_rows (W := win704004) (by decide) (by decide) (by decide) r0 r0 r0 r0 r0 r0 r6 r7 r8 r9 r10 r10

#print axioms w4_window_dimensions

end Koala7000.MiddleBanks
