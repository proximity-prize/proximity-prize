import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704631 : WindowCert :=
  { lo := 1761, hi := 2030
    ones := ![
    ⟨200,272,88,88,41,2,88425⟩,
    ⟨200,272,88,88,41,2,88425⟩,
    ⟨200,272,88,88,41,2,88425⟩,
    ⟨200,272,88,88,41,2,88425⟩,
    ⟨200,272,88,88,41,2,88425⟩,
    ⟨200,272,88,88,41,2,88425⟩,
    ⟨300,408,132,132,62,9,9061⟩,
    ⟨300,408,132,132,62,9,9061⟩,
    ⟨300,408,132,132,62,9,9061⟩,
    ⟨285,387,127,127,59,2,1124⟩]
    h0 := ⟨80,109,34,34,16,5,158⟩
    h1 := ⟨80,109,34,34,16,5,158⟩
    mI := 0
    skI := ⟨80,204,65,65,31,5,2⟩
    mT := 0
    skT := ⟨80,265,86,86,42,7,2⟩
    mU := 0
    skU := ⟨80,265,86,86,42,7,2⟩
  }

private theorem stats_w131_7045_row0 : triStatsFast 272 88 88 41 = (461664, 72601368, 26268151) := by decide +kernel
private theorem rank_w131_7045_row0_0 : triRankChunk 200 88 88 41 70 203 0 = 763312 := by decide +kernel
private theorem rank_w131_7045_row0_1 : triRankChunk 200 88 88 41 70 133 763312 = 6287042 := by decide +kernel
private theorem rank_w131_7045_row0_2 : triRankChunk 200 88 88 41 70 63 6287042 = 20372181 := by decide +kernel
private theorem rank_w131_7045_row0_3 : triRankChunk 200 88 88 41 63 0 20372181 = 26727588 := by decide +kernel
private theorem rank_w131_7045_row0 : triRankFastB 200 272 88 88 41 = 26727588 := by
  apply triRankFastB_of_chunk
  rw [show 272 + 1 = 70 + 203 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_row0_0]
  rw [show 203 = 70 + 133 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_row0_1]
  rw [show 133 = 70 + 63 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_row0_2]
  exact rank_w131_7045_row0_3
private def cML_ug_w131_7045_row0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 945, 987, 1029, 1071, 1113, 1155, 1196, 1236, 1275, 1313, 1350, 1386, 1421, 1455, 1488, 1520, 1551, 1581, 1610, 1638, 1665, 1691, 1716, 1740, 1763, 1785, 1806, 1826, 1845, 1863, 1880, 1896, 1911, 1925, 1938, 1950, 1961, 1971, 1980, 1988, 1995, 2001, 2006, 2010, 2013, 2015]
private def rIL_ug_w131_7045_row0 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797, 1840, 1883, 1927, 1971]
private theorem cMF_ug_w131_7045_row0 : cFastB 88 88 41 360 88 88 = 2016 := by decide +kernel
private theorem root_ug_w131_7045_row0 : Nat.sqrt 2016 = 44 := by decide +kernel
private theorem cm_ug_w131_7045_row0 : buildCMid 88 88 41 360 (nmin (272 + 1) 88) 0 = cML_ug_w131_7045_row0 := by decide +kernel
private theorem rl_ug_w131_7045_row0 : buildRInf 2 2016 200 1 = rIL_ug_w131_7045_row0 := by decide +kernel
private theorem ug_w131_7045_row0_0 : pluckerChunk 272 88 88 41 360 2 44 cML_ug_w131_7045_row0 rIL_ug_w131_7045_row0 2016 26 422 0 0 = (447587, 2159429) := by decide +kernel
private theorem ug_w131_7045_row0_1 : pluckerChunk 272 88 88 41 360 2 44 cML_ug_w131_7045_row0 rIL_ug_w131_7045_row0 2016 26 396 447587 2159429 = (3149559, 22092855) := by decide +kernel
private theorem ug_w131_7045_row0_2 : pluckerChunk 272 88 88 41 360 2 44 cML_ug_w131_7045_row0 rIL_ug_w131_7045_row0 2016 26 370 3149559 22092855 = (9839349, 90893109) := by decide +kernel
private theorem ug_w131_7045_row0_3 : pluckerChunk 272 88 88 41 360 2 44 cML_ug_w131_7045_row0 rIL_ug_w131_7045_row0 2016 26 344 9839349 90893109 = (20639590, 250222314) := by decide +kernel
private theorem ug_w131_7045_row0_4 : pluckerChunk 272 88 88 41 360 2 44 cML_ug_w131_7045_row0 rIL_ug_w131_7045_row0 2016 26 318 20639590 250222314 = (31197435, 541822852) := by decide +kernel
private theorem ug_w131_7045_row0_5 : pluckerChunk 272 88 88 41 360 2 44 cML_ug_w131_7045_row0 rIL_ug_w131_7045_row0 2016 26 292 31197435 541822852 = (40689950, 992660849) := by decide +kernel
private theorem ug_w131_7045_row0_6 : pluckerChunk 272 88 88 41 360 2 44 cML_ug_w131_7045_row0 rIL_ug_w131_7045_row0 2016 26 266 40689950 992660849 = (48878810, 1583089485) := by decide +kernel
private theorem ug_w131_7045_row0_7 : pluckerChunk 272 88 88 41 360 2 44 cML_ug_w131_7045_row0 rIL_ug_w131_7045_row0 2016 26 240 48878810 1583089485 = (55706150, 2251721397) := by decide +kernel
private theorem ug_w131_7045_row0_8 : pluckerChunk 272 88 88 41 360 2 44 cML_ug_w131_7045_row0 rIL_ug_w131_7045_row0 2016 26 214 55706150 2251721397 = (61170674, 2927856909) := by decide +kernel
private theorem ug_w131_7045_row0_9 : pluckerChunk 272 88 88 41 360 2 44 cML_ug_w131_7045_row0 rIL_ug_w131_7045_row0 2016 26 188 61170674 2927856909 = (65272382, 3540629589) := by decide +kernel
private theorem ug_w131_7045_row0_10 : pluckerChunk 272 88 88 41 360 2 44 cML_ug_w131_7045_row0 rIL_ug_w131_7045_row0 2016 26 162 65272382 3540629589 = (68014005, 4019691789) := by decide +kernel
private theorem ug_w131_7045_row0_11 : pluckerChunk 272 88 88 41 360 2 44 cML_ug_w131_7045_row0 rIL_ug_w131_7045_row0 2016 26 136 68014005 4019691789 = (69480561, 4312433993) := by decide +kernel
private theorem ug_w131_7045_row0_12 : pluckerChunk 272 88 88 41 360 2 44 cML_ug_w131_7045_row0 rIL_ug_w131_7045_row0 2016 26 110 69480561 4312433993 = (69970466, 4422438652) := by decide +kernel
private theorem ug_w131_7045_row0_13 : pluckerChunk 272 88 88 41 360 2 44 cML_ug_w131_7045_row0 rIL_ug_w131_7045_row0 2016 26 84 69970466 4422438652 = (70005470, 4431164403) := by decide +kernel
private theorem ug_w131_7045_row0_14 : pluckerChunk 272 88 88 41 360 2 44 cML_ug_w131_7045_row0 rIL_ug_w131_7045_row0 2016 26 58 70005470 4431164403 = (70005470, 4431164403) := by decide +kernel
private theorem ug_w131_7045_row0_15 : pluckerChunk 272 88 88 41 360 2 44 cML_ug_w131_7045_row0 rIL_ug_w131_7045_row0 2016 26 32 70005470 4431164403 = (70005470, 4431164403) := by decide +kernel
private theorem ug_w131_7045_row0_16 : pluckerChunk 272 88 88 41 360 2 44 cML_ug_w131_7045_row0 rIL_ug_w131_7045_row0 2016 26 6 70005470 4431164403 = (70005470, 4431164403) := by decide +kernel
private theorem ug_w131_7045_row0_17 : pluckerChunk 272 88 88 41 360 2 44 cML_ug_w131_7045_row0 rIL_ug_w131_7045_row0 2016 6 0 70005470 4431164403 = (70005470, 4431164403) := by decide +kernel
private theorem ug_w131_7045_row0 : pluckerUGFast 272 88 88 41 360 2 = (70005470, 4431164403) := by
  apply pluckerUGFast_of_chunk cMF_ug_w131_7045_row0 root_ug_w131_7045_row0 cm_ug_w131_7045_row0 rl_ug_w131_7045_row0
  rw [show 88 + 360 = 26 + 422 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row0_0]
  rw [show 422 = 26 + 396 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row0_1]
  rw [show 396 = 26 + 370 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row0_2]
  rw [show 370 = 26 + 344 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row0_3]
  rw [show 344 = 26 + 318 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row0_4]
  rw [show 318 = 26 + 292 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row0_5]
  rw [show 292 = 26 + 266 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row0_6]
  rw [show 266 = 26 + 240 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row0_7]
  rw [show 240 = 26 + 214 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row0_8]
  rw [show 214 = 26 + 188 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row0_9]
  rw [show 188 = 26 + 162 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row0_10]
  rw [show 162 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row0_11]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row0_12]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row0_13]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row0_14]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row0_15]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row0_16]
  exact ug_w131_7045_row0_17
private theorem w131_7045_row0 : rowCheck 1761 2030 1 ⟨200,272,88,88,41,2,88425⟩ = true :=
  rowCheck_of_vals stats_w131_7045_row0 rank_w131_7045_row0 ug_w131_7045_row0 (by decide +kernel)

private theorem stats_w131_7045_row6 : triStatsFast 408 132 132 62 = (1534239, 361935777, 131172699) := by decide +kernel
private theorem rank_w131_7045_row6_0 : triRankChunk 300 132 132 62 70 339 0 = 1136817 := by decide +kernel
private theorem rank_w131_7045_row6_1 : triRankChunk 300 132 132 62 70 269 1136817 = 9068171 := by decide +kernel
private theorem rank_w131_7045_row6_2 : triRankChunk 300 132 132 62 70 199 9068171 = 31380401 := by decide +kernel
private theorem rank_w131_7045_row6_3 : triRankChunk 300 132 132 62 70 129 31380401 = 74133611 := by decide +kernel
private theorem rank_w131_7045_row6_4 : triRankChunk 300 132 132 62 70 59 74133611 = 123787944 := by decide +kernel
private theorem rank_w131_7045_row6_5 : triRankChunk 300 132 132 62 59 0 123787944 = 133019379 := by decide +kernel
private theorem rank_w131_7045_row6 : triRankFastB 300 408 132 132 62 = 133019379 := by
  apply triRankFastB_of_chunk
  rw [show 408 + 1 = 70 + 339 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_row6_0]
  rw [show 339 = 70 + 269 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_row6_1]
  rw [show 269 = 70 + 199 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_row6_2]
  rw [show 199 = 70 + 129 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_row6_3]
  rw [show 129 = 70 + 59 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_row6_4]
  exact rank_w131_7045_row6_5
private def cML_ug_w131_7045_row6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2079, 2142, 2205, 2268, 2331, 2394, 2457, 2520, 2582, 2643, 2703, 2762, 2820, 2877, 2933, 2988, 3042, 3095, 3147, 3198, 3248, 3297, 3345, 3392, 3438, 3483, 3527, 3570, 3612, 3653, 3693, 3732, 3770, 3807, 3843, 3878, 3912, 3945, 3977, 4008, 4038, 4067, 4095, 4122, 4148, 4173, 4197, 4220, 4242, 4263, 4283, 4302, 4320, 4337, 4353, 4368, 4382, 4395, 4407, 4418, 4428, 4437, 4445, 4452, 4458, 4463, 4467, 4470, 4472]
private def rIL_ug_w131_7045_row6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354, 4421]
private theorem cMF_ug_w131_7045_row6 : cFastB 132 132 62 540 132 132 = 4473 := by decide +kernel
private theorem root_ug_w131_7045_row6 : Nat.sqrt 4473 = 66 := by decide +kernel
private theorem cm_ug_w131_7045_row6 : buildCMid 132 132 62 540 (nmin (408 + 1) 132) 0 = cML_ug_w131_7045_row6 := by decide +kernel
private theorem rl_ug_w131_7045_row6 : buildRInf 9 4473 200 1 = rIL_ug_w131_7045_row6 := by decide +kernel
private theorem ug_w131_7045_row6_0 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w131_7045_row6 rIL_ug_w131_7045_row6 4473 26 646 0 0 = (670628, 7927492) := by decide +kernel
private theorem ug_w131_7045_row6_1 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w131_7045_row6 rIL_ug_w131_7045_row6 4473 26 620 670628 7927492 = (4794696, 67121763) := by decide +kernel
private theorem ug_w131_7045_row6_2 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w131_7045_row6 rIL_ug_w131_7045_row6 4473 26 594 4794696 67121763 = (15239289, 246883671) := by decide +kernel
private theorem ug_w131_7045_row6_3 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w131_7045_row6 rIL_ug_w131_7045_row6 4473 26 568 15239289 246883671 = (34452597, 634662015) := by decide +kernel
private theorem ug_w131_7045_row6_4 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w131_7045_row6 rIL_ug_w131_7045_row6 4473 26 542 34452597 634662015 = (64459432, 1331978930) := by decide +kernel
private theorem ug_w131_7045_row6_5 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w131_7045_row6 rIL_ug_w131_7045_row6 4473 26 516 64459432 1331978930 = (100801563, 2441790109) := by decide +kernel
private theorem ug_w131_7045_row6_6 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w131_7045_row6 rIL_ug_w131_7045_row6 4473 26 490 100801563 2441790109 = (135294108, 4048262757) := by decide +kernel
private theorem ug_w131_7045_row6_7 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w131_7045_row6 rIL_ug_w131_7045_row6 4473 26 464 135294108 4048262757 = (167354155, 6200824970) := by decide +kernel
private theorem ug_w131_7045_row6_8 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w131_7045_row6 rIL_ug_w131_7045_row6 4473 26 438 167354155 6200824970 = (196603782, 8864350093) := by decide +kernel
private theorem ug_w131_7045_row6_9 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w131_7045_row6 rIL_ug_w131_7045_row6 4473 26 412 196603782 8864350093 = (222860042, 11928354998) := by decide +kernel
private theorem ug_w131_7045_row6_10 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w131_7045_row6 rIL_ug_w131_7045_row6 4473 26 386 222860042 11928354998 = (246092589, 15241918134) := by decide +kernel
private theorem ug_w131_7045_row6_11 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w131_7045_row6 rIL_ug_w131_7045_row6 4473 26 360 246092589 15241918134 = (266301388, 18647810702) := by decide +kernel
private theorem ug_w131_7045_row6_12 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w131_7045_row6 rIL_ug_w131_7045_row6 4473 26 334 266301388 18647810702 = (283486439, 21988797806) := by decide +kernel
private theorem ug_w131_7045_row6_13 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w131_7045_row6 rIL_ug_w131_7045_row6 4473 26 308 283486439 21988797806 = (297647742, 25107644550) := by decide +kernel
private theorem ug_w131_7045_row6_14 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w131_7045_row6 rIL_ug_w131_7045_row6 4473 26 282 297647742 25107644550 = (308785297, 27847116038) := by decide +kernel
private theorem ug_w131_7045_row6_15 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w131_7045_row6 rIL_ug_w131_7045_row6 4473 26 256 308785297 27847116038 = (316904198, 30051433466) := by decide +kernel
private theorem ug_w131_7045_row6_16 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w131_7045_row6 rIL_ug_w131_7045_row6 4473 26 230 316904198 30051433466 = (322150478, 31608801973) := by decide +kernel
private theorem ug_w131_7045_row6_17 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w131_7045_row6 rIL_ug_w131_7045_row6 4473 26 204 322150478 31608801973 = (324950314, 32511587528) := by decide +kernel
private theorem ug_w131_7045_row6_18 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w131_7045_row6 rIL_ug_w131_7045_row6 4473 26 178 324950314 32511587528 = (325962806, 32865212305) := by decide +kernel
private theorem ug_w131_7045_row6_19 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w131_7045_row6 rIL_ug_w131_7045_row6 4473 26 152 325962806 32865212305 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w131_7045_row6_20 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w131_7045_row6 rIL_ug_w131_7045_row6 4473 26 126 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w131_7045_row6_21 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w131_7045_row6 rIL_ug_w131_7045_row6 4473 26 100 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w131_7045_row6_22 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w131_7045_row6 rIL_ug_w131_7045_row6 4473 26 74 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w131_7045_row6_23 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w131_7045_row6 rIL_ug_w131_7045_row6 4473 26 48 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w131_7045_row6_24 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w131_7045_row6 rIL_ug_w131_7045_row6 4473 26 22 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w131_7045_row6_25 : pluckerChunk 408 132 132 62 540 9 66 cML_ug_w131_7045_row6 rIL_ug_w131_7045_row6 4473 22 0 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem ug_w131_7045_row6 : pluckerUGFast 408 132 132 62 540 9 = (326074698, 32907374386) := by
  apply pluckerUGFast_of_chunk cMF_ug_w131_7045_row6 root_ug_w131_7045_row6 cm_ug_w131_7045_row6 rl_ug_w131_7045_row6
  rw [show 132 + 540 = 26 + 646 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row6_0]
  rw [show 646 = 26 + 620 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row6_1]
  rw [show 620 = 26 + 594 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row6_2]
  rw [show 594 = 26 + 568 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row6_3]
  rw [show 568 = 26 + 542 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row6_4]
  rw [show 542 = 26 + 516 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row6_5]
  rw [show 516 = 26 + 490 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row6_6]
  rw [show 490 = 26 + 464 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row6_7]
  rw [show 464 = 26 + 438 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row6_8]
  rw [show 438 = 26 + 412 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row6_9]
  rw [show 412 = 26 + 386 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row6_10]
  rw [show 386 = 26 + 360 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row6_11]
  rw [show 360 = 26 + 334 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row6_12]
  rw [show 334 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row6_13]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row6_14]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row6_15]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row6_16]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row6_17]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row6_18]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row6_19]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row6_20]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row6_21]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row6_22]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row6_23]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row6_24]
  exact ug_w131_7045_row6_25
private theorem w131_7045_row6 : rowCheck 1761 2030 1 ⟨300,408,132,132,62,9,9061⟩ = true :=
  rowCheck_of_vals stats_w131_7045_row6 rank_w131_7045_row6 ug_w131_7045_row6 (by decide +kernel)

private theorem stats_w131_7045_row9 : triStatsFast 387 127 127 59 = (1343430, 301165680, 110376380) := by decide +kernel
private theorem rank_w131_7045_row9_0 : triRankChunk 285 127 127 59 70 318 0 = 1177983 := by decide +kernel
private theorem rank_w131_7045_row9_1 : triRankChunk 285 127 127 59 70 248 1177983 = 9112483 := by decide +kernel
private theorem rank_w131_7045_row9_2 : triRankChunk 285 127 127 59 70 178 9112483 = 31082528 := by decide +kernel
private theorem rank_w131_7045_row9_3 : triRankChunk 285 127 127 59 70 108 31082528 = 72152529 := by decide +kernel
private theorem rank_w131_7045_row9_4 : triRankChunk 285 127 127 59 70 38 72152529 = 108082194 := by decide +kernel
private theorem rank_w131_7045_row9_5 : triRankChunk 285 127 127 59 38 0 108082194 = 110623824 := by decide +kernel
private theorem rank_w131_7045_row9 : triRankFastB 285 387 127 127 59 = 110623824 := by
  apply triRankFastB_of_chunk
  rw [show 387 + 1 = 70 + 318 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_row9_0]
  rw [show 318 = 70 + 248 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_row9_1]
  rw [show 248 = 70 + 178 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_row9_2]
  rw [show 178 = 70 + 108 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_row9_3]
  rw [show 108 = 70 + 38 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_row9_4]
  exact rank_w131_7045_row9_5
private def cML_ug_w131_7045_row9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1890, 1950, 2010, 2070, 2130, 2190, 2250, 2310, 2370, 2429, 2487, 2544, 2600, 2655, 2709, 2762, 2814, 2865, 2915, 2964, 3012, 3059, 3105, 3150, 3194, 3237, 3279, 3320, 3360, 3399, 3437, 3474, 3510, 3545, 3579, 3612, 3644, 3675, 3705, 3734, 3762, 3789, 3815, 3840, 3864, 3887, 3909, 3930, 3950, 3969, 3987, 4004, 4020, 4035, 4049, 4062, 4074, 4085, 4095, 4104, 4112, 4119, 4125, 4130, 4134, 4137, 4139]
private def rIL_ug_w131_7045_row9 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797, 1840, 1883, 1927, 1971, 2016, 2061, 2107, 2153, 2200, 2247, 2295, 2343, 2392, 2441, 2491, 2541, 2592, 2643, 2695, 2747, 2800, 2853, 2907, 2961, 3016, 3071, 3127, 3183, 3240, 3297, 3355, 3413, 3472, 3531, 3591, 3651, 3712, 3773, 3835, 3897, 3960, 4023, 4087]
private theorem cMF_ug_w131_7045_row9 : cFastB 127 127 59 514 127 127 = 4140 := by decide +kernel
private theorem root_ug_w131_7045_row9 : Nat.sqrt 4140 = 64 := by decide +kernel
private theorem cm_ug_w131_7045_row9 : buildCMid 127 127 59 514 (nmin (387 + 1) 127) 0 = cML_ug_w131_7045_row9 := by decide +kernel
private theorem rl_ug_w131_7045_row9 : buildRInf 2 4140 200 1 = rIL_ug_w131_7045_row9 := by decide +kernel
private theorem ug_w131_7045_row9_0 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w131_7045_row9 rIL_ug_w131_7045_row9 4140 26 615 0 0 = (646422, 3116574) := by decide +kernel
private theorem ug_w131_7045_row9_1 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w131_7045_row9 rIL_ug_w131_7045_row9 4140 26 589 646422 3116574 = (4616154, 32314515) := by decide +kernel
private theorem ug_w131_7045_row9_2 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w131_7045_row9 rIL_ug_w131_7045_row9 4140 26 563 4616154 32314515 = (14653249, 134856574) := by decide +kernel
private theorem ug_w131_7045_row9_3 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w131_7045_row9 rIL_ug_w131_7045_row9 4140 26 537 14653249 134856574 = (33082865, 378019426) := by decide +kernel
private theorem ug_w131_7045_row9_4 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w131_7045_row9 rIL_ug_w131_7045_row9 4140 26 511 33082865 378019426 = (61718631, 844977553) := by decide +kernel
private theorem ug_w131_7045_row9_5 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w131_7045_row9 rIL_ug_w131_7045_row9 4140 26 485 61718631 844977553 = (94110591, 1624058697) := by decide +kernel
private theorem ug_w131_7045_row9_6 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w131_7045_row9 rIL_ug_w131_7045_row9 4140 26 459 94110591 1624058697 = (124965724, 2797378741) := by decide +kernel
private theorem ug_w131_7045_row9_7 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w131_7045_row9 rIL_ug_w131_7045_row9 4140 26 433 124965724 2797378741 = (153777025, 4428019610) := by decide +kernel
private theorem ug_w131_7045_row9_8 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w131_7045_row9 rIL_ug_w131_7045_row9 4140 26 407 153777025 4428019610 = (180095356, 6518364407) := by decide +kernel
private theorem ug_w131_7045_row9_9 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w131_7045_row9 rIL_ug_w131_7045_row9 4140 26 381 180095356 6518364407 = (203674214, 8987253214) := by decide +kernel
private theorem ug_w131_7045_row9_10 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w131_7045_row9 rIL_ug_w131_7045_row9 4140 26 355 203674214 8987253214 = (224455728, 11701162958) := by decide +kernel
private theorem ug_w131_7045_row9_11 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w131_7045_row9 rIL_ug_w131_7045_row9 4140 26 329 224455728 11701162958 = (242438602, 14514788110) := by decide +kernel
private theorem ug_w131_7045_row9_12 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w131_7045_row9 rIL_ug_w131_7045_row9 4140 26 303 242438602 14514788110 = (257622836, 17282599390) := by decide +kernel
private theorem ug_w131_7045_row9_13 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w131_7045_row9 rIL_ug_w131_7045_row9 4140 26 277 257622836 17282599390 = (270008430, 19859067518) := by decide +kernel
private theorem ug_w131_7045_row9_14 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w131_7045_row9 rIL_ug_w131_7045_row9 4140 26 251 270008430 19859067518 = (279595422, 22098672638) := by decide +kernel
private theorem ug_w131_7045_row9_15 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w131_7045_row9 rIL_ug_w131_7045_row9 4140 26 225 279595422 22098672638 = (286414013, 23864159140) := by decide +kernel
private theorem ug_w131_7045_row9_16 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w131_7045_row9 rIL_ug_w131_7045_row9 4140 26 199 286414013 23864159140 = (290665832, 25071937684) := by decide +kernel
private theorem ug_w131_7045_row9_17 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w131_7045_row9 rIL_ug_w131_7045_row9 4140 26 173 290665832 25071937684 = (292781491, 25726933427) := by decide +kernel
private theorem ug_w131_7045_row9_18 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w131_7045_row9 rIL_ug_w131_7045_row9 4140 26 147 292781491 25726933427 = (293420090, 25941831660) := by decide +kernel
private theorem ug_w131_7045_row9_19 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w131_7045_row9 rIL_ug_w131_7045_row9 4140 26 121 293420090 25941831660 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w131_7045_row9_20 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w131_7045_row9 rIL_ug_w131_7045_row9 4140 26 95 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w131_7045_row9_21 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w131_7045_row9 rIL_ug_w131_7045_row9 4140 26 69 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w131_7045_row9_22 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w131_7045_row9 rIL_ug_w131_7045_row9 4140 26 43 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w131_7045_row9_23 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w131_7045_row9 rIL_ug_w131_7045_row9 4140 26 17 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w131_7045_row9_24 : pluckerChunk 387 127 127 59 514 2 64 cML_ug_w131_7045_row9 rIL_ug_w131_7045_row9 4140 17 0 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem ug_w131_7045_row9 : pluckerUGFast 387 127 127 59 514 2 = (293453991, 25954174778) := by
  apply pluckerUGFast_of_chunk cMF_ug_w131_7045_row9 root_ug_w131_7045_row9 cm_ug_w131_7045_row9 rl_ug_w131_7045_row9
  rw [show 127 + 514 = 26 + 615 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row9_0]
  rw [show 615 = 26 + 589 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row9_1]
  rw [show 589 = 26 + 563 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row9_2]
  rw [show 563 = 26 + 537 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row9_3]
  rw [show 537 = 26 + 511 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row9_4]
  rw [show 511 = 26 + 485 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row9_5]
  rw [show 485 = 26 + 459 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row9_6]
  rw [show 459 = 26 + 433 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row9_7]
  rw [show 433 = 26 + 407 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row9_8]
  rw [show 407 = 26 + 381 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row9_9]
  rw [show 381 = 26 + 355 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row9_10]
  rw [show 355 = 26 + 329 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row9_11]
  rw [show 329 = 26 + 303 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row9_12]
  rw [show 303 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row9_13]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row9_14]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row9_15]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row9_16]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row9_17]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row9_18]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row9_19]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row9_20]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row9_21]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row9_22]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row9_23]
  exact ug_w131_7045_row9_24
private theorem w131_7045_row9 : rowCheck 1761 2030 1 ⟨285,387,127,127,59,2,1124⟩ = true :=
  rowCheck_of_vals stats_w131_7045_row9 rank_w131_7045_row9 ug_w131_7045_row9 (by decide +kernel)

private theorem stats_w131_7045_row10 : triStatsFast 109 34 34 16 = (30039, 1883736, 657645) := by decide +kernel
private theorem rank_w131_7045_row10_0 : triRankChunk 80 34 34 16 70 40 0 = 308291 := by decide +kernel
private theorem rank_w131_7045_row10_1 : triRankChunk 80 34 34 16 40 0 308291 = 703320 := by decide +kernel
private theorem rank_w131_7045_row10 : triRankFastB 80 109 34 34 16 = 703320 := by
  apply triRankFastB_of_chunk
  rw [show 109 + 1 = 70 + 40 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_row10_0]
  exact rank_w131_7045_row10_1
private def cML_ug_w131_7045_row10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 203, 218, 232, 245, 257, 268, 278, 287, 295, 302, 308, 313, 317, 320, 322]
private def rIL_ug_w131_7045_row10 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316]
private theorem cMF_ug_w131_7045_row10 : cFastB 34 34 16 143 34 34 = 323 := by decide +kernel
private theorem root_ug_w131_7045_row10 : Nat.sqrt 323 = 17 := by decide +kernel
private theorem cm_ug_w131_7045_row10 : buildCMid 34 34 16 143 (nmin (109 + 1) 34) 0 = cML_ug_w131_7045_row10 := by decide +kernel
private theorem rl_ug_w131_7045_row10 : buildRInf 5 323 200 1 = rIL_ug_w131_7045_row10 := by decide +kernel
private theorem ug_w131_7045_row10_0 : pluckerChunk 109 34 34 16 143 5 17 cML_ug_w131_7045_row10 rIL_ug_w131_7045_row10 323 26 151 0 0 = (160573, 1259530) := by decide +kernel
private theorem ug_w131_7045_row10_1 : pluckerChunk 109 34 34 16 143 5 17 cML_ug_w131_7045_row10 rIL_ug_w131_7045_row10 323 26 125 160573 1259530 = (778876, 9988304) := by decide +kernel
private theorem ug_w131_7045_row10_2 : pluckerChunk 109 34 34 16 143 5 17 cML_ug_w131_7045_row10 rIL_ug_w131_7045_row10 323 26 99 778876 9988304 = (1248148, 26957580) := by decide +kernel
private theorem ug_w131_7045_row10_3 : pluckerChunk 109 34 34 16 143 5 17 cML_ug_w131_7045_row10 rIL_ug_w131_7045_row10 323 26 73 1248148 26957580 = (1499087, 42345576) := by decide +kernel
private theorem ug_w131_7045_row10_4 : pluckerChunk 109 34 34 16 143 5 17 cML_ug_w131_7045_row10 rIL_ug_w131_7045_row10 323 26 47 1499087 42345576 = (1552924, 46847806) := by decide +kernel
private theorem ug_w131_7045_row10_5 : pluckerChunk 109 34 34 16 143 5 17 cML_ug_w131_7045_row10 rIL_ug_w131_7045_row10 323 26 21 1552924 46847806 = (1552931, 46848560) := by decide +kernel
private theorem ug_w131_7045_row10_6 : pluckerChunk 109 34 34 16 143 5 17 cML_ug_w131_7045_row10 rIL_ug_w131_7045_row10 323 21 0 1552931 46848560 = (1552931, 46848560) := by decide +kernel
private theorem ug_w131_7045_row10 : pluckerUGFast 109 34 34 16 143 5 = (1552931, 46848560) := by
  apply pluckerUGFast_of_chunk cMF_ug_w131_7045_row10 root_ug_w131_7045_row10 cm_ug_w131_7045_row10 rl_ug_w131_7045_row10
  rw [show 34 + 143 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row10_0]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row10_1]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row10_2]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row10_3]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row10_4]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_row10_5]
  exact ug_w131_7045_row10_6
private theorem w131_7045_row10 : rowCheck 1761 2030 2 ⟨80,109,34,34,16,5,158⟩ = true :=
  rowCheck_of_vals stats_w131_7045_row10 rank_w131_7045_row10 ug_w131_7045_row10 (by decide +kernel)

private theorem stats_w131_7045_stage0 : triStatsFast 204 65 65 31 = (193200, 22741040, 8122720) := by decide +kernel
private theorem rank_w131_7045_stage0_0 : triRankChunk 150 65 65 31 70 135 0 = 561312 := by decide +kernel
private theorem rank_w131_7045_stage0_1 : triRankChunk 150 65 65 31 70 65 561312 = 4616379 := by decide +kernel
private theorem rank_w131_7045_stage0_2 : triRankChunk 150 65 65 31 65 0 4616379 = 8424939 := by decide +kernel
private theorem rank_w131_7045_stage0 : triRankFastB 150 204 65 65 31 = 8424939 := by
  apply triRankFastB_of_chunk
  rw [show 204 + 1 = 70 + 135 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_stage0_0]
  rw [show 135 = 70 + 65 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_stage0_1]
  exact rank_w131_7045_stage0_2
private def cML_ug_w131_7045_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 655, 685, 714, 742, 769, 795, 820, 844, 867, 889, 910, 930, 949, 967, 984, 1000, 1015, 1029, 1042, 1054, 1065, 1075, 1084, 1092, 1099, 1105, 1110, 1114, 1117, 1119]
private def rIL_ug_w131_7045_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083]
private theorem cMF_ug_w131_7045_stage0 : cFastB 65 65 31 269 65 65 = 1120 := by decide +kernel
private theorem root_ug_w131_7045_stage0 : Nat.sqrt 1120 = 33 := by decide +kernel
private theorem cm_ug_w131_7045_stage0 : buildCMid 65 65 31 269 (nmin (204 + 1) 65) 0 = cML_ug_w131_7045_stage0 := by decide +kernel
private theorem rl_ug_w131_7045_stage0 : buildRInf 61 1120 200 1 = rIL_ug_w131_7045_stage0 := by decide +kernel
private theorem ug_w131_7045_stage0_0 : pluckerChunk 204 65 65 31 269 61 33 cML_ug_w131_7045_stage0 rIL_ug_w131_7045_stage0 1120 26 308 0 0 = (228004, 14554644) := by decide +kernel
private theorem ug_w131_7045_stage0_1 : pluckerChunk 204 65 65 31 269 61 33 cML_ug_w131_7045_stage0 rIL_ug_w131_7045_stage0 1120 26 282 228004 14554644 = (1529928, 101070339) := by decide +kernel
private theorem ug_w131_7045_stage0_2 : pluckerChunk 204 65 65 31 269 61 33 cML_ug_w131_7045_stage0 rIL_ug_w131_7045_stage0 1120 26 256 1529928 101070339 = (4209618, 294751275) := by decide +kernel
private theorem ug_w131_7045_stage0_3 : pluckerChunk 204 65 65 31 269 61 33 cML_ug_w131_7045_stage0 rIL_ug_w131_7045_stage0 1120 26 230 4209618 294751275 = (6473984, 509152839) := by decide +kernel
private theorem ug_w131_7045_stage0_4 : pluckerChunk 204 65 65 31 269 61 33 cML_ug_w131_7045_stage0 rIL_ug_w131_7045_stage0 1120 26 204 6473984 509152839 = (7981230, 691013115) := by decide +kernel
private theorem ug_w131_7045_stage0_5 : pluckerChunk 204 65 65 31 269 61 33 cML_ug_w131_7045_stage0 rIL_ug_w131_7045_stage0 1120 26 178 7981230 691013115 = (8733141, 801213516) := by decide +kernel
private theorem ug_w131_7045_stage0_6 : pluckerChunk 204 65 65 31 269 61 33 cML_ug_w131_7045_stage0 rIL_ug_w131_7045_stage0 1120 26 152 8733141 801213516 = (8868952, 824518436) := by decide +kernel
private theorem ug_w131_7045_stage0_7 : pluckerChunk 204 65 65 31 269 61 33 cML_ug_w131_7045_stage0 rIL_ug_w131_7045_stage0 1120 26 126 8868952 824518436 = (8868952, 824518436) := by decide +kernel
private theorem ug_w131_7045_stage0_8 : pluckerChunk 204 65 65 31 269 61 33 cML_ug_w131_7045_stage0 rIL_ug_w131_7045_stage0 1120 26 100 8868952 824518436 = (8868952, 824518436) := by decide +kernel
private theorem ug_w131_7045_stage0_9 : pluckerChunk 204 65 65 31 269 61 33 cML_ug_w131_7045_stage0 rIL_ug_w131_7045_stage0 1120 26 74 8868952 824518436 = (8868952, 824518436) := by decide +kernel
private theorem ug_w131_7045_stage0_10 : pluckerChunk 204 65 65 31 269 61 33 cML_ug_w131_7045_stage0 rIL_ug_w131_7045_stage0 1120 26 48 8868952 824518436 = (8868952, 824518436) := by decide +kernel
private theorem ug_w131_7045_stage0_11 : pluckerChunk 204 65 65 31 269 61 33 cML_ug_w131_7045_stage0 rIL_ug_w131_7045_stage0 1120 26 22 8868952 824518436 = (8868952, 824518436) := by decide +kernel
private theorem ug_w131_7045_stage0_12 : pluckerChunk 204 65 65 31 269 61 33 cML_ug_w131_7045_stage0 rIL_ug_w131_7045_stage0 1120 22 0 8868952 824518436 = (8868952, 824518436) := by decide +kernel
private theorem ug_w131_7045_stage0 : pluckerUGFast 204 65 65 31 269 61 = (8868952, 824518436) := by
  apply pluckerUGFast_of_chunk cMF_ug_w131_7045_stage0 root_ug_w131_7045_stage0 cm_ug_w131_7045_stage0 rl_ug_w131_7045_stage0
  rw [show 65 + 269 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage0_0]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage0_1]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage0_2]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage0_3]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage0_4]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage0_5]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage0_6]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage0_7]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage0_8]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage0_9]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage0_10]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage0_11]
  exact ug_w131_7045_stage0_12
private def cML_other_w131_7045_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 560, 592, 624, 655, 685, 714, 742, 769, 795, 820, 844, 867, 889, 910, 930, 949, 967, 984, 1000, 1015, 1029, 1042, 1054, 1065, 1075, 1084, 1092, 1099, 1105, 1110, 1114, 1117, 1119]
private def rIL_other_w131_7045_stage0 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092]
private theorem cMF_other_w131_7045_stage0 : cFastB 65 65 31 269 65 65 = 1120 := by decide +kernel
private theorem root_other_w131_7045_stage0 : Nat.sqrt 1120 = 33 := by decide +kernel
private theorem cm_other_w131_7045_stage0 : buildCMid 65 65 31 269 (nmin (204 + 1) 65) 0 = cML_other_w131_7045_stage0 := by decide +kernel
private theorem rl_other_w131_7045_stage0 : buildRInf 4 1120 200 1 = rIL_other_w131_7045_stage0 := by decide +kernel
private theorem other_w131_7045_stage0_0 : pluckerChunk 204 65 65 31 269 4 33 cML_other_w131_7045_stage0 rIL_other_w131_7045_stage0 1120 26 308 0 0 = (326557, 2229933) := by decide +kernel
private theorem other_w131_7045_stage0_1 : pluckerChunk 204 65 65 31 269 4 33 cML_other_w131_7045_stage0 rIL_other_w131_7045_stage0 1120 26 282 326557 2229933 = (2256849, 20384673) := by decide +kernel
private theorem other_w131_7045_stage0_2 : pluckerChunk 204 65 65 31 269 4 33 cML_other_w131_7045_stage0 rIL_other_w131_7045_stage0 1120 26 256 2256849 20384673 = (6480869, 77654629) := by decide +kernel
private theorem other_w131_7045_stage0_3 : pluckerChunk 204 65 65 31 269 4 33 cML_other_w131_7045_stage0 rIL_other_w131_7045_stage0 1120 26 230 6480869 77654629 = (10672701, 196461069) := by decide +kernel
private theorem other_w131_7045_stage0_4 : pluckerChunk 204 65 65 31 269 4 33 cML_other_w131_7045_stage0 rIL_other_w131_7045_stage0 1120 26 204 10672701 196461069 = (14172054, 377489460) := by decide +kernel
private theorem other_w131_7045_stage0_5 : pluckerChunk 204 65 65 31 269 4 33 cML_other_w131_7045_stage0 rIL_other_w131_7045_stage0 1120 26 178 14172054 377489460 = (16916120, 590098662) := by decide +kernel
private theorem other_w131_7045_stage0_6 : pluckerChunk 204 65 65 31 269 4 33 cML_other_w131_7045_stage0 rIL_other_w131_7045_stage0 1120 26 152 16916120 590098662 = (18903066, 795110976) := by decide +kernel
private theorem other_w131_7045_stage0_7 : pluckerChunk 204 65 65 31 269 4 33 cML_other_w131_7045_stage0 rIL_other_w131_7045_stage0 1120 26 126 18903066 795110976 = (20133143, 953192049) := by decide +kernel
private theorem other_w131_7045_stage0_8 : pluckerChunk 204 65 65 31 269 4 33 cML_other_w131_7045_stage0 rIL_other_w131_7045_stage0 1120 26 100 20133143 953192049 = (20657654, 1033456674) := by decide +kernel
private theorem other_w131_7045_stage0_9 : pluckerChunk 204 65 65 31 269 4 33 cML_other_w131_7045_stage0 rIL_other_w131_7045_stage0 1120 26 74 20657654 1033456674 = (20736168, 1047289705) := by decide +kernel
private theorem other_w131_7045_stage0_10 : pluckerChunk 204 65 65 31 269 4 33 cML_other_w131_7045_stage0 rIL_other_w131_7045_stage0 1120 26 48 20736168 1047289705 = (20736168, 1047289705) := by decide +kernel
private theorem other_w131_7045_stage0_11 : pluckerChunk 204 65 65 31 269 4 33 cML_other_w131_7045_stage0 rIL_other_w131_7045_stage0 1120 26 22 20736168 1047289705 = (20736168, 1047289705) := by decide +kernel
private theorem other_w131_7045_stage0_12 : pluckerChunk 204 65 65 31 269 4 33 cML_other_w131_7045_stage0 rIL_other_w131_7045_stage0 1120 22 0 20736168 1047289705 = (20736168, 1047289705) := by decide +kernel
private theorem other_w131_7045_stage0 : pluckerUGFast 204 65 65 31 269 4 = (20736168, 1047289705) := by
  apply pluckerUGFast_of_chunk cMF_other_w131_7045_stage0 root_other_w131_7045_stage0 cm_other_w131_7045_stage0 rl_other_w131_7045_stage0
  rw [show 65 + 269 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage0_0]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage0_1]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage0_2]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage0_3]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage0_4]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage0_5]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage0_6]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage0_7]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage0_8]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage0_9]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage0_10]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage0_11]
  exact other_w131_7045_stage0_12
theorem w131_7045_stage0 : skewCheck 1761 2030 25000 4 ⟨150,204,65,65,31,61,158⟩ = true :=
  skewCheck_of_vals stats_w131_7045_stage0 rank_w131_7045_stage0 other_w131_7045_stage0 ug_w131_7045_stage0 (by decide +kernel)

private theorem stats_w131_7045_stage1 : triStatsFast 199 63 63 29 = (176925, 20297725, 7195380) := by decide +kernel
private theorem rank_w131_7045_stage1_0 : triRankChunk 146 63 63 29 70 130 0 = 528574 := by decide +kernel
private theorem rank_w131_7045_stage1_1 : triRankChunk 146 63 63 29 70 60 528574 = 4388389 := by decide +kernel
private theorem rank_w131_7045_stage1_2 : triRankChunk 146 63 63 29 60 0 4388389 = 7497069 := by decide +kernel
private theorem rank_w131_7045_stage1 : triRankFastB 146 199 63 63 29 = 7497069 := by
  apply triRankFastB_of_chunk
  rw [show 199 + 1 = 70 + 130 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_stage1_0]
  rw [show 130 = 70 + 60 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_stage1_1]
  exact rank_w131_7045_stage1_2
private def cML_ug_w131_7045_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_ug_w131_7045_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027]
private theorem cMF_ug_w131_7045_stage1 : cFastB 63 63 29 262 63 63 = 1050 := by decide +kernel
private theorem root_ug_w131_7045_stage1 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem cm_ug_w131_7045_stage1 : buildCMid 63 63 29 262 (nmin (199 + 1) 63) 0 = cML_ug_w131_7045_stage1 := by decide +kernel
private theorem rl_ug_w131_7045_stage1 : buildRInf 46 1050 200 1 = rIL_ug_w131_7045_stage1 := by decide +kernel
private theorem ug_w131_7045_stage1_0 : pluckerChunk 199 63 63 29 262 46 32 cML_ug_w131_7045_stage1 rIL_ug_w131_7045_stage1 1050 26 299 0 0 = (245294, 11978574) := by decide +kernel
private theorem ug_w131_7045_stage1_1 : pluckerChunk 199 63 63 29 262 46 32 cML_ug_w131_7045_stage1 rIL_ug_w131_7045_stage1 1050 26 273 245294 11978574 = (1657458, 84621579) := by decide +kernel
private theorem ug_w131_7045_stage1_2 : pluckerChunk 199 63 63 29 262 46 32 cML_ug_w131_7045_stage1 rIL_ug_w131_7045_stage1 1050 26 247 1657458 84621579 = (4484243, 248972780) := by decide +kernel
private theorem ug_w131_7045_stage1_3 : pluckerChunk 199 63 63 29 262 46 32 cML_ug_w131_7045_stage1 rIL_ug_w131_7045_stage1 1050 26 221 4484243 248972780 = (6857757, 442366357) := by decide +kernel
private theorem ug_w131_7045_stage1_4 : pluckerChunk 199 63 63 29 262 46 32 cML_ug_w131_7045_stage1 rIL_ug_w131_7045_stage1 1050 26 195 6857757 442366357 = (8521471, 621126562) := by decide +kernel
private theorem ug_w131_7045_stage1_5 : pluckerChunk 199 63 63 29 262 46 32 cML_ug_w131_7045_stage1 rIL_ug_w131_7045_stage1 1050 26 169 8521471 621126562 = (9475390, 748343243) := by decide +kernel
private theorem ug_w131_7045_stage1_6 : pluckerChunk 199 63 63 29 262 46 32 cML_ug_w131_7045_stage1 rIL_ug_w131_7045_stage1 1050 26 143 9475390 748343243 = (9763704, 794152849) := by decide +kernel
private theorem ug_w131_7045_stage1_7 : pluckerChunk 199 63 63 29 262 46 32 cML_ug_w131_7045_stage1 rIL_ug_w131_7045_stage1 1050 26 117 9763704 794152849 = (9768946, 795123385) := by decide +kernel
private theorem ug_w131_7045_stage1_8 : pluckerChunk 199 63 63 29 262 46 32 cML_ug_w131_7045_stage1 rIL_ug_w131_7045_stage1 1050 26 91 9768946 795123385 = (9768946, 795123385) := by decide +kernel
private theorem ug_w131_7045_stage1_9 : pluckerChunk 199 63 63 29 262 46 32 cML_ug_w131_7045_stage1 rIL_ug_w131_7045_stage1 1050 26 65 9768946 795123385 = (9768946, 795123385) := by decide +kernel
private theorem ug_w131_7045_stage1_10 : pluckerChunk 199 63 63 29 262 46 32 cML_ug_w131_7045_stage1 rIL_ug_w131_7045_stage1 1050 26 39 9768946 795123385 = (9768946, 795123385) := by decide +kernel
private theorem ug_w131_7045_stage1_11 : pluckerChunk 199 63 63 29 262 46 32 cML_ug_w131_7045_stage1 rIL_ug_w131_7045_stage1 1050 26 13 9768946 795123385 = (9768946, 795123385) := by decide +kernel
private theorem ug_w131_7045_stage1_12 : pluckerChunk 199 63 63 29 262 46 32 cML_ug_w131_7045_stage1 rIL_ug_w131_7045_stage1 1050 13 0 9768946 795123385 = (9768946, 795123385) := by decide +kernel
private theorem ug_w131_7045_stage1 : pluckerUGFast 199 63 63 29 262 46 = (9768946, 795123385) := by
  apply pluckerUGFast_of_chunk cMF_ug_w131_7045_stage1 root_ug_w131_7045_stage1 cm_ug_w131_7045_stage1 rl_ug_w131_7045_stage1
  rw [show 63 + 262 = 26 + 299 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage1_0]
  rw [show 299 = 26 + 273 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage1_1]
  rw [show 273 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage1_2]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage1_3]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage1_4]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage1_5]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage1_6]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage1_7]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage1_8]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage1_9]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage1_10]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage1_11]
  exact ug_w131_7045_stage1_12
private def cML_other_w131_7045_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 644, 672, 699, 725, 750, 774, 797, 819, 840, 860, 879, 897, 914, 930, 945, 959, 972, 984, 995, 1005, 1014, 1022, 1029, 1035, 1040, 1044, 1047, 1049]
private def rIL_other_w131_7045_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021]
private theorem cMF_other_w131_7045_stage1 : cFastB 63 63 29 262 63 63 = 1050 := by decide +kernel
private theorem root_other_w131_7045_stage1 : Nat.sqrt 1050 = 32 := by decide +kernel
private theorem cm_other_w131_7045_stage1 : buildCMid 63 63 29 262 (nmin (199 + 1) 63) 0 = cML_other_w131_7045_stage1 := by decide +kernel
private theorem rl_other_w131_7045_stage1 : buildRInf 9 1050 200 1 = rIL_other_w131_7045_stage1 := by decide +kernel
private theorem other_w131_7045_stage1_0 : pluckerChunk 199 63 63 29 262 9 32 cML_other_w131_7045_stage1 rIL_other_w131_7045_stage1 1050 26 299 0 0 = (309267, 3658458) := by decide +kernel
private theorem other_w131_7045_stage1_1 : pluckerChunk 199 63 63 29 262 9 32 cML_other_w131_7045_stage1 rIL_other_w131_7045_stage1 1050 26 273 309267 3658458 = (2129319, 29887368) := by decide +kernel
private theorem other_w131_7045_stage1_2 : pluckerChunk 199 63 63 29 262 9 32 cML_other_w131_7045_stage1 rIL_other_w131_7045_stage1 1050 26 247 2129319 29887368 = (5930158, 104849362) := by decide +kernel
private theorem other_w131_7045_stage1_3 : pluckerChunk 199 63 63 29 262 9 32 cML_other_w131_7045_stage1 rIL_other_w131_7045_stage1 1050 26 221 5930158 104849362 = (9460496, 242193749) := by decide +kernel
private theorem other_w131_7045_stage1_4 : pluckerChunk 199 63 63 29 262 9 32 cML_other_w131_7045_stage1 rIL_other_w131_7045_stage1 1050 26 195 9460496 242193749 = (12293456, 424241524) := by decide +kernel
private theorem other_w131_7045_stage1_5 : pluckerChunk 199 63 63 29 262 9 32 cML_other_w131_7045_stage1 rIL_other_w131_7045_stage1 1050 26 169 12293456 424241524 = (14416616, 615547119) := by decide +kernel
private theorem other_w131_7045_stage1_6 : pluckerChunk 199 63 63 29 262 9 32 cML_other_w131_7045_stage1 rIL_other_w131_7045_stage1 1050 26 143 14416616 615547119 = (15829976, 779200934) := by decide +kernel
private theorem other_w131_7045_stage1_7 : pluckerChunk 199 63 63 29 262 9 32 cML_other_w131_7045_stage1 rIL_other_w131_7045_stage1 1050 26 117 15829976 779200934 = (16539887, 879257791) := by decide +kernel
private theorem other_w131_7045_stage1_8 : pluckerChunk 199 63 63 29 262 9 32 cML_other_w131_7045_stage1 rIL_other_w131_7045_stage1 1050 26 91 16539887 879257791 = (16702647, 906122880) := by decide +kernel
private theorem other_w131_7045_stage1_9 : pluckerChunk 199 63 63 29 262 9 32 cML_other_w131_7045_stage1 rIL_other_w131_7045_stage1 1050 26 65 16702647 906122880 = (16703751, 906332899) := by decide +kernel
private theorem other_w131_7045_stage1_10 : pluckerChunk 199 63 63 29 262 9 32 cML_other_w131_7045_stage1 rIL_other_w131_7045_stage1 1050 26 39 16703751 906332899 = (16703751, 906332899) := by decide +kernel
private theorem other_w131_7045_stage1_11 : pluckerChunk 199 63 63 29 262 9 32 cML_other_w131_7045_stage1 rIL_other_w131_7045_stage1 1050 26 13 16703751 906332899 = (16703751, 906332899) := by decide +kernel
private theorem other_w131_7045_stage1_12 : pluckerChunk 199 63 63 29 262 9 32 cML_other_w131_7045_stage1 rIL_other_w131_7045_stage1 1050 13 0 16703751 906332899 = (16703751, 906332899) := by decide +kernel
private theorem other_w131_7045_stage1 : pluckerUGFast 199 63 63 29 262 9 = (16703751, 906332899) := by
  apply pluckerUGFast_of_chunk cMF_other_w131_7045_stage1 root_other_w131_7045_stage1 cm_other_w131_7045_stage1 rl_other_w131_7045_stage1
  rw [show 63 + 262 = 26 + 299 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage1_0]
  rw [show 299 = 26 + 273 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage1_1]
  rw [show 273 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage1_2]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage1_3]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage1_4]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage1_5]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage1_6]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage1_7]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage1_8]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage1_9]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage1_10]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage1_11]
  exact other_w131_7045_stage1_12
theorem w131_7045_stage1 : skewCheck 1761 2030 25000 9 ⟨146,199,63,63,29,46,158⟩ = true :=
  skewCheck_of_vals stats_w131_7045_stage1 rank_w131_7045_stage1 other_w131_7045_stage1 ug_w131_7045_stage1 (by decide +kernel)

private theorem stats_w131_7045_stage2 : triStatsFast 180 56 56 26 = (128061, 13259475, 4631535) := by decide +kernel
private theorem rank_w131_7045_stage2_0 : triRankChunk 132 56 56 26 70 111 0 = 461597 := by decide +kernel
private theorem rank_w131_7045_stage2_1 : triRankChunk 132 56 56 26 70 41 461597 = 3736883 := by decide +kernel
private theorem rank_w131_7045_stage2_2 : triRankChunk 132 56 56 26 41 0 3736883 = 4921590 := by decide +kernel
private theorem rank_w131_7045_stage2 : triRankFastB 132 180 56 56 26 = 4921590 := by
  apply triRankFastB_of_chunk
  rw [show 180 + 1 = 70 + 111 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_stage2_0]
  rw [show 111 = 70 + 41 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_stage2_1]
  exact rank_w131_7045_stage2_2
private def cML_ug_w131_7045_stage2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_ug_w131_7045_stage2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 816]
private theorem cMF_ug_w131_7045_stage2 : cFastB 56 56 26 236 56 56 = 837 := by decide +kernel
private theorem root_ug_w131_7045_stage2 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem cm_ug_w131_7045_stage2 : buildCMid 56 56 26 236 (nmin (180 + 1) 56) 0 = cML_ug_w131_7045_stage2 := by decide +kernel
private theorem rl_ug_w131_7045_stage2 : buildRInf 31 837 200 1 = rIL_ug_w131_7045_stage2 := by decide +kernel
private theorem ug_w131_7045_stage2_0 : pluckerChunk 180 56 56 26 236 31 28 cML_ug_w131_7045_stage2 rIL_ug_w131_7045_stage2 837 26 266 0 0 = (238378, 8065308) := by decide +kernel
private theorem ug_w131_7045_stage2_1 : pluckerChunk 180 56 56 26 236 31 28 cML_ug_w131_7045_stage2 rIL_ug_w131_7045_stage2 837 26 240 238378 8065308 = (1606446, 57924825) := by decide +kernel
private theorem ug_w131_7045_stage2_2 : pluckerChunk 180 56 56 26 236 31 28 cML_ug_w131_7045_stage2 rIL_ug_w131_7045_stage2 837 26 214 1606446 57924825 = (3885567, 165055492) := by decide +kernel
private theorem ug_w131_7045_stage2_3 : pluckerChunk 180 56 56 26 236 31 28 cML_ug_w131_7045_stage2 rIL_ug_w131_7045_stage2 837 26 188 3885567 165055492 = (5632390, 291730560) := by decide +kernel
private theorem ug_w131_7045_stage2_4 : pluckerChunk 180 56 56 26 236 31 28 cML_ug_w131_7045_stage2 rIL_ug_w131_7045_stage2 837 26 162 5632390 291730560 = (6813401, 407960076) := by decide +kernel
private theorem ug_w131_7045_stage2_5 : pluckerChunk 180 56 56 26 236 31 28 cML_ug_w131_7045_stage2 rIL_ug_w131_7045_stage2 837 26 136 6813401 407960076 = (7428750, 484338148) := by decide +kernel
private theorem ug_w131_7045_stage2_6 : pluckerChunk 180 56 56 26 236 31 28 cML_ug_w131_7045_stage2 rIL_ug_w131_7045_stage2 837 26 110 7428750 484338148 = (7552107, 502654578) := by decide +kernel
private theorem ug_w131_7045_stage2_7 : pluckerChunk 180 56 56 26 236 31 28 cML_ug_w131_7045_stage2 rIL_ug_w131_7045_stage2 837 26 84 7552107 502654578 = (7552107, 502654578) := by decide +kernel
private theorem ug_w131_7045_stage2_8 : pluckerChunk 180 56 56 26 236 31 28 cML_ug_w131_7045_stage2 rIL_ug_w131_7045_stage2 837 26 58 7552107 502654578 = (7552107, 502654578) := by decide +kernel
private theorem ug_w131_7045_stage2_9 : pluckerChunk 180 56 56 26 236 31 28 cML_ug_w131_7045_stage2 rIL_ug_w131_7045_stage2 837 26 32 7552107 502654578 = (7552107, 502654578) := by decide +kernel
private theorem ug_w131_7045_stage2_10 : pluckerChunk 180 56 56 26 236 31 28 cML_ug_w131_7045_stage2 rIL_ug_w131_7045_stage2 837 26 6 7552107 502654578 = (7552107, 502654578) := by decide +kernel
private theorem ug_w131_7045_stage2_11 : pluckerChunk 180 56 56 26 236 31 28 cML_ug_w131_7045_stage2 rIL_ug_w131_7045_stage2 837 6 0 7552107 502654578 = (7552107, 502654578) := by decide +kernel
private theorem ug_w131_7045_stage2 : pluckerUGFast 180 56 56 26 236 31 = (7552107, 502654578) := by
  apply pluckerUGFast_of_chunk cMF_ug_w131_7045_stage2 root_ug_w131_7045_stage2 cm_ug_w131_7045_stage2 rl_ug_w131_7045_stage2
  rw [show 56 + 236 = 26 + 266 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage2_0]
  rw [show 266 = 26 + 240 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage2_1]
  rw [show 240 = 26 + 214 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage2_2]
  rw [show 214 = 26 + 188 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage2_3]
  rw [show 188 = 26 + 162 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage2_4]
  rw [show 162 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage2_5]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage2_6]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage2_7]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage2_8]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage2_9]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage2_10]
  exact ug_w131_7045_stage2_11
private def cML_other_w131_7045_stage2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_other_w131_7045_stage2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822]
private theorem cMF_other_w131_7045_stage2 : cFastB 56 56 26 236 56 56 = 837 := by decide +kernel
private theorem root_other_w131_7045_stage2 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem cm_other_w131_7045_stage2 : buildCMid 56 56 26 236 (nmin (180 + 1) 56) 0 = cML_other_w131_7045_stage2 := by decide +kernel
private theorem rl_other_w131_7045_stage2 : buildRInf 12 837 200 1 = rIL_other_w131_7045_stage2 := by decide +kernel
private theorem other_w131_7045_stage2_0 : pluckerChunk 180 56 56 26 236 12 28 cML_other_w131_7045_stage2 rIL_other_w131_7045_stage2 837 26 266 0 0 = (271229, 4022773) := by decide +kernel
private theorem other_w131_7045_stage2_1 : pluckerChunk 180 56 56 26 236 12 28 cML_other_w131_7045_stage2 rIL_other_w131_7045_stage2 837 26 240 271229 4022773 = (1848753, 31514217) := by decide +kernel
private theorem other_w131_7045_stage2_2 : pluckerChunk 180 56 56 26 236 12 28 cML_other_w131_7045_stage2 rIL_other_w131_7045_stage2 837 26 214 1848753 31514217 = (4569289, 103632964) := by decide +kernel
private theorem other_w131_7045_stage2_3 : pluckerChunk 180 56 56 26 236 12 28 cML_other_w131_7045_stage2 rIL_other_w131_7045_stage2 837 26 188 4569289 103632964 = (6789398, 216021852) := by decide +kernel
private theorem other_w131_7045_stage2_4 : pluckerChunk 180 56 56 26 236 12 28 cML_other_w131_7045_stage2 rIL_other_w131_7045_stage2 837 26 162 6789398 216021852 = (8443765, 342573498) := by decide +kernel
private theorem other_w131_7045_stage2_5 : pluckerChunk 180 56 56 26 236 12 28 cML_other_w131_7045_stage2 rIL_other_w131_7045_stage2 837 26 136 8443765 342573498 = (9532320, 453871880) := by decide +kernel
private theorem other_w131_7045_stage2_6 : pluckerChunk 180 56 56 26 236 12 28 cML_other_w131_7045_stage2 rIL_other_w131_7045_stage2 837 26 110 9532320 453871880 = (10057464, 520820212) := by decide +kernel
private theorem other_w131_7045_stage2_7 : pluckerChunk 180 56 56 26 236 12 28 cML_other_w131_7045_stage2 rIL_other_w131_7045_stage2 837 26 84 10057464 520820212 = (10148243, 534537144) := by decide +kernel
private theorem other_w131_7045_stage2_8 : pluckerChunk 180 56 56 26 236 12 28 cML_other_w131_7045_stage2 rIL_other_w131_7045_stage2 837 26 58 10148243 534537144 = (10148243, 534537144) := by decide +kernel
private theorem other_w131_7045_stage2_9 : pluckerChunk 180 56 56 26 236 12 28 cML_other_w131_7045_stage2 rIL_other_w131_7045_stage2 837 26 32 10148243 534537144 = (10148243, 534537144) := by decide +kernel
private theorem other_w131_7045_stage2_10 : pluckerChunk 180 56 56 26 236 12 28 cML_other_w131_7045_stage2 rIL_other_w131_7045_stage2 837 26 6 10148243 534537144 = (10148243, 534537144) := by decide +kernel
private theorem other_w131_7045_stage2_11 : pluckerChunk 180 56 56 26 236 12 28 cML_other_w131_7045_stage2 rIL_other_w131_7045_stage2 837 6 0 10148243 534537144 = (10148243, 534537144) := by decide +kernel
private theorem other_w131_7045_stage2 : pluckerUGFast 180 56 56 26 236 12 = (10148243, 534537144) := by
  apply pluckerUGFast_of_chunk cMF_other_w131_7045_stage2 root_other_w131_7045_stage2 cm_other_w131_7045_stage2 rl_other_w131_7045_stage2
  rw [show 56 + 236 = 26 + 266 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage2_0]
  rw [show 266 = 26 + 240 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage2_1]
  rw [show 240 = 26 + 214 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage2_2]
  rw [show 214 = 26 + 188 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage2_3]
  rw [show 188 = 26 + 162 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage2_4]
  rw [show 162 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage2_5]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage2_6]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage2_7]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage2_8]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage2_9]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage2_10]
  exact other_w131_7045_stage2_11
theorem w131_7045_stage2 : skewCheck 1761 2030 25000 12 ⟨132,180,56,56,26,31,159⟩ = true :=
  skewCheck_of_vals stats_w131_7045_stage2 rank_w131_7045_stage2 other_w131_7045_stage2 ug_w131_7045_stage2 (by decide +kernel)

private theorem stats_w131_7045_stage3 : triStatsFast 184 57 57 26 = (135216, 14303664, 4972698) := by decide +kernel
private theorem rank_w131_7045_stage3_0 : triRankChunk 135 57 57 26 70 115 0 = 463879 := by decide +kernel
private theorem rank_w131_7045_stage3_1 : triRankChunk 135 57 57 26 70 45 463879 = 3818966 := by decide +kernel
private theorem rank_w131_7045_stage3_2 : triRankChunk 135 57 57 26 45 0 3818966 = 5321541 := by decide +kernel
private theorem rank_w131_7045_stage3 : triRankFastB 135 184 57 57 26 = 5321541 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 70 + 115 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_stage3_0]
  rw [show 115 = 70 + 45 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_stage3_1]
  exact rank_w131_7045_stage3_2
private def cML_ug_w131_7045_stage3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_ug_w131_7045_stage3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 674, 718, 762, 807, 852]
private theorem cMF_ug_w131_7045_stage3 : cFastB 57 57 26 241 57 57 = 864 := by decide +kernel
private theorem root_ug_w131_7045_stage3 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_ug_w131_7045_stage3 : buildCMid 57 57 26 241 (nmin (184 + 1) 57) 0 = cML_ug_w131_7045_stage3 := by decide +kernel
private theorem rl_ug_w131_7045_stage3 : buildRInf 28 864 200 1 = rIL_ug_w131_7045_stage3 := by decide +kernel
private theorem ug_w131_7045_stage3_0 : pluckerChunk 184 57 57 26 241 28 29 cML_ug_w131_7045_stage3 rIL_ug_w131_7045_stage3 864 26 272 0 0 = (250481, 7723113) := by decide +kernel
private theorem ug_w131_7045_stage3_1 : pluckerChunk 184 57 57 26 241 28 29 cML_ug_w131_7045_stage3 rIL_ug_w131_7045_stage3 864 26 246 250481 7723113 = (1695717, 56048721) := by decide +kernel
private theorem ug_w131_7045_stage3_2 : pluckerChunk 184 57 57 26 241 28 29 cML_ug_w131_7045_stage3 rIL_ug_w131_7045_stage3 864 26 220 1695717 56048721 = (4195295, 164427745) := by decide +kernel
private theorem ug_w131_7045_stage3_3 : pluckerChunk 184 57 57 26 241 28 29 cML_ug_w131_7045_stage3 rIL_ug_w131_7045_stage3 864 26 194 4195295 164427745 = (6164405, 299633361) := by decide +kernel
private theorem ug_w131_7045_stage3_4 : pluckerChunk 184 57 57 26 241 28 29 cML_ug_w131_7045_stage3 rIL_ug_w131_7045_stage3 864 26 168 6164405 299633361 = (7549451, 430641017) := by decide +kernel
private theorem ug_w131_7045_stage3_5 : pluckerChunk 184 57 57 26 241 28 29 cML_ug_w131_7045_stage3 rIL_ug_w131_7045_stage3 864 26 142 7549451 430641017 = (8350433, 527079259) := by decide +kernel
private theorem ug_w131_7045_stage3_6 : pluckerChunk 184 57 57 26 241 28 29 cML_ug_w131_7045_stage3 rIL_ug_w131_7045_stage3 864 26 116 8350433 527079259 = (8595912, 562803080) := by decide +kernel
private theorem ug_w131_7045_stage3_7 : pluckerChunk 184 57 57 26 241 28 29 cML_ug_w131_7045_stage3 rIL_ug_w131_7045_stage3 864 26 90 8595912 562803080 = (8600077, 563515713) := by decide +kernel
private theorem ug_w131_7045_stage3_8 : pluckerChunk 184 57 57 26 241 28 29 cML_ug_w131_7045_stage3 rIL_ug_w131_7045_stage3 864 26 64 8600077 563515713 = (8600077, 563515713) := by decide +kernel
private theorem ug_w131_7045_stage3_9 : pluckerChunk 184 57 57 26 241 28 29 cML_ug_w131_7045_stage3 rIL_ug_w131_7045_stage3 864 26 38 8600077 563515713 = (8600077, 563515713) := by decide +kernel
private theorem ug_w131_7045_stage3_10 : pluckerChunk 184 57 57 26 241 28 29 cML_ug_w131_7045_stage3 rIL_ug_w131_7045_stage3 864 26 12 8600077 563515713 = (8600077, 563515713) := by decide +kernel
private theorem ug_w131_7045_stage3_11 : pluckerChunk 184 57 57 26 241 28 29 cML_ug_w131_7045_stage3 rIL_ug_w131_7045_stage3 864 12 0 8600077 563515713 = (8600077, 563515713) := by decide +kernel
private theorem ug_w131_7045_stage3 : pluckerUGFast 184 57 57 26 241 28 = (8600077, 563515713) := by
  apply pluckerUGFast_of_chunk cMF_ug_w131_7045_stage3 root_ug_w131_7045_stage3 cm_ug_w131_7045_stage3 rl_ug_w131_7045_stage3
  rw [show 57 + 241 = 26 + 272 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage3_0]
  rw [show 272 = 26 + 246 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage3_1]
  rw [show 246 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage3_2]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage3_3]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage3_4]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage3_5]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage3_6]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage3_7]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage3_8]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage3_9]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage3_10]
  exact ug_w131_7045_stage3_11
private def cML_other_w131_7045_stage3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_other_w131_7045_stage3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648, 681, 714, 748, 782, 817, 852]
private theorem cMF_other_w131_7045_stage3 : cFastB 57 57 26 241 57 57 = 864 := by decide +kernel
private theorem root_other_w131_7045_stage3 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_other_w131_7045_stage3 : buildCMid 57 57 26 241 (nmin (184 + 1) 57) 0 = cML_other_w131_7045_stage3 := by decide +kernel
private theorem rl_other_w131_7045_stage3 : buildRInf 16 864 200 1 = rIL_other_w131_7045_stage3 := by decide +kernel
private theorem other_w131_7045_stage3_0 : pluckerChunk 184 57 57 26 241 16 29 cML_other_w131_7045_stage3 rIL_other_w131_7045_stage3 864 26 272 0 0 = (271229, 5107689) := by decide +kernel
private theorem other_w131_7045_stage3_1 : pluckerChunk 184 57 57 26 241 16 29 cML_other_w131_7045_stage3 rIL_other_w131_7045_stage3 864 26 246 271229 5107689 = (1848753, 38909229) := by decide +kernel
private theorem other_w131_7045_stage3_2 : pluckerChunk 184 57 57 26 241 16 29 cML_other_w131_7045_stage3 rIL_other_w131_7045_stage3 864 26 220 1848753 38909229 = (4630851, 123951061) := by decide +kernel
private theorem other_w131_7045_stage3_3 : pluckerChunk 184 57 57 26 241 16 29 cML_other_w131_7045_stage3 rIL_other_w131_7045_stage3 864 26 194 4630851 123951061 = (6900495, 249242097) := by decide +kernel
private theorem other_w131_7045_stage3_4 : pluckerChunk 184 57 57 26 241 16 29 cML_other_w131_7045_stage3 rIL_other_w131_7045_stage3 864 26 168 6900495 249242097 = (8586075, 385962941) := by decide +kernel
private theorem other_w131_7045_stage3_5 : pluckerChunk 184 57 57 26 241 16 29 cML_other_w131_7045_stage3 rIL_other_w131_7045_stage3 864 26 142 8586075 385962941 = (9687591, 503742265) := by decide +kernel
private theorem other_w131_7045_stage3_6 : pluckerChunk 184 57 57 26 241 16 29 cML_other_w131_7045_stage3 rIL_other_w131_7045_stage3 864 26 116 9687591 503742265 = (10207444, 572535809) := by decide +kernel
private theorem other_w131_7045_stage3_7 : pluckerChunk 184 57 57 26 241 16 29 cML_other_w131_7045_stage3 rIL_other_w131_7045_stage3 864 26 90 10207444 572535809 = (10285757, 584764871) := by decide +kernel
private theorem other_w131_7045_stage3_8 : pluckerChunk 184 57 57 26 241 16 29 cML_other_w131_7045_stage3 rIL_other_w131_7045_stage3 864 26 64 10285757 584764871 = (10285757, 584764871) := by decide +kernel
private theorem other_w131_7045_stage3_9 : pluckerChunk 184 57 57 26 241 16 29 cML_other_w131_7045_stage3 rIL_other_w131_7045_stage3 864 26 38 10285757 584764871 = (10285757, 584764871) := by decide +kernel
private theorem other_w131_7045_stage3_10 : pluckerChunk 184 57 57 26 241 16 29 cML_other_w131_7045_stage3 rIL_other_w131_7045_stage3 864 26 12 10285757 584764871 = (10285757, 584764871) := by decide +kernel
private theorem other_w131_7045_stage3_11 : pluckerChunk 184 57 57 26 241 16 29 cML_other_w131_7045_stage3 rIL_other_w131_7045_stage3 864 12 0 10285757 584764871 = (10285757, 584764871) := by decide +kernel
private theorem other_w131_7045_stage3 : pluckerUGFast 184 57 57 26 241 16 = (10285757, 584764871) := by
  apply pluckerUGFast_of_chunk cMF_other_w131_7045_stage3 root_other_w131_7045_stage3 cm_other_w131_7045_stage3 rl_other_w131_7045_stage3
  rw [show 57 + 241 = 26 + 272 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage3_0]
  rw [show 272 = 26 + 246 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage3_1]
  rw [show 246 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage3_2]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage3_3]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage3_4]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage3_5]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage3_6]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage3_7]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage3_8]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage3_9]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage3_10]
  exact other_w131_7045_stage3_11
theorem w131_7045_stage3 : skewCheck 1761 2030 25000 16 ⟨135,184,57,57,26,28,172⟩ = true :=
  skewCheck_of_vals stats_w131_7045_stage3 rank_w131_7045_stage3 other_w131_7045_stage3 ug_w131_7045_stage3 (by decide +kernel)

private theorem stats_w131_7045_stage4 : triStatsFast 184 58 58 27 = (139776, 14818720, 5235608) := by decide +kernel
private theorem rank_w131_7045_stage4_0 : triRankChunk 135 58 58 27 70 115 0 = 489974 := by decide +kernel
private theorem rank_w131_7045_stage4_1 : triRankChunk 135 58 58 27 70 45 489974 = 3964844 := by decide +kernel
private theorem rank_w131_7045_stage4_2 : triRankChunk 135 58 58 27 45 0 3964844 = 5483949 := by decide +kernel
private theorem rank_w131_7045_stage4 : triRankFastB 135 184 58 58 27 = 5483949 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 70 + 115 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_stage4_0]
  rw [show 115 = 70 + 45 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_stage4_1]
  exact rank_w131_7045_stage4_2
private def cML_ug_w131_7045_stage4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_ug_w131_7045_stage4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 546, 585, 625, 665, 706, 747, 789, 831, 874]
private theorem cMF_ug_w131_7045_stage4 : cFastB 58 58 27 242 58 58 = 896 := by decide +kernel
private theorem root_ug_w131_7045_stage4 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem cm_ug_w131_7045_stage4 : buildCMid 58 58 27 242 (nmin (184 + 1) 58) 0 = cML_ug_w131_7045_stage4 := by decide +kernel
private theorem rl_ug_w131_7045_stage4 : buildRInf 25 896 200 1 = rIL_ug_w131_7045_stage4 := by decide +kernel
private theorem ug_w131_7045_stage4_0 : pluckerChunk 184 58 58 27 242 25 29 cML_ug_w131_7045_stage4 rIL_ug_w131_7045_stage4 896 26 274 0 0 = (255668, 7115940) := by decide +kernel
private theorem ug_w131_7045_stage4_1 : pluckerChunk 184 58 58 27 242 25 29 cML_ug_w131_7045_stage4 rIL_ug_w131_7045_stage4 896 26 248 255668 7115940 = (1733976, 52108179) := by decide +kernel
private theorem ug_w131_7045_stage4_2 : pluckerChunk 184 58 58 27 242 25 29 cML_ug_w131_7045_stage4 rIL_ug_w131_7045_stage4 896 26 222 1733976 52108179 = (4383486, 157102349) := by decide +kernel
private theorem ug_w131_7045_stage4_3 : pluckerChunk 184 58 58 27 242 25 29 cML_ug_w131_7045_stage4 rIL_ug_w131_7045_stage4 896 26 196 4383486 157102349 = (6508050, 294406503) := by decide +kernel
private theorem ug_w131_7045_stage4_4 : pluckerChunk 184 58 58 27 242 25 29 cML_ug_w131_7045_stage4 rIL_ug_w131_7045_stage4 896 26 170 6508050 294406503 = (8026918, 431951313) := by decide +kernel
private theorem ug_w131_7045_stage4_5 : pluckerChunk 184 58 58 27 242 25 29 cML_ug_w131_7045_stage4 rIL_ug_w131_7045_stage4 896 26 144 8026918 431951313 = (8940090, 538240581) := by decide +kernel
private theorem ug_w131_7045_stage4_6 : pluckerChunk 184 58 58 27 242 25 29 cML_ug_w131_7045_stage4 rIL_ug_w131_7045_stage4 896 26 118 8940090 538240581 = (9265056, 584295923) := by decide +kernel
private theorem ug_w131_7045_stage4_7 : pluckerChunk 184 58 58 27 242 25 29 cML_ug_w131_7045_stage4 rIL_ug_w131_7045_stage4 896 26 92 9265056 584295923 = (9278649, 586556760) := by decide +kernel
private theorem ug_w131_7045_stage4_8 : pluckerChunk 184 58 58 27 242 25 29 cML_ug_w131_7045_stage4 rIL_ug_w131_7045_stage4 896 26 66 9278649 586556760 = (9278649, 586556760) := by decide +kernel
private theorem ug_w131_7045_stage4_9 : pluckerChunk 184 58 58 27 242 25 29 cML_ug_w131_7045_stage4 rIL_ug_w131_7045_stage4 896 26 40 9278649 586556760 = (9278649, 586556760) := by decide +kernel
private theorem ug_w131_7045_stage4_10 : pluckerChunk 184 58 58 27 242 25 29 cML_ug_w131_7045_stage4 rIL_ug_w131_7045_stage4 896 26 14 9278649 586556760 = (9278649, 586556760) := by decide +kernel
private theorem ug_w131_7045_stage4_11 : pluckerChunk 184 58 58 27 242 25 29 cML_ug_w131_7045_stage4 rIL_ug_w131_7045_stage4 896 14 0 9278649 586556760 = (9278649, 586556760) := by decide +kernel
private theorem ug_w131_7045_stage4 : pluckerUGFast 184 58 58 27 242 25 = (9278649, 586556760) := by
  apply pluckerUGFast_of_chunk cMF_ug_w131_7045_stage4 root_ug_w131_7045_stage4 cm_ug_w131_7045_stage4 rl_ug_w131_7045_stage4
  rw [show 58 + 242 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage4_0]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage4_1]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage4_2]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage4_3]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage4_4]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage4_5]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage4_6]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage4_7]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage4_8]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage4_9]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage4_10]
  exact ug_w131_7045_stage4_11
private def cML_other_w131_7045_stage4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_other_w131_7045_stage4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655, 690, 726, 762, 799, 836, 874]
private theorem cMF_other_w131_7045_stage4 : cFastB 58 58 27 242 58 58 = 896 := by decide +kernel
private theorem root_other_w131_7045_stage4 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem cm_other_w131_7045_stage4 : buildCMid 58 58 27 242 (nmin (184 + 1) 58) 0 = cML_other_w131_7045_stage4 := by decide +kernel
private theorem rl_other_w131_7045_stage4 : buildRInf 19 896 200 1 = rIL_other_w131_7045_stage4 := by decide +kernel
private theorem other_w131_7045_stage4_0 : pluckerChunk 184 58 58 27 242 19 29 cML_other_w131_7045_stage4 rIL_other_w131_7045_stage4 896 26 274 0 0 = (266042, 5808228) := by decide +kernel
private theorem other_w131_7045_stage4_1 : pluckerChunk 184 58 58 27 242 19 29 cML_other_w131_7045_stage4 rIL_other_w131_7045_stage4 896 26 248 266042 5808228 = (1810494, 43538433) := by decide +kernel
private theorem other_w131_7045_stage4_2 : pluckerChunk 184 58 58 27 242 19 29 cML_other_w131_7045_stage4 rIL_other_w131_7045_stage4 896 26 222 1810494 43538433 = (4604983, 136454665) := by decide +kernel
private theorem other_w131_7045_stage4_3 : pluckerChunk 184 58 58 27 242 19 29 cML_other_w131_7045_stage4 rIL_other_w131_7045_stage4 896 26 196 4604983 136454665 = (6884845, 268496445) := by decide +kernel
private theorem other_w131_7045_stage4_4 : pluckerChunk 184 58 58 27 242 19 29 cML_other_w131_7045_stage4 rIL_other_w131_7045_stage4 896 26 170 6884845 268496445 = (8559011, 408854377) := by decide +kernel
private theorem other_w131_7045_stage4_5 : pluckerChunk 184 58 58 27 242 19 29 cML_other_w131_7045_stage4 rIL_other_w131_7045_stage4 896 26 144 8559011 408854377 = (9627481, 526032269) := by decide +kernel
private theorem other_w131_7045_stage4_6 : pluckerChunk 184 58 58 27 242 19 29 cML_other_w131_7045_stage4 rIL_other_w131_7045_stage4 896 26 118 9627481 526032269 = (10095475, 589255634) := by decide +kernel
private theorem other_w131_7045_stage4_7 : pluckerChunk 184 58 58 27 242 19 29 cML_other_w131_7045_stage4 rIL_other_w131_7045_stage4 896 26 92 10095475 589255634 = (10147334, 597499606) := by decide +kernel
private theorem other_w131_7045_stage4_8 : pluckerChunk 184 58 58 27 242 19 29 cML_other_w131_7045_stage4 rIL_other_w131_7045_stage4 896 26 66 10147334 597499606 = (10147334, 597499606) := by decide +kernel
private theorem other_w131_7045_stage4_9 : pluckerChunk 184 58 58 27 242 19 29 cML_other_w131_7045_stage4 rIL_other_w131_7045_stage4 896 26 40 10147334 597499606 = (10147334, 597499606) := by decide +kernel
private theorem other_w131_7045_stage4_10 : pluckerChunk 184 58 58 27 242 19 29 cML_other_w131_7045_stage4 rIL_other_w131_7045_stage4 896 26 14 10147334 597499606 = (10147334, 597499606) := by decide +kernel
private theorem other_w131_7045_stage4_11 : pluckerChunk 184 58 58 27 242 19 29 cML_other_w131_7045_stage4 rIL_other_w131_7045_stage4 896 14 0 10147334 597499606 = (10147334, 597499606) := by decide +kernel
private theorem other_w131_7045_stage4 : pluckerUGFast 184 58 58 27 242 19 = (10147334, 597499606) := by
  apply pluckerUGFast_of_chunk cMF_other_w131_7045_stage4 root_other_w131_7045_stage4 cm_other_w131_7045_stage4 rl_other_w131_7045_stage4
  rw [show 58 + 242 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage4_0]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage4_1]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage4_2]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage4_3]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage4_4]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage4_5]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage4_6]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage4_7]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage4_8]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage4_9]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage4_10]
  exact other_w131_7045_stage4_11
theorem w131_7045_stage4 : skewCheck 1761 2030 25000 19 ⟨135,184,58,58,27,25,174⟩ = true :=
  skewCheck_of_vals stats_w131_7045_stage4 rank_w131_7045_stage4 other_w131_7045_stage4 ug_w131_7045_stage4 (by decide +kernel)

private theorem stats_w131_7045_stage5 : triStatsFast 184 57 57 26 = (135216, 14303664, 4972698) := by decide +kernel
private theorem rank_w131_7045_stage5_0 : triRankChunk 135 57 57 26 70 115 0 = 463879 := by decide +kernel
private theorem rank_w131_7045_stage5_1 : triRankChunk 135 57 57 26 70 45 463879 = 3818966 := by decide +kernel
private theorem rank_w131_7045_stage5_2 : triRankChunk 135 57 57 26 45 0 3818966 = 5321541 := by decide +kernel
private theorem rank_w131_7045_stage5 : triRankFastB 135 184 57 57 26 = 5321541 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 70 + 115 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_stage5_0]
  rw [show 115 = 70 + 45 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_stage5_1]
  exact rank_w131_7045_stage5_2
private def cML_ug_w131_7045_stage5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_ug_w131_7045_stage5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723, 762, 801, 841]
private theorem cMF_ug_w131_7045_stage5 : cFastB 57 57 26 241 57 57 = 864 := by decide +kernel
private theorem root_ug_w131_7045_stage5 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_ug_w131_7045_stage5 : buildCMid 57 57 26 241 (nmin (184 + 1) 57) 0 = cML_ug_w131_7045_stage5 := by decide +kernel
private theorem rl_ug_w131_7045_stage5 : buildRInf 22 864 200 1 = rIL_ug_w131_7045_stage5 := by decide +kernel
private theorem ug_w131_7045_stage5_0 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w131_7045_stage5 rIL_ug_w131_7045_stage5 864 26 272 0 0 = (260855, 6477645) := by decide +kernel
private theorem ug_w131_7045_stage5_1 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w131_7045_stage5 rIL_ug_w131_7045_stage5 864 26 246 260855 6477645 = (1772235, 47938083) := by decide +kernel
private theorem ug_w131_7045_stage5_2 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w131_7045_stage5 rIL_ug_w131_7045_stage5 864 26 220 1772235 47938083 = (4408937, 145878740) := by decide +kernel
private theorem ug_w131_7045_stage5_3 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w131_7045_stage5 rIL_ug_w131_7045_stage5 864 26 194 4408937 145878740 = (6519955, 277457902) := by decide +kernel
private theorem ug_w131_7045_stage5_4 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w131_7045_stage5 rIL_ug_w131_7045_stage5 864 26 168 6519955 277457902 = (8046909, 412218320) := by decide +kernel
private theorem ug_w131_7045_stage5_5 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w131_7045_stage5 rIL_ug_w131_7045_stage5 864 26 142 8046909 412218320 = (8989799, 519788666) := by decide +kernel
private theorem ug_w131_7045_stage5_6 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w131_7045_stage5 rIL_ug_w131_7045_stage5 864 26 116 8989799 519788666 = (9358625, 571216429) := by decide +kernel
private theorem ug_w131_7045_stage5_7 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w131_7045_stage5 rIL_ug_w131_7045_stage5 864 26 90 9358625 571216429 = (9382748, 575160309) := by decide +kernel
private theorem ug_w131_7045_stage5_8 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w131_7045_stage5 rIL_ug_w131_7045_stage5 864 26 64 9382748 575160309 = (9382748, 575160309) := by decide +kernel
private theorem ug_w131_7045_stage5_9 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w131_7045_stage5 rIL_ug_w131_7045_stage5 864 26 38 9382748 575160309 = (9382748, 575160309) := by decide +kernel
private theorem ug_w131_7045_stage5_10 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w131_7045_stage5 rIL_ug_w131_7045_stage5 864 26 12 9382748 575160309 = (9382748, 575160309) := by decide +kernel
private theorem ug_w131_7045_stage5_11 : pluckerChunk 184 57 57 26 241 22 29 cML_ug_w131_7045_stage5 rIL_ug_w131_7045_stage5 864 12 0 9382748 575160309 = (9382748, 575160309) := by decide +kernel
private theorem ug_w131_7045_stage5 : pluckerUGFast 184 57 57 26 241 22 = (9382748, 575160309) := by
  apply pluckerUGFast_of_chunk cMF_ug_w131_7045_stage5 root_ug_w131_7045_stage5 cm_ug_w131_7045_stage5 rl_ug_w131_7045_stage5
  rw [show 57 + 241 = 26 + 272 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage5_0]
  rw [show 272 = 26 + 246 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage5_1]
  rw [show 246 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage5_2]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage5_3]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage5_4]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage5_5]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage5_6]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage5_7]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage5_8]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage5_9]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage5_10]
  exact ug_w131_7045_stage5_11
private def cML_other_w131_7045_stage5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_other_w131_7045_stage5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713, 751, 789, 828]
private theorem cMF_other_w131_7045_stage5 : cFastB 57 57 26 241 57 57 = 864 := by decide +kernel
private theorem root_other_w131_7045_stage5 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_other_w131_7045_stage5 : buildCMid 57 57 26 241 (nmin (184 + 1) 57) 0 = cML_other_w131_7045_stage5 := by decide +kernel
private theorem rl_other_w131_7045_stage5 : buildRInf 21 864 200 1 = rIL_other_w131_7045_stage5 := by decide +kernel
private theorem other_w131_7045_stage5_0 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w131_7045_stage5 rIL_other_w131_7045_stage5 864 26 272 0 0 = (262584, 6257964) := by decide +kernel
private theorem other_w131_7045_stage5_1 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w131_7045_stage5 rIL_other_w131_7045_stage5 864 26 246 262584 6257964 = (1784988, 46497039) := by decide +kernel
private theorem other_w131_7045_stage5_2 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w131_7045_stage5 rIL_other_w131_7045_stage5 864 26 220 1784988 46497039 = (4445214, 142477072) := by decide +kernel
private theorem other_w131_7045_stage5_3 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w131_7045_stage5 rIL_other_w131_7045_stage5 864 26 194 4445214 142477072 = (6581062, 273228576) := by decide +kernel
private theorem other_w131_7045_stage5_4 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w131_7045_stage5 rIL_other_w131_7045_stage5 864 26 168 6581062 273228576 = (8132846, 408452496) := by decide +kernel
private theorem other_w131_7045_stage5_5 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w131_7045_stage5 rIL_other_w131_7045_stage5 864 26 142 8132846 408452496 = (9100566, 517777504) := by decide +kernel
private theorem other_w131_7045_stage5_6 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w131_7045_stage5 rIL_other_w131_7045_stage5 864 26 116 9100566 517777504 = (9492367, 571980311) := by decide +kernel
private theorem other_w131_7045_stage5_7 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w131_7045_stage5 rIL_other_w131_7045_stage5 864 26 90 9492367 571980311 = (9522438, 576860258) := by decide +kernel
private theorem other_w131_7045_stage5_8 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w131_7045_stage5 rIL_other_w131_7045_stage5 864 26 64 9522438 576860258 = (9522438, 576860258) := by decide +kernel
private theorem other_w131_7045_stage5_9 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w131_7045_stage5 rIL_other_w131_7045_stage5 864 26 38 9522438 576860258 = (9522438, 576860258) := by decide +kernel
private theorem other_w131_7045_stage5_10 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w131_7045_stage5 rIL_other_w131_7045_stage5 864 26 12 9522438 576860258 = (9522438, 576860258) := by decide +kernel
private theorem other_w131_7045_stage5_11 : pluckerChunk 184 57 57 26 241 21 29 cML_other_w131_7045_stage5 rIL_other_w131_7045_stage5 864 12 0 9522438 576860258 = (9522438, 576860258) := by decide +kernel
private theorem other_w131_7045_stage5 : pluckerUGFast 184 57 57 26 241 21 = (9522438, 576860258) := by
  apply pluckerUGFast_of_chunk cMF_other_w131_7045_stage5 root_other_w131_7045_stage5 cm_other_w131_7045_stage5 rl_other_w131_7045_stage5
  rw [show 57 + 241 = 26 + 272 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage5_0]
  rw [show 272 = 26 + 246 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage5_1]
  rw [show 246 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage5_2]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage5_3]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage5_4]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage5_5]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage5_6]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage5_7]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage5_8]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage5_9]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage5_10]
  exact other_w131_7045_stage5_11
theorem w131_7045_stage5 : skewCheck 1761 2030 25000 21 ⟨135,184,57,57,26,22,174⟩ = true :=
  skewCheck_of_vals stats_w131_7045_stage5 rank_w131_7045_stage5 other_w131_7045_stage5 ug_w131_7045_stage5 (by decide +kernel)

private theorem stats_w131_7045_stage6 : triStatsFast 188 58 58 23 = (138240, 14931720, 5096080) := by decide +kernel
private theorem rank_w131_7045_stage6_0 : triRankChunk 138 58 58 23 70 119 0 = 452072 := by decide +kernel
private theorem rank_w131_7045_stage6_1 : triRankChunk 138 58 58 23 70 49 452072 = 3770340 := by decide +kernel
private theorem rank_w131_7045_stage6_2 : triRankChunk 138 58 58 23 49 0 3770340 = 5571375 := by decide +kernel
private theorem rank_w131_7045_stage6 : triRankFastB 138 188 58 58 23 = 5571375 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 70 + 119 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_stage6_0]
  rw [show 119 = 70 + 49 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_stage6_1]
  exact rank_w131_7045_stage6_2
private def cML_ug_w131_7045_stage6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_ug_w131_7045_stage6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693, 732, 772, 812, 853]
private theorem cMF_ug_w131_7045_stage6 : cFastB 58 58 23 246 58 58 = 864 := by decide +kernel
private theorem root_ug_w131_7045_stage6 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_ug_w131_7045_stage6 : buildCMid 58 58 23 246 (nmin (188 + 1) 58) 0 = cML_ug_w131_7045_stage6 := by decide +kernel
private theorem rl_ug_w131_7045_stage6 : buildRInf 23 864 200 1 = rIL_ug_w131_7045_stage6 := by decide +kernel
private theorem ug_w131_7045_stage6_0 : pluckerChunk 188 58 58 23 246 23 29 cML_ug_w131_7045_stage6 rIL_ug_w131_7045_stage6 864 26 278 0 0 = (266042, 6872396) := by decide +kernel
private theorem ug_w131_7045_stage6_1 : pluckerChunk 188 58 58 23 246 23 29 cML_ug_w131_7045_stage6 rIL_ug_w131_7045_stage6 864 26 252 266042 6872396 = (1808568, 50748811) := by decide +kernel
private theorem ug_w131_7045_stage6_2 : pluckerChunk 188 58 58 23 246 23 29 cML_ug_w131_7045_stage6 rIL_ug_w131_7045_stage6 864 26 226 1808568 50748811 = (4495478, 152801762) := by decide +kernel
private theorem ug_w131_7045_stage6_3 : pluckerChunk 188 58 58 23 246 23 29 cML_ug_w131_7045_stage6 rIL_ug_w131_7045_stage6 864 26 200 4495478 152801762 = (6671860, 289878650) := by decide +kernel
private theorem ug_w131_7045_stage6_4 : pluckerChunk 188 58 58 23 246 23 29 cML_ug_w131_7045_stage6 rIL_ug_w131_7045_stage6 864 26 174 6671860 289878650 = (8264178, 431491498) := by decide +kernel
private theorem ug_w131_7045_stage6_5 : pluckerChunk 188 58 58 23 246 23 29 cML_ug_w131_7045_stage6 rIL_ug_w131_7045_stage6 864 26 148 8264178 431491498 = (9272432, 547268978) := by decide +kernel
private theorem ug_w131_7045_stage6_6 : pluckerChunk 188 58 58 23 246 23 29 cML_ug_w131_7045_stage6 rIL_ug_w131_7045_stage6 864 26 122 9272432 547268978 = (9701842, 607572537) := by decide +kernel
private theorem ug_w131_7045_stage6_7 : pluckerChunk 188 58 58 23 246 23 29 cML_ug_w131_7045_stage6 rIL_ug_w131_7045_stage6 864 26 96 9701842 607572537 = (9741222, 614056237) := by decide +kernel
private theorem ug_w131_7045_stage6_8 : pluckerChunk 188 58 58 23 246 23 29 cML_ug_w131_7045_stage6 rIL_ug_w131_7045_stage6 864 26 70 9741222 614056237 = (9741222, 614056237) := by decide +kernel
private theorem ug_w131_7045_stage6_9 : pluckerChunk 188 58 58 23 246 23 29 cML_ug_w131_7045_stage6 rIL_ug_w131_7045_stage6 864 26 44 9741222 614056237 = (9741222, 614056237) := by decide +kernel
private theorem ug_w131_7045_stage6_10 : pluckerChunk 188 58 58 23 246 23 29 cML_ug_w131_7045_stage6 rIL_ug_w131_7045_stage6 864 26 18 9741222 614056237 = (9741222, 614056237) := by decide +kernel
private theorem ug_w131_7045_stage6_11 : pluckerChunk 188 58 58 23 246 23 29 cML_ug_w131_7045_stage6 rIL_ug_w131_7045_stage6 864 18 0 9741222 614056237 = (9741222, 614056237) := by decide +kernel
private theorem ug_w131_7045_stage6 : pluckerUGFast 188 58 58 23 246 23 = (9741222, 614056237) := by
  apply pluckerUGFast_of_chunk cMF_ug_w131_7045_stage6 root_ug_w131_7045_stage6 cm_ug_w131_7045_stage6 rl_ug_w131_7045_stage6
  rw [show 58 + 246 = 26 + 278 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage6_0]
  rw [show 278 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage6_1]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage6_2]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage6_3]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage6_4]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage6_5]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage6_6]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage6_7]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage6_8]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage6_9]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage6_10]
  exact ug_w131_7045_stage6_11
private def cML_other_w131_7045_stage6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_other_w131_7045_stage6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693, 732, 772, 812, 853]
private theorem cMF_other_w131_7045_stage6 : cFastB 58 58 23 246 58 58 = 864 := by decide +kernel
private theorem root_other_w131_7045_stage6 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_other_w131_7045_stage6 : buildCMid 58 58 23 246 (nmin (188 + 1) 58) 0 = cML_other_w131_7045_stage6 := by decide +kernel
private theorem rl_other_w131_7045_stage6 : buildRInf 23 864 200 1 = rIL_other_w131_7045_stage6 := by decide +kernel
private theorem other_w131_7045_stage6_0 : pluckerChunk 188 58 58 23 246 23 29 cML_other_w131_7045_stage6 rIL_other_w131_7045_stage6 864 26 278 0 0 = (266042, 6872396) := by decide +kernel
private theorem other_w131_7045_stage6_1 : pluckerChunk 188 58 58 23 246 23 29 cML_other_w131_7045_stage6 rIL_other_w131_7045_stage6 864 26 252 266042 6872396 = (1808568, 50748811) := by decide +kernel
private theorem other_w131_7045_stage6_2 : pluckerChunk 188 58 58 23 246 23 29 cML_other_w131_7045_stage6 rIL_other_w131_7045_stage6 864 26 226 1808568 50748811 = (4495478, 152801762) := by decide +kernel
private theorem other_w131_7045_stage6_3 : pluckerChunk 188 58 58 23 246 23 29 cML_other_w131_7045_stage6 rIL_other_w131_7045_stage6 864 26 200 4495478 152801762 = (6671860, 289878650) := by decide +kernel
private theorem other_w131_7045_stage6_4 : pluckerChunk 188 58 58 23 246 23 29 cML_other_w131_7045_stage6 rIL_other_w131_7045_stage6 864 26 174 6671860 289878650 = (8264178, 431491498) := by decide +kernel
private theorem other_w131_7045_stage6_5 : pluckerChunk 188 58 58 23 246 23 29 cML_other_w131_7045_stage6 rIL_other_w131_7045_stage6 864 26 148 8264178 431491498 = (9272432, 547268978) := by decide +kernel
private theorem other_w131_7045_stage6_6 : pluckerChunk 188 58 58 23 246 23 29 cML_other_w131_7045_stage6 rIL_other_w131_7045_stage6 864 26 122 9272432 547268978 = (9701842, 607572537) := by decide +kernel
private theorem other_w131_7045_stage6_7 : pluckerChunk 188 58 58 23 246 23 29 cML_other_w131_7045_stage6 rIL_other_w131_7045_stage6 864 26 96 9701842 607572537 = (9741222, 614056237) := by decide +kernel
private theorem other_w131_7045_stage6_8 : pluckerChunk 188 58 58 23 246 23 29 cML_other_w131_7045_stage6 rIL_other_w131_7045_stage6 864 26 70 9741222 614056237 = (9741222, 614056237) := by decide +kernel
private theorem other_w131_7045_stage6_9 : pluckerChunk 188 58 58 23 246 23 29 cML_other_w131_7045_stage6 rIL_other_w131_7045_stage6 864 26 44 9741222 614056237 = (9741222, 614056237) := by decide +kernel
private theorem other_w131_7045_stage6_10 : pluckerChunk 188 58 58 23 246 23 29 cML_other_w131_7045_stage6 rIL_other_w131_7045_stage6 864 26 18 9741222 614056237 = (9741222, 614056237) := by decide +kernel
private theorem other_w131_7045_stage6_11 : pluckerChunk 188 58 58 23 246 23 29 cML_other_w131_7045_stage6 rIL_other_w131_7045_stage6 864 18 0 9741222 614056237 = (9741222, 614056237) := by decide +kernel
private theorem other_w131_7045_stage6 : pluckerUGFast 188 58 58 23 246 23 = (9741222, 614056237) := by
  apply pluckerUGFast_of_chunk cMF_other_w131_7045_stage6 root_other_w131_7045_stage6 cm_other_w131_7045_stage6 rl_other_w131_7045_stage6
  rw [show 58 + 246 = 26 + 278 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage6_0]
  rw [show 278 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage6_1]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage6_2]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage6_3]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage6_4]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage6_5]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage6_6]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage6_7]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage6_8]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage6_9]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage6_10]
  exact other_w131_7045_stage6_11
theorem w131_7045_stage6 : skewCheck 1761 2030 25000 23 ⟨138,188,58,58,23,23,207⟩ = true :=
  skewCheck_of_vals stats_w131_7045_stage6 rank_w131_7045_stage6 other_w131_7045_stage6 ug_w131_7045_stage6 (by decide +kernel)

private theorem stats_w131_7045_stage7 : triStatsFast 179 54 54 21 = (114444, 11736681, 3918585) := by decide +kernel
private theorem rank_w131_7045_stage7_0 : triRankChunk 131 54 54 21 70 110 0 = 398362 := by decide +kernel
private theorem rank_w131_7045_stage7_1 : triRankChunk 131 54 54 21 70 40 398362 = 3326886 := by decide +kernel
private theorem rank_w131_7045_stage7_2 : triRankChunk 131 54 54 21 40 0 3326886 = 4380029 := by decide +kernel
private theorem rank_w131_7045_stage7 : triRankFastB 131 179 54 54 21 = 4380029 := by
  apply triRankFastB_of_chunk
  rw [show 179 + 1 = 70 + 110 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_stage7_0]
  rw [show 110 = 70 + 40 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_stage7_1]
  exact rank_w131_7045_stage7_2
private def cML_ug_w131_7045_stage7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 495, 517, 538, 558, 577, 595, 612, 628, 643, 657, 670, 682, 693, 703, 712, 720, 727, 733, 738, 742, 745, 747]
private def rIL_ug_w131_7045_stage7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 431, 466, 501, 537, 573, 610, 647, 685, 723]
private theorem cMF_ug_w131_7045_stage7 : cFastB 54 54 21 233 54 54 = 748 := by decide +kernel
private theorem root_ug_w131_7045_stage7 : Nat.sqrt 748 = 27 := by decide +kernel
private theorem cm_ug_w131_7045_stage7 : buildCMid 54 54 21 233 (nmin (179 + 1) 54) 0 = cML_ug_w131_7045_stage7 := by decide +kernel
private theorem rl_ug_w131_7045_stage7 : buildRInf 22 748 200 1 = rIL_ug_w131_7045_stage7 := by decide +kernel
private theorem ug_w131_7045_stage7_0 : pluckerChunk 179 54 54 21 233 22 27 cML_ug_w131_7045_stage7 rIL_ug_w131_7045_stage7 748 26 261 0 0 = (252210, 6263130) := by decide +kernel
private theorem ug_w131_7045_stage7_1 : pluckerChunk 179 54 54 21 233 22 27 cML_ug_w131_7045_stage7 rIL_ug_w131_7045_stage7 748 26 235 252210 6263130 = (1698680, 46060139) := by decide +kernel
private theorem ug_w131_7045_stage7_2 : pluckerChunk 179 54 54 21 233 22 27 cML_ug_w131_7045_stage7 rIL_ug_w131_7045_stage7 748 26 209 1698680 46060139 = (3891765, 133273531) := by decide +kernel
private theorem ug_w131_7045_stage7_3 : pluckerChunk 179 54 54 21 233 22 27 cML_ug_w131_7045_stage7 rIL_ug_w131_7045_stage7 748 26 183 3891765 133273531 = (5588499, 244501453) := by decide +kernel
private theorem ug_w131_7045_stage7_4 : pluckerChunk 179 54 54 21 233 22 27 cML_ug_w131_7045_stage7 rIL_ug_w131_7045_stage7 748 26 157 5588499 244501453 = (6779585, 353448551) := by decide +kernel
private theorem ug_w131_7045_stage7_5 : pluckerChunk 179 54 54 21 233 22 27 cML_ug_w131_7045_stage7 rIL_ug_w131_7045_stage7 748 26 131 6779585 353448551 = (7465023, 433821073) := by decide +kernel
private theorem ug_w131_7045_stage7_6 : pluckerChunk 179 54 54 21 233 22 27 cML_ug_w131_7045_stage7 rIL_ug_w131_7045_stage7 748 26 105 7465023 433821073 = (7669226, 462863567) := by decide +kernel
private theorem ug_w131_7045_stage7_7 : pluckerChunk 179 54 54 21 233 22 27 cML_ug_w131_7045_stage7 rIL_ug_w131_7045_stage7 748 26 79 7669226 462863567 = (7672030, 463333341) := by decide +kernel
private theorem ug_w131_7045_stage7_8 : pluckerChunk 179 54 54 21 233 22 27 cML_ug_w131_7045_stage7 rIL_ug_w131_7045_stage7 748 26 53 7672030 463333341 = (7672030, 463333341) := by decide +kernel
private theorem ug_w131_7045_stage7_9 : pluckerChunk 179 54 54 21 233 22 27 cML_ug_w131_7045_stage7 rIL_ug_w131_7045_stage7 748 26 27 7672030 463333341 = (7672030, 463333341) := by decide +kernel
private theorem ug_w131_7045_stage7_10 : pluckerChunk 179 54 54 21 233 22 27 cML_ug_w131_7045_stage7 rIL_ug_w131_7045_stage7 748 26 1 7672030 463333341 = (7672030, 463333341) := by decide +kernel
private theorem ug_w131_7045_stage7_11 : pluckerChunk 179 54 54 21 233 22 27 cML_ug_w131_7045_stage7 rIL_ug_w131_7045_stage7 748 1 0 7672030 463333341 = (7672030, 463333341) := by decide +kernel
private theorem ug_w131_7045_stage7 : pluckerUGFast 179 54 54 21 233 22 = (7672030, 463333341) := by
  apply pluckerUGFast_of_chunk cMF_ug_w131_7045_stage7 root_ug_w131_7045_stage7 cm_ug_w131_7045_stage7 rl_ug_w131_7045_stage7
  rw [show 54 + 233 = 26 + 261 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage7_0]
  rw [show 261 = 26 + 235 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage7_1]
  rw [show 235 = 26 + 209 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage7_2]
  rw [show 209 = 26 + 183 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage7_3]
  rw [show 183 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage7_4]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage7_5]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage7_6]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage7_7]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage7_8]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage7_9]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage7_10]
  exact ug_w131_7045_stage7_11
private def cML_other_w131_7045_stage7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 495, 517, 538, 558, 577, 595, 612, 628, 643, 657, 670, 682, 693, 703, 712, 720, 727, 733, 738, 742, 745, 747]
private def rIL_other_w131_7045_stage7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713]
private theorem cMF_other_w131_7045_stage7 : cFastB 54 54 21 233 54 54 = 748 := by decide +kernel
private theorem root_other_w131_7045_stage7 : Nat.sqrt 748 = 27 := by decide +kernel
private theorem cm_other_w131_7045_stage7 : buildCMid 54 54 21 233 (nmin (179 + 1) 54) 0 = cML_other_w131_7045_stage7 := by decide +kernel
private theorem rl_other_w131_7045_stage7 : buildRInf 21 748 200 1 = rIL_other_w131_7045_stage7 := by decide +kernel
private theorem other_w131_7045_stage7_0 : pluckerChunk 179 54 54 21 233 21 27 cML_other_w131_7045_stage7 rIL_other_w131_7045_stage7 748 26 261 0 0 = (253939, 6052094) := by decide +kernel
private theorem other_w131_7045_stage7_1 : pluckerChunk 179 54 54 21 233 21 27 cML_other_w131_7045_stage7 rIL_other_w131_7045_stage7 748 26 235 253939 6052094 = (1711363, 44691630) := by decide +kernel
private theorem other_w131_7045_stage7_2 : pluckerChunk 179 54 54 21 233 21 27 cML_other_w131_7045_stage7 rIL_other_w131_7045_stage7 748 26 209 1711363 44691630 = (3924931, 130381012) := by decide +kernel
private theorem other_w131_7045_stage7_3 : pluckerChunk 179 54 54 21 233 21 27 cML_other_w131_7045_stage7 rIL_other_w131_7045_stage7 748 26 183 3924931 130381012 = (5642543, 241127232) := by decide +kernel
private theorem other_w131_7045_stage7_4 : pluckerChunk 179 54 54 21 233 21 27 cML_other_w131_7045_stage7 rIL_other_w131_7045_stage7 748 26 157 5642543 241127232 = (6854507, 350678284) := by decide +kernel
private theorem other_w131_7045_stage7_5 : pluckerChunk 179 54 54 21 233 21 27 cML_other_w131_7045_stage7 rIL_other_w131_7045_stage7 748 26 131 6854507 350678284 = (7560823, 432740451) := by decide +kernel
private theorem other_w131_7045_stage7_6 : pluckerChunk 179 54 54 21 233 21 27 cML_other_w131_7045_stage7 rIL_other_w131_7045_stage7 748 26 105 7560823 432740451 = (7782226, 464005033) := by decide +kernel
private theorem other_w131_7045_stage7_7 : pluckerChunk 179 54 54 21 233 21 27 cML_other_w131_7045_stage7 rIL_other_w131_7045_stage7 748 26 79 7782226 464005033 = (7786548, 464722895) := by decide +kernel
private theorem other_w131_7045_stage7_8 : pluckerChunk 179 54 54 21 233 21 27 cML_other_w131_7045_stage7 rIL_other_w131_7045_stage7 748 26 53 7786548 464722895 = (7786548, 464722895) := by decide +kernel
private theorem other_w131_7045_stage7_9 : pluckerChunk 179 54 54 21 233 21 27 cML_other_w131_7045_stage7 rIL_other_w131_7045_stage7 748 26 27 7786548 464722895 = (7786548, 464722895) := by decide +kernel
private theorem other_w131_7045_stage7_10 : pluckerChunk 179 54 54 21 233 21 27 cML_other_w131_7045_stage7 rIL_other_w131_7045_stage7 748 26 1 7786548 464722895 = (7786548, 464722895) := by decide +kernel
private theorem other_w131_7045_stage7_11 : pluckerChunk 179 54 54 21 233 21 27 cML_other_w131_7045_stage7 rIL_other_w131_7045_stage7 748 1 0 7786548 464722895 = (7786548, 464722895) := by decide +kernel
private theorem other_w131_7045_stage7 : pluckerUGFast 179 54 54 21 233 21 = (7786548, 464722895) := by
  apply pluckerUGFast_of_chunk cMF_other_w131_7045_stage7 root_other_w131_7045_stage7 cm_other_w131_7045_stage7 rl_other_w131_7045_stage7
  rw [show 54 + 233 = 26 + 261 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage7_0]
  rw [show 261 = 26 + 235 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage7_1]
  rw [show 235 = 26 + 209 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage7_2]
  rw [show 209 = 26 + 183 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage7_3]
  rw [show 183 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage7_4]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage7_5]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage7_6]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage7_7]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage7_8]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage7_9]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage7_10]
  exact other_w131_7045_stage7_11
theorem w131_7045_stage7 : skewCheck 1761 2030 25000 21 ⟨131,179,54,54,21,22,225⟩ = true :=
  skewCheck_of_vals stats_w131_7045_stage7 rank_w131_7045_stage7 other_w131_7045_stage7 ug_w131_7045_stage7 (by decide +kernel)

private theorem stats_w131_7045_stage8 : triStatsFast 169 52 52 21 = (101376, 9839984, 3356848) := by decide +kernel
private theorem rank_w131_7045_stage8_0 : triRankChunk 124 52 52 21 70 100 0 = 414619 := by decide +kernel
private theorem rank_w131_7045_stage8_1 : triRankChunk 124 52 52 21 70 30 414619 = 3177559 := by decide +kernel
private theorem rank_w131_7045_stage8_2 : triRankChunk 124 52 52 21 30 0 3177559 = 3673109 := by decide +kernel
private theorem rank_w131_7045_stage8 : triRankFastB 124 169 52 52 21 = 3673109 := by
  apply triRankFastB_of_chunk
  rw [show 169 + 1 = 70 + 100 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_stage8_0]
  rw [show 100 = 70 + 30 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_stage8_1]
  exact rank_w131_7045_stage8_2
private def cML_ug_w131_7045_stage8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 494, 514, 533, 551, 568, 584, 599, 613, 626, 638, 649, 659, 668, 676, 683, 689, 694, 698, 701, 703]
private def rIL_ug_w131_7045_stage8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677]
private theorem cMF_ug_w131_7045_stage8 : cFastB 52 52 21 221 52 52 = 704 := by decide +kernel
private theorem root_ug_w131_7045_stage8 : Nat.sqrt 704 = 26 := by decide +kernel
private theorem cm_ug_w131_7045_stage8 : buildCMid 52 52 21 221 (nmin (169 + 1) 52) 0 = cML_ug_w131_7045_stage8 := by decide +kernel
private theorem rl_ug_w131_7045_stage8 : buildRInf 18 704 200 1 = rIL_ug_w131_7045_stage8 := by decide +kernel
private theorem ug_w131_7045_stage8_0 : pluckerChunk 169 52 52 21 221 18 26 cML_ug_w131_7045_stage8 rIL_ug_w131_7045_stage8 704 26 247 0 0 = (241836, 5038368) := by decide +kernel
private theorem ug_w131_7045_stage8_1 : pluckerChunk 169 52 52 21 221 18 26 cML_ug_w131_7045_stage8 rIL_ug_w131_7045_stage8 704 26 221 241836 5038368 = (1622582, 37512687) := by decide +kernel
private theorem ug_w131_7045_stage8_2 : pluckerChunk 169 52 52 21 221 18 26 cML_ug_w131_7045_stage8 rIL_ug_w131_7045_stage8 704 26 195 1622582 37512687 = (3578972, 109725978) := by decide +kernel
private theorem ug_w131_7045_stage8_3 : pluckerChunk 169 52 52 21 221 18 26 cML_ug_w131_7045_stage8 rIL_ug_w131_7045_stage8 704 26 169 3578972 109725978 = (5060738, 202709518) := by decide +kernel
private theorem ug_w131_7045_stage8_4 : pluckerChunk 169 52 52 21 221 18 26 cML_ug_w131_7045_stage8 rIL_ug_w131_7045_stage8 704 26 143 5060738 202709518 = (6066600, 291841210) := by decide +kernel
private theorem ug_w131_7045_stage8_5 : pluckerChunk 169 52 52 21 221 18 26 cML_ug_w131_7045_stage8 rIL_ug_w131_7045_stage8 704 26 117 6066600 291841210 = (6596597, 352377751) := by decide +kernel
private theorem ug_w131_7045_stage8_6 : pluckerChunk 169 52 52 21 221 18 26 cML_ug_w131_7045_stage8 rIL_ug_w131_7045_stage8 704 26 91 6596597 352377751 = (6707331, 367695367) := by decide +kernel
private theorem ug_w131_7045_stage8_7 : pluckerChunk 169 52 52 21 221 18 26 cML_ug_w131_7045_stage8 rIL_ug_w131_7045_stage8 704 26 65 6707331 367695367 = (6707358, 367699857) := by decide +kernel
private theorem ug_w131_7045_stage8_8 : pluckerChunk 169 52 52 21 221 18 26 cML_ug_w131_7045_stage8 rIL_ug_w131_7045_stage8 704 26 39 6707358 367699857 = (6707358, 367699857) := by decide +kernel
private theorem ug_w131_7045_stage8_9 : pluckerChunk 169 52 52 21 221 18 26 cML_ug_w131_7045_stage8 rIL_ug_w131_7045_stage8 704 26 13 6707358 367699857 = (6707358, 367699857) := by decide +kernel
private theorem ug_w131_7045_stage8_10 : pluckerChunk 169 52 52 21 221 18 26 cML_ug_w131_7045_stage8 rIL_ug_w131_7045_stage8 704 13 0 6707358 367699857 = (6707358, 367699857) := by decide +kernel
private theorem ug_w131_7045_stage8 : pluckerUGFast 169 52 52 21 221 18 = (6707358, 367699857) := by
  apply pluckerUGFast_of_chunk cMF_ug_w131_7045_stage8 root_ug_w131_7045_stage8 cm_ug_w131_7045_stage8 rl_ug_w131_7045_stage8
  rw [show 52 + 221 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage8_0]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage8_1]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage8_2]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage8_3]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage8_4]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage8_5]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage8_6]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage8_7]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage8_8]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage8_9]
  exact ug_w131_7045_stage8_10
private def cML_other_w131_7045_stage8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 494, 514, 533, 551, 568, 584, 599, 613, 626, 638, 649, 659, 668, 676, 683, 689, 694, 698, 701, 703]
private def rIL_other_w131_7045_stage8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676]
private theorem cMF_other_w131_7045_stage8 : cFastB 52 52 21 221 52 52 = 704 := by decide +kernel
private theorem root_other_w131_7045_stage8 : Nat.sqrt 704 = 26 := by decide +kernel
private theorem cm_other_w131_7045_stage8 : buildCMid 52 52 21 221 (nmin (169 + 1) 52) 0 = cML_other_w131_7045_stage8 := by decide +kernel
private theorem rl_other_w131_7045_stage8 : buildRInf 21 704 200 1 = rIL_other_w131_7045_stage8 := by decide +kernel
private theorem other_w131_7045_stage8_0 : pluckerChunk 169 52 52 21 221 21 26 cML_other_w131_7045_stage8 rIL_other_w131_7045_stage8 704 26 247 0 0 = (236649, 5640354) := by decide +kernel
private theorem other_w131_7045_stage8_1 : pluckerChunk 169 52 52 21 221 21 26 cML_other_w131_7045_stage8 rIL_other_w131_7045_stage8 704 26 221 236649 5640354 = (1584533, 41389920) := by decide +kernel
private theorem other_w131_7045_stage8_2 : pluckerChunk 169 52 52 21 221 21 26 cML_other_w131_7045_stage8 rIL_other_w131_7045_stage8 704 26 195 1584533 41389920 = (3481191, 117590976) := by decide +kernel
private theorem other_w131_7045_stage8_3 : pluckerChunk 169 52 52 21 221 21 26 cML_other_w131_7045_stage8 rIL_other_w131_7045_stage8 704 26 169 3481191 117590976 = (4902169, 211505576) := by decide +kernel
private theorem other_w131_7045_stage8_4 : pluckerChunk 169 52 52 21 221 21 26 cML_other_w131_7045_stage8 rIL_other_w131_7045_stage8 704 26 143 4902169 211505576 = (5847243, 298407352) := by decide +kernel
private theorem other_w131_7045_stage8_5 : pluckerChunk 169 52 52 21 221 21 26 cML_other_w131_7045_stage8 rIL_other_w131_7045_stage8 704 26 117 5847243 298407352 = (6316669, 353577667) := by decide +kernel
private theorem other_w131_7045_stage8_6 : pluckerChunk 169 52 52 21 221 21 26 cML_other_w131_7045_stage8 rIL_other_w131_7045_stage8 704 26 91 6316669 353577667 = (6392134, 364241618) := by decide +kernel
private theorem other_w131_7045_stage8_7 : pluckerChunk 169 52 52 21 221 21 26 cML_other_w131_7045_stage8 rIL_other_w131_7045_stage8 704 26 65 6392134 364241618 = (6392134, 364241618) := by decide +kernel
private theorem other_w131_7045_stage8_8 : pluckerChunk 169 52 52 21 221 21 26 cML_other_w131_7045_stage8 rIL_other_w131_7045_stage8 704 26 39 6392134 364241618 = (6392134, 364241618) := by decide +kernel
private theorem other_w131_7045_stage8_9 : pluckerChunk 169 52 52 21 221 21 26 cML_other_w131_7045_stage8 rIL_other_w131_7045_stage8 704 26 13 6392134 364241618 = (6392134, 364241618) := by decide +kernel
private theorem other_w131_7045_stage8_10 : pluckerChunk 169 52 52 21 221 21 26 cML_other_w131_7045_stage8 rIL_other_w131_7045_stage8 704 13 0 6392134 364241618 = (6392134, 364241618) := by decide +kernel
private theorem other_w131_7045_stage8 : pluckerUGFast 169 52 52 21 221 21 = (6392134, 364241618) := by
  apply pluckerUGFast_of_chunk cMF_other_w131_7045_stage8 root_other_w131_7045_stage8 cm_other_w131_7045_stage8 rl_other_w131_7045_stage8
  rw [show 52 + 221 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage8_0]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage8_1]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage8_2]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage8_3]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage8_4]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage8_5]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage8_6]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage8_7]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage8_8]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage8_9]
  exact other_w131_7045_stage8_10
theorem w131_7045_stage8 : skewCheck 1761 2030 25000 21 ⟨124,169,52,52,21,18,198⟩ = true :=
  skewCheck_of_vals stats_w131_7045_stage8 rank_w131_7045_stage8 other_w131_7045_stage8 ug_w131_7045_stage8 (by decide +kernel)

private theorem stats_w131_7045_stage9 : triStatsFast 161 49 49 19 = (85250, 7871830, 2645410) := by decide +kernel
private theorem rank_w131_7045_stage9_0 : triRankChunk 118 49 49 19 70 92 0 = 380994 := by decide +kernel
private theorem rank_w131_7045_stage9_1 : triRankChunk 118 49 49 19 70 22 380994 = 2735946 := by decide +kernel
private theorem rank_w131_7045_stage9_2 : triRankChunk 118 49 49 19 22 0 2735946 = 2942511 := by decide +kernel
private theorem rank_w131_7045_stage9 : triRankFastB 118 161 49 49 19 = 2942511 := by
  apply triRankFastB_of_chunk
  rw [show 161 + 1 = 70 + 92 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_stage9_0]
  rw [show 92 = 70 + 22 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_stage9_1]
  exact rank_w131_7045_stage9_2
private def cML_ug_w131_7045_stage9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 449, 467, 484, 500, 515, 529, 542, 554, 565, 575, 584, 592, 599, 605, 610, 614, 617, 619]
private def rIL_ug_w131_7045_stage9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597]
private theorem cMF_ug_w131_7045_stage9 : cFastB 49 49 19 210 49 49 = 620 := by decide +kernel
private theorem root_ug_w131_7045_stage9 : Nat.sqrt 620 = 24 := by decide +kernel
private theorem cm_ug_w131_7045_stage9 : buildCMid 49 49 19 210 (nmin (161 + 1) 49) 0 = cML_ug_w131_7045_stage9 := by decide +kernel
private theorem rl_ug_w131_7045_stage9 : buildRInf 17 620 200 1 = rIL_ug_w131_7045_stage9 := by decide +kernel
private theorem ug_w131_7045_stage9_0 : pluckerChunk 161 49 49 19 210 17 24 cML_ug_w131_7045_stage9 rIL_ug_w131_7045_stage9 620 26 233 0 0 = (229733, 4556726) := by decide +kernel
private theorem ug_w131_7045_stage9_1 : pluckerChunk 161 49 49 19 210 17 24 cML_ug_w131_7045_stage9 rIL_ug_w131_7045_stage9 620 26 207 229733 4556726 = (1509817, 33698463) := by decide +kernel
private theorem ug_w131_7045_stage9_2 : pluckerChunk 161 49 49 19 210 17 24 cML_ug_w131_7045_stage9 rIL_ug_w131_7045_stage9 620 26 181 1509817 33698463 = (3099552, 95097625) := by decide +kernel
private theorem ug_w131_7045_stage9_3 : pluckerChunk 161 49 49 19 210 17 24 cML_ug_w131_7045_stage9 rIL_ug_w131_7045_stage9 620 26 155 3099552 95097625 = (4270566, 170621879) := by decide +kernel
private theorem ug_w131_7045_stage9_4 : pluckerChunk 161 49 49 19 210 17 24 cML_ug_w131_7045_stage9 rIL_ug_w131_7045_stage9 620 26 129 4270566 170621879 = (5022460, 238512741) := by decide +kernel
private theorem ug_w131_7045_stage9_5 : pluckerChunk 161 49 49 19 210 17 24 cML_ug_w131_7045_stage9 rIL_ug_w131_7045_stage9 620 26 103 5022460 238512741 = (5356530, 277128558) := by decide +kernel
private theorem ug_w131_7045_stage9_6 : pluckerChunk 161 49 49 19 210 17 24 cML_ug_w131_7045_stage9 rIL_ug_w131_7045_stage9 620 26 77 5356530 277128558 = (5389720, 281735430) := by decide +kernel
private theorem ug_w131_7045_stage9_7 : pluckerChunk 161 49 49 19 210 17 24 cML_ug_w131_7045_stage9 rIL_ug_w131_7045_stage9 620 26 51 5389720 281735430 = (5389720, 281735430) := by decide +kernel
private theorem ug_w131_7045_stage9_8 : pluckerChunk 161 49 49 19 210 17 24 cML_ug_w131_7045_stage9 rIL_ug_w131_7045_stage9 620 26 25 5389720 281735430 = (5389720, 281735430) := by decide +kernel
private theorem ug_w131_7045_stage9_9 : pluckerChunk 161 49 49 19 210 17 24 cML_ug_w131_7045_stage9 rIL_ug_w131_7045_stage9 620 25 0 5389720 281735430 = (5389720, 281735430) := by decide +kernel
private theorem ug_w131_7045_stage9 : pluckerUGFast 161 49 49 19 210 17 = (5389720, 281735430) := by
  apply pluckerUGFast_of_chunk cMF_ug_w131_7045_stage9 root_ug_w131_7045_stage9 cm_ug_w131_7045_stage9 rl_ug_w131_7045_stage9
  rw [show 49 + 210 = 26 + 233 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage9_0]
  rw [show 233 = 26 + 207 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage9_1]
  rw [show 207 = 26 + 181 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage9_2]
  rw [show 181 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage9_3]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage9_4]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage9_5]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage9_6]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage9_7]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage9_8]
  exact ug_w131_7045_stage9_9
private def cML_other_w131_7045_stage9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 449, 467, 484, 500, 515, 529, 542, 554, 565, 575, 584, 592, 599, 605, 610, 614, 617, 619]
private def rIL_other_w131_7045_stage9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586]
private theorem cMF_other_w131_7045_stage9 : cFastB 49 49 19 210 49 49 = 620 := by decide +kernel
private theorem root_other_w131_7045_stage9 : Nat.sqrt 620 = 24 := by decide +kernel
private theorem cm_other_w131_7045_stage9 : buildCMid 49 49 19 210 (nmin (161 + 1) 49) 0 = cML_other_w131_7045_stage9 := by decide +kernel
private theorem rl_other_w131_7045_stage9 : buildRInf 19 620 200 1 = rIL_other_w131_7045_stage9 := by decide +kernel
private theorem other_w131_7045_stage9_0 : pluckerChunk 161 49 49 19 210 19 24 cML_other_w131_7045_stage9 rIL_other_w131_7045_stage9 620 26 233 0 0 = (226275, 4940760) := by decide +kernel
private theorem other_w131_7045_stage9_1 : pluckerChunk 161 49 49 19 210 19 24 cML_other_w131_7045_stage9 rIL_other_w131_7045_stage9 620 26 207 226275 4940760 = (1484770, 36118526) := by decide +kernel
private theorem other_w131_7045_stage9_2 : pluckerChunk 161 49 49 19 210 19 24 cML_other_w131_7045_stage9 rIL_other_w131_7045_stage9 620 26 181 1484770 36118526 = (3038821, 99587506) := by decide +kernel
private theorem other_w131_7045_stage9_3 : pluckerChunk 161 49 49 19 210 19 24 cML_other_w131_7045_stage9 rIL_other_w131_7045_stage9 620 26 155 3038821 99587506 = (4173851, 175337596) := by decide +kernel
private theorem other_w131_7045_stage9_4 : pluckerChunk 161 49 49 19 210 19 24 cML_other_w131_7045_stage9 rIL_other_w131_7045_stage9 620 26 129 4173851 175337596 = (4889761, 241583126) := by decide +kernel
private theorem other_w131_7045_stage9_5 : pluckerChunk 161 49 49 19 210 19 24 cML_other_w131_7045_stage9 rIL_other_w131_7045_stage9 620 26 103 4889761 241583126 = (5188952, 276818451) := by decide +kernel
private theorem other_w131_7045_stage9_6 : pluckerChunk 161 49 49 19 210 19 24 cML_other_w131_7045_stage9 rIL_other_w131_7045_stage9 620 26 77 5188952 276818451 = (5211001, 279928887) := by decide +kernel
private theorem other_w131_7045_stage9_7 : pluckerChunk 161 49 49 19 210 19 24 cML_other_w131_7045_stage9 rIL_other_w131_7045_stage9 620 26 51 5211001 279928887 = (5211001, 279928887) := by decide +kernel
private theorem other_w131_7045_stage9_8 : pluckerChunk 161 49 49 19 210 19 24 cML_other_w131_7045_stage9 rIL_other_w131_7045_stage9 620 26 25 5211001 279928887 = (5211001, 279928887) := by decide +kernel
private theorem other_w131_7045_stage9_9 : pluckerChunk 161 49 49 19 210 19 24 cML_other_w131_7045_stage9 rIL_other_w131_7045_stage9 620 25 0 5211001 279928887 = (5211001, 279928887) := by decide +kernel
private theorem other_w131_7045_stage9 : pluckerUGFast 161 49 49 19 210 19 = (5211001, 279928887) := by
  apply pluckerUGFast_of_chunk cMF_other_w131_7045_stage9 root_other_w131_7045_stage9 cm_other_w131_7045_stage9 rl_other_w131_7045_stage9
  rw [show 49 + 210 = 26 + 233 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage9_0]
  rw [show 233 = 26 + 207 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage9_1]
  rw [show 207 = 26 + 181 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage9_2]
  rw [show 181 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage9_3]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage9_4]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage9_5]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage9_6]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage9_7]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage9_8]
  exact other_w131_7045_stage9_9
theorem w131_7045_stage9 : skewCheck 1761 2030 25000 19 ⟨118,161,49,49,19,17,213⟩ = true :=
  skewCheck_of_vals stats_w131_7045_stage9 rank_w131_7045_stage9 other_w131_7045_stage9 ug_w131_7045_stage9 (by decide +kernel)

private theorem stats_w131_7045_stage10 : triStatsFast 153 47 47 19 = (75690, 6649700, 2264320) := by decide +kernel
private theorem rank_w131_7045_stage10_0 : triRankChunk 112 47 47 19 70 84 0 = 378066 := by decide +kernel
private theorem rank_w131_7045_stage10_1 : triRankChunk 112 47 47 19 70 14 378066 = 2414701 := by decide +kernel
private theorem rank_w131_7045_stage10_2 : triRankChunk 112 47 47 19 14 0 2414701 = 2471961 := by decide +kernel
private theorem rank_w131_7045_stage10 : triRankFastB 112 153 47 47 19 = 2471961 := by
  apply triRankFastB_of_chunk
  rw [show 153 + 1 = 70 + 84 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_stage10_0]
  rw [show 84 = 70 + 14 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_stage10_1]
  exact rank_w131_7045_stage10_2
private def cML_ug_w131_7045_stage10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 409, 427, 444, 460, 475, 489, 502, 514, 525, 535, 544, 552, 559, 565, 570, 574, 577, 579]
private def rIL_ug_w131_7045_stage10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555]
private theorem cMF_ug_w131_7045_stage10 : cFastB 47 47 19 200 47 47 = 580 := by decide +kernel
private theorem root_ug_w131_7045_stage10 : Nat.sqrt 580 = 24 := by decide +kernel
private theorem cm_ug_w131_7045_stage10 : buildCMid 47 47 19 200 (nmin (153 + 1) 47) 0 = cML_ug_w131_7045_stage10 := by decide +kernel
private theorem rl_ug_w131_7045_stage10 : buildRInf 14 580 200 1 = rIL_ug_w131_7045_stage10 := by decide +kernel
private theorem ug_w131_7045_stage10_0 : pluckerChunk 153 47 47 19 200 14 24 cML_ug_w131_7045_stage10 rIL_ug_w131_7045_stage10 580 26 221 0 0 = (221088, 3722172) := by decide +kernel
private theorem ug_w131_7045_stage10_1 : pluckerChunk 153 47 47 19 200 14 24 cML_ug_w131_7045_stage10 rIL_ug_w131_7045_stage10 580 26 195 221088 3722172 = (1431519, 27908757) := by decide +kernel
private theorem ug_w131_7045_stage10_2 : pluckerChunk 153 47 47 19 200 14 24 cML_ug_w131_7045_stage10 rIL_ug_w131_7045_stage10 580 26 169 1431519 27908757 = (2839974, 79695335) := by decide +kernel
private theorem ug_w131_7045_stage10_3 : pluckerChunk 153 47 47 19 200 14 24 cML_ug_w131_7045_stage10 rIL_ug_w131_7045_stage10 580 26 143 2839974 79695335 = (3856964, 143340085) := by decide +kernel
private theorem ug_w131_7045_stage10_4 : pluckerChunk 153 47 47 19 200 14 24 cML_ug_w131_7045_stage10 rIL_ug_w131_7045_stage10 580 26 117 3856964 143340085 = (4481874, 198507795) := by decide +kernel
private theorem ug_w131_7045_stage10_5 : pluckerChunk 153 47 47 19 200 14 24 cML_ug_w131_7045_stage10 rIL_ug_w131_7045_stage10 580 26 91 4481874 198507795 = (4719923, 225433763) := by decide +kernel
private theorem ug_w131_7045_stage10_6 : pluckerChunk 153 47 47 19 200 14 24 cML_ug_w131_7045_stage10 rIL_ug_w131_7045_stage10 580 26 65 4719923 225433763 = (4732334, 227121769) := by decide +kernel
private theorem ug_w131_7045_stage10_7 : pluckerChunk 153 47 47 19 200 14 24 cML_ug_w131_7045_stage10 rIL_ug_w131_7045_stage10 580 26 39 4732334 227121769 = (4732334, 227121769) := by decide +kernel
private theorem ug_w131_7045_stage10_8 : pluckerChunk 153 47 47 19 200 14 24 cML_ug_w131_7045_stage10 rIL_ug_w131_7045_stage10 580 26 13 4732334 227121769 = (4732334, 227121769) := by decide +kernel
private theorem ug_w131_7045_stage10_9 : pluckerChunk 153 47 47 19 200 14 24 cML_ug_w131_7045_stage10 rIL_ug_w131_7045_stage10 580 13 0 4732334 227121769 = (4732334, 227121769) := by decide +kernel
private theorem ug_w131_7045_stage10 : pluckerUGFast 153 47 47 19 200 14 = (4732334, 227121769) := by
  apply pluckerUGFast_of_chunk cMF_ug_w131_7045_stage10 root_ug_w131_7045_stage10 cm_ug_w131_7045_stage10 rl_ug_w131_7045_stage10
  rw [show 47 + 200 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage10_0]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage10_1]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage10_2]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage10_3]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage10_4]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage10_5]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage10_6]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage10_7]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage10_8]
  exact ug_w131_7045_stage10_9
private def cML_other_w131_7045_stage10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 409, 427, 444, 460, 475, 489, 502, 514, 525, 535, 544, 552, 559, 565, 570, 574, 577, 579]
private def rIL_other_w131_7045_stage10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552]
private theorem cMF_other_w131_7045_stage10 : cFastB 47 47 19 200 47 47 = 580 := by decide +kernel
private theorem root_other_w131_7045_stage10 : Nat.sqrt 580 = 24 := by decide +kernel
private theorem cm_other_w131_7045_stage10 : buildCMid 47 47 19 200 (nmin (153 + 1) 47) 0 = cML_other_w131_7045_stage10 := by decide +kernel
private theorem rl_other_w131_7045_stage10 : buildRInf 19 580 200 1 = rIL_other_w131_7045_stage10 := by decide +kernel
private theorem other_w131_7045_stage10_0 : pluckerChunk 153 47 47 19 200 19 24 cML_other_w131_7045_stage10 rIL_other_w131_7045_stage10 580 26 221 0 0 = (212443, 4639032) := by decide +kernel
private theorem other_w131_7045_stage10_1 : pluckerChunk 153 47 47 19 200 19 24 cML_other_w131_7045_stage10 rIL_other_w131_7045_stage10 580 26 195 212443 4639032 = (1369221, 33600695) := by decide +kernel
private theorem other_w131_7045_stage10_2 : pluckerChunk 153 47 47 19 200 19 24 cML_other_w131_7045_stage10 rIL_other_w131_7045_stage10 580 26 169 1369221 33600695 = (2692116, 89769738) := by decide +kernel
private theorem other_w131_7045_stage10_3 : pluckerChunk 153 47 47 19 200 19 24 cML_other_w131_7045_stage10 rIL_other_w131_7045_stage10 580 26 143 2692116 89769738 = (3622942, 153368520) := by decide +kernel
private theorem other_w131_7045_stage10_4 : pluckerChunk 153 47 47 19 200 19 24 cML_other_w131_7045_stage10 rIL_other_w131_7045_stage10 580 26 117 3622942 153368520 = (4161688, 204009734) := by decide +kernel
private theorem other_w131_7045_stage10_5 : pluckerChunk 153 47 47 19 200 19 24 cML_other_w131_7045_stage10 rIL_other_w131_7045_stage10 580 26 91 4161688 204009734 = (4322994, 223116817) := by decide +kernel
private theorem other_w131_7045_stage10_6 : pluckerChunk 153 47 47 19 200 19 24 cML_other_w131_7045_stage10 rIL_other_w131_7045_stage10 580 26 65 4322994 223116817 = (4324726, 223364588) := by decide +kernel
private theorem other_w131_7045_stage10_7 : pluckerChunk 153 47 47 19 200 19 24 cML_other_w131_7045_stage10 rIL_other_w131_7045_stage10 580 26 39 4324726 223364588 = (4324726, 223364588) := by decide +kernel
private theorem other_w131_7045_stage10_8 : pluckerChunk 153 47 47 19 200 19 24 cML_other_w131_7045_stage10 rIL_other_w131_7045_stage10 580 26 13 4324726 223364588 = (4324726, 223364588) := by decide +kernel
private theorem other_w131_7045_stage10_9 : pluckerChunk 153 47 47 19 200 19 24 cML_other_w131_7045_stage10 rIL_other_w131_7045_stage10 580 13 0 4324726 223364588 = (4324726, 223364588) := by decide +kernel
private theorem other_w131_7045_stage10 : pluckerUGFast 153 47 47 19 200 19 = (4324726, 223364588) := by
  apply pluckerUGFast_of_chunk cMF_other_w131_7045_stage10 root_other_w131_7045_stage10 cm_other_w131_7045_stage10 rl_other_w131_7045_stage10
  rw [show 47 + 200 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage10_0]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage10_1]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage10_2]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage10_3]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage10_4]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage10_5]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage10_6]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage10_7]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage10_8]
  exact other_w131_7045_stage10_9
theorem w131_7045_stage10 : skewCheck 1761 2030 25000 19 ⟨112,153,47,47,19,14,191⟩ = true :=
  skewCheck_of_vals stats_w131_7045_stage10 rank_w131_7045_stage10 other_w131_7045_stage10 ug_w131_7045_stage10 (by decide +kernel)

private theorem stats_w131_7045_stage11 : triStatsFast 146 44 44 18 = (64125, 5363244, 1798863) := by decide +kernel
private theorem rank_w131_7045_stage11_0 : triRankChunk 107 44 44 18 70 77 0 = 350718 := by decide +kernel
private theorem rank_w131_7045_stage11_1 : triRankChunk 107 44 44 18 70 7 350718 = 2002614 := by decide +kernel
private theorem rank_w131_7045_stage11_2 : triRankChunk 107 44 44 18 7 0 2002614 = 2011224 := by decide +kernel
private theorem rank_w131_7045_stage11 : triRankFastB 107 146 44 44 18 = 2011224 := by
  apply triRankFastB_of_chunk
  rw [show 146 + 1 = 70 + 77 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_stage11_0]
  rw [show 77 = 70 + 7 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_stage11_1]
  exact rank_w131_7045_stage11_2
private def cML_ug_w131_7045_stage11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 360, 377, 393, 408, 422, 435, 447, 458, 468, 477, 485, 492, 498, 503, 507, 510, 512]
private def rIL_ug_w131_7045_stage11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511]
private theorem cMF_ug_w131_7045_stage11 : cFastB 44 44 18 190 44 44 = 513 := by decide +kernel
private theorem root_ug_w131_7045_stage11 : Nat.sqrt 513 = 22 := by decide +kernel
private theorem cm_ug_w131_7045_stage11 : buildCMid 44 44 18 190 (nmin (146 + 1) 44) 0 = cML_ug_w131_7045_stage11 := by decide +kernel
private theorem rl_ug_w131_7045_stage11 : buildRInf 13 513 200 1 = rIL_ug_w131_7045_stage11 := by decide +kernel
private theorem ug_w131_7045_stage11_0 : pluckerChunk 146 44 44 18 190 13 22 cML_ug_w131_7045_stage11 rIL_ug_w131_7045_stage11 513 26 208 0 0 = (210714, 3337032) := by decide +kernel
private theorem ug_w131_7045_stage11_1 : pluckerChunk 146 44 44 18 190 13 22 cML_ug_w131_7045_stage11 rIL_ug_w131_7045_stage11 513 26 182 210714 3337032 = (1309423, 24867896) := by decide +kernel
private theorem ug_w131_7045_stage11_2 : pluckerChunk 146 44 44 18 190 13 22 cML_ug_w131_7045_stage11 rIL_ug_w131_7045_stage11 513 26 156 1309423 24867896 = (2460503, 68944215) := by decide +kernel
private theorem ug_w131_7045_stage11_3 : pluckerChunk 146 44 44 18 190 13 22 cML_ug_w131_7045_stage11 rIL_ug_w131_7045_stage11 513 26 130 2460503 68944215 = (3264930, 120508091) := by decide +kernel
private theorem ug_w131_7045_stage11_4 : pluckerChunk 146 44 44 18 190 13 22 cML_ug_w131_7045_stage11 rIL_ug_w131_7045_stage11 513 26 104 3264930 120508091 = (3722569, 161537183) := by decide +kernel
private theorem ug_w131_7045_stage11_5 : pluckerChunk 146 44 44 18 190 13 22 cML_ug_w131_7045_stage11 rIL_ug_w131_7045_stage11 513 26 78 3722569 161537183 = (3850580, 176083528) := by decide +kernel
private theorem ug_w131_7045_stage11_6 : pluckerChunk 146 44 44 18 190 13 22 cML_ug_w131_7045_stage11 rIL_ug_w131_7045_stage11 513 26 52 3850580 176083528 = (3851578, 176220855) := by decide +kernel
private theorem ug_w131_7045_stage11_7 : pluckerChunk 146 44 44 18 190 13 22 cML_ug_w131_7045_stage11 rIL_ug_w131_7045_stage11 513 26 26 3851578 176220855 = (3851578, 176220855) := by decide +kernel
private theorem ug_w131_7045_stage11_8 : pluckerChunk 146 44 44 18 190 13 22 cML_ug_w131_7045_stage11 rIL_ug_w131_7045_stage11 513 26 0 3851578 176220855 = (3851578, 176220855) := by decide +kernel
private theorem ug_w131_7045_stage11 : pluckerUGFast 146 44 44 18 190 13 = (3851578, 176220855) := by
  apply pluckerUGFast_of_chunk cMF_ug_w131_7045_stage11 root_ug_w131_7045_stage11 cm_ug_w131_7045_stage11 rl_ug_w131_7045_stage11
  rw [show 44 + 190 = 26 + 208 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage11_0]
  rw [show 208 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage11_1]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage11_2]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage11_3]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage11_4]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage11_5]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage11_6]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage11_7]
  exact ug_w131_7045_stage11_8
private def cML_other_w131_7045_stage11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 360, 377, 393, 408, 422, 435, 447, 458, 468, 477, 485, 492, 498, 503, 507, 510, 512]
private def rIL_other_w131_7045_stage11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511]
private theorem cMF_other_w131_7045_stage11 : cFastB 44 44 18 190 44 44 = 513 := by decide +kernel
private theorem root_other_w131_7045_stage11 : Nat.sqrt 513 = 22 := by decide +kernel
private theorem cm_other_w131_7045_stage11 : buildCMid 44 44 18 190 (nmin (146 + 1) 44) 0 = cML_other_w131_7045_stage11 := by decide +kernel
private theorem rl_other_w131_7045_stage11 : buildRInf 18 513 200 1 = rIL_other_w131_7045_stage11 := by decide +kernel
private theorem other_w131_7045_stage11_0 : pluckerChunk 146 44 44 18 190 18 22 cML_other_w131_7045_stage11 rIL_other_w131_7045_stage11 513 26 208 0 0 = (202069, 4210667) := by decide +kernel
private theorem other_w131_7045_stage11_1 : pluckerChunk 146 44 44 18 190 18 22 cML_other_w131_7045_stage11 rIL_other_w131_7045_stage11 513 26 182 202069 4210667 = (1248576, 30079842) := by decide +kernel
private theorem other_w131_7045_stage11_2 : pluckerChunk 146 44 44 18 190 18 22 cML_other_w131_7045_stage11 rIL_other_w131_7045_stage11 513 26 156 1248576 30079842 = (2323559, 77397762) := by decide +kernel
private theorem other_w131_7045_stage11_3 : pluckerChunk 146 44 44 18 190 18 22 cML_other_w131_7045_stage11 rIL_other_w131_7045_stage11 513 26 130 2323559 77397762 = (3051754, 128249810) := by decide +kernel
private theorem other_w131_7045_stage11_4 : pluckerChunk 146 44 44 18 190 18 22 cML_other_w131_7045_stage11 rIL_other_w131_7045_stage11 513 26 104 3051754 128249810 = (3433162, 164602987) := by decide +kernel
private theorem other_w131_7045_stage11_5 : pluckerChunk 146 44 44 18 190 18 22 cML_other_w131_7045_stage11 rIL_other_w131_7045_stage11 513 26 78 3433162 164602987 = (3505866, 173221678) := by decide +kernel
private theorem other_w131_7045_stage11_6 : pluckerChunk 146 44 44 18 190 18 22 cML_other_w131_7045_stage11 rIL_other_w131_7045_stage11 513 26 52 3505866 173221678 = (3505866, 173221678) := by decide +kernel
private theorem other_w131_7045_stage11_7 : pluckerChunk 146 44 44 18 190 18 22 cML_other_w131_7045_stage11 rIL_other_w131_7045_stage11 513 26 26 3505866 173221678 = (3505866, 173221678) := by decide +kernel
private theorem other_w131_7045_stage11_8 : pluckerChunk 146 44 44 18 190 18 22 cML_other_w131_7045_stage11 rIL_other_w131_7045_stage11 513 26 0 3505866 173221678 = (3505866, 173221678) := by decide +kernel
private theorem other_w131_7045_stage11 : pluckerUGFast 146 44 44 18 190 18 = (3505866, 173221678) := by
  apply pluckerUGFast_of_chunk cMF_other_w131_7045_stage11 root_other_w131_7045_stage11 cm_other_w131_7045_stage11 rl_other_w131_7045_stage11
  rw [show 44 + 190 = 26 + 208 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage11_0]
  rw [show 208 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage11_1]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage11_2]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage11_3]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage11_4]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage11_5]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage11_6]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage11_7]
  exact other_w131_7045_stage11_8
theorem w131_7045_stage11 : skewCheck 1761 2030 25000 18 ⟨107,146,44,44,18,13,206⟩ = true :=
  skewCheck_of_vals stats_w131_7045_stage11 rank_w131_7045_stage11 other_w131_7045_stage11 ug_w131_7045_stage11 (by decide +kernel)

private theorem stats_w131_7045_stage12 : triStatsFast 135 41 41 16 = (51051, 3951480, 1325235) := by decide +kernel
private theorem rank_w131_7045_stage12_0 : triRankChunk 99 41 41 16 70 66 0 = 333057 := by decide +kernel
private theorem rank_w131_7045_stage12_1 : triRankChunk 99 41 41 16 66 0 333057 = 1482141 := by decide +kernel
private theorem rank_w131_7045_stage12 : triRankFastB 99 135 41 41 16 = 1482141 := by
  apply triRankFastB_of_chunk
  rw [show 135 + 1 = 70 + 66 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_stage12_0]
  exact rank_w131_7045_stage12_1
private def cML_ug_w131_7045_stage12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 322, 337, 351, 364, 376, 387, 397, 406, 414, 421, 427, 432, 436, 439, 441]
private def rIL_ug_w131_7045_stage12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378, 402, 427]
private theorem cMF_ug_w131_7045_stage12 : cFastB 41 41 16 176 41 41 = 442 := by decide +kernel
private theorem root_ug_w131_7045_stage12 : Nat.sqrt 442 = 21 := by decide +kernel
private theorem cm_ug_w131_7045_stage12 : buildCMid 41 41 16 176 (nmin (135 + 1) 41) 0 = cML_ug_w131_7045_stage12 := by decide +kernel
private theorem rl_ug_w131_7045_stage12 : buildRInf 11 442 200 1 = rIL_ug_w131_7045_stage12 := by decide +kernel
private theorem ug_w131_7045_stage12_0 : pluckerChunk 135 41 41 16 176 11 21 cML_ug_w131_7045_stage12 rIL_ug_w131_7045_stage12 442 26 191 0 0 = (195153, 2700648) := by decide +kernel
private theorem ug_w131_7045_stage12_1 : pluckerChunk 135 41 41 16 176 11 21 cML_ug_w131_7045_stage12 rIL_ug_w131_7045_stage12 442 26 165 195153 2700648 = (1130577, 19975349) := by decide +kernel
private theorem ug_w131_7045_stage12_2 : pluckerChunk 135 41 41 16 176 11 21 cML_ug_w131_7045_stage12 rIL_ug_w131_7045_stage12 442 26 139 1130577 19975349 = (2007054, 53916295) := by decide +kernel
private theorem ug_w131_7045_stage12_3 : pluckerChunk 135 41 41 16 176 11 21 cML_ug_w131_7045_stage12 rIL_ug_w131_7045_stage12 442 26 113 2007054 53916295 = (2584774, 91154340) := by decide +kernel
private theorem ug_w131_7045_stage12_4 : pluckerChunk 135 41 41 16 176 11 21 cML_ug_w131_7045_stage12 rIL_ug_w131_7045_stage12 442 26 87 2584774 91154340 = (2863783, 116162386) := by decide +kernel
private theorem ug_w131_7045_stage12_5 : pluckerChunk 135 41 41 16 176 11 21 cML_ug_w131_7045_stage12 rIL_ug_w131_7045_stage12 442 26 61 2863783 116162386 = (2901698, 120410265) := by decide +kernel
private theorem ug_w131_7045_stage12_6 : pluckerChunk 135 41 41 16 176 11 21 cML_ug_w131_7045_stage12 rIL_ug_w131_7045_stage12 442 26 35 2901698 120410265 = (2901698, 120410265) := by decide +kernel
private theorem ug_w131_7045_stage12_7 : pluckerChunk 135 41 41 16 176 11 21 cML_ug_w131_7045_stage12 rIL_ug_w131_7045_stage12 442 26 9 2901698 120410265 = (2901698, 120410265) := by decide +kernel
private theorem ug_w131_7045_stage12_8 : pluckerChunk 135 41 41 16 176 11 21 cML_ug_w131_7045_stage12 rIL_ug_w131_7045_stage12 442 9 0 2901698 120410265 = (2901698, 120410265) := by decide +kernel
private theorem ug_w131_7045_stage12 : pluckerUGFast 135 41 41 16 176 11 = (2901698, 120410265) := by
  apply pluckerUGFast_of_chunk cMF_ug_w131_7045_stage12 root_ug_w131_7045_stage12 cm_ug_w131_7045_stage12 rl_ug_w131_7045_stage12
  rw [show 41 + 176 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage12_0]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage12_1]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage12_2]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage12_3]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage12_4]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage12_5]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage12_6]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage12_7]
  exact ug_w131_7045_stage12_8
private def cML_other_w131_7045_stage12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 322, 337, 351, 364, 376, 387, 397, 406, 414, 421, 427, 432, 436, 439, 441]
private def rIL_other_w131_7045_stage12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433]
private theorem cMF_other_w131_7045_stage12 : cFastB 41 41 16 176 41 41 = 442 := by decide +kernel
private theorem root_other_w131_7045_stage12 : Nat.sqrt 442 = 21 := by decide +kernel
private theorem cm_other_w131_7045_stage12 : buildCMid 41 41 16 176 (nmin (135 + 1) 41) 0 = cML_other_w131_7045_stage12 := by decide +kernel
private theorem rl_other_w131_7045_stage12 : buildRInf 16 442 200 1 = rIL_other_w131_7045_stage12 := by decide +kernel
private theorem other_w131_7045_stage12_0 : pluckerChunk 135 41 41 16 176 16 21 cML_other_w131_7045_stage12 rIL_other_w131_7045_stage12 442 26 191 0 0 = (186508, 3513768) := by decide +kernel
private theorem other_w131_7045_stage12_1 : pluckerChunk 135 41 41 16 176 16 21 cML_other_w131_7045_stage12 rIL_other_w131_7045_stage12 442 26 165 186508 3513768 = (1072248, 24501948) := by decide +kernel
private theorem other_w131_7045_stage12_2 : pluckerChunk 135 41 41 16 176 16 21 cML_other_w131_7045_stage12 rIL_other_w131_7045_stage12 442 26 139 1072248 24501948 = (1881160, 60601297) := by decide +kernel
private theorem other_w131_7045_stage12_3 : pluckerChunk 135 41 41 16 176 16 21 cML_other_w131_7045_stage12 rIL_other_w131_7045_stage12 442 26 113 1881160 60601297 = (2391280, 96485002) := by decide +kernel
private theorem other_w131_7045_stage12_4 : pluckerChunk 135 41 41 16 176 16 21 cML_other_w131_7045_stage12 rIL_other_w131_7045_stage12 442 26 87 2391280 96485002 = (2603523, 116707304) := by decide +kernel
private theorem other_w131_7045_stage12_5 : pluckerChunk 135 41 41 16 176 16 21 cML_other_w131_7045_stage12 rIL_other_w131_7045_stage12 442 26 61 2603523 116707304 = (2616844, 118274984) := by decide +kernel
private theorem other_w131_7045_stage12_6 : pluckerChunk 135 41 41 16 176 16 21 cML_other_w131_7045_stage12 rIL_other_w131_7045_stage12 442 26 35 2616844 118274984 = (2616844, 118274984) := by decide +kernel
private theorem other_w131_7045_stage12_7 : pluckerChunk 135 41 41 16 176 16 21 cML_other_w131_7045_stage12 rIL_other_w131_7045_stage12 442 26 9 2616844 118274984 = (2616844, 118274984) := by decide +kernel
private theorem other_w131_7045_stage12_8 : pluckerChunk 135 41 41 16 176 16 21 cML_other_w131_7045_stage12 rIL_other_w131_7045_stage12 442 9 0 2616844 118274984 = (2616844, 118274984) := by decide +kernel
private theorem other_w131_7045_stage12 : pluckerUGFast 135 41 41 16 176 16 = (2616844, 118274984) := by
  apply pluckerUGFast_of_chunk cMF_other_w131_7045_stage12 root_other_w131_7045_stage12 cm_other_w131_7045_stage12 rl_other_w131_7045_stage12
  rw [show 41 + 176 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage12_0]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage12_1]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage12_2]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage12_3]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage12_4]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage12_5]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage12_6]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage12_7]
  exact other_w131_7045_stage12_8
theorem w131_7045_stage12 : skewCheck 1761 2030 25000 16 ⟨99,135,41,41,16,11,216⟩ = true :=
  skewCheck_of_vals stats_w131_7045_stage12 rank_w131_7045_stage12 other_w131_7045_stage12 ug_w131_7045_stage12 (by decide +kernel)

private theorem stats_w131_7045_stage13 : triStatsFast 130 39 39 16 = (45492, 3385856, 1130704) := by decide +kernel
private theorem rank_w131_7045_stage13_0 : triRankChunk 95 39 39 16 70 61 0 = 314061 := by decide +kernel
private theorem rank_w131_7045_stage13_1 : triRankChunk 95 39 39 16 61 0 314061 = 1264246 := by decide +kernel
private theorem rank_w131_7045_stage13 : triRankFastB 95 130 39 39 16 = 1264246 := by
  apply triRankFastB_of_chunk
  rw [show 130 + 1 = 70 + 61 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_stage13_0]
  exact rank_w131_7045_stage13_1
private def cML_ug_w131_7045_stage13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 288, 303, 317, 330, 342, 353, 363, 372, 380, 387, 393, 398, 402, 405, 407]
private def rIL_ug_w131_7045_stage13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394]
private theorem cMF_ug_w131_7045_stage13 : cFastB 39 39 16 169 39 39 = 408 := by decide +kernel
private theorem root_ug_w131_7045_stage13 : Nat.sqrt 408 = 20 := by decide +kernel
private theorem cm_ug_w131_7045_stage13 : buildCMid 39 39 16 169 (nmin (130 + 1) 39) 0 = cML_ug_w131_7045_stage13 := by decide +kernel
private theorem rl_ug_w131_7045_stage13 : buildRInf 9 408 200 1 = rIL_ug_w131_7045_stage13 := by decide +kernel
private theorem ug_w131_7045_stage13_0 : pluckerChunk 130 39 39 16 169 9 20 cML_ug_w131_7045_stage13 rIL_ug_w131_7045_stage13 408 26 182 0 0 = (189966, 2249064) := by decide +kernel
private theorem ug_w131_7045_stage13_1 : pluckerChunk 130 39 39 16 169 9 20 cML_ug_w131_7045_stage13 rIL_ug_w131_7045_stage13 408 26 156 189966 2249064 = (1060338, 16969435) := by decide +kernel
private theorem ug_w131_7045_stage13_2 : pluckerChunk 130 39 39 16 169 9 20 cML_ug_w131_7045_stage13 rIL_ug_w131_7045_stage13 408 26 130 1060338 16969435 = (1836039, 46275772) := by decide +kernel
private theorem ug_w131_7045_stage13_3 : pluckerChunk 130 39 39 16 169 9 20 cML_ug_w131_7045_stage13 rIL_ug_w131_7045_stage13 408 26 104 1836039 46275772 = (2335967, 77994394) := by decide +kernel
private theorem ug_w131_7045_stage13_4 : pluckerChunk 130 39 39 16 169 9 20 cML_ug_w131_7045_stage13 rIL_ug_w131_7045_stage13 408 26 78 2335967 77994394 = (2560497, 97825679) := by decide +kernel
private theorem ug_w131_7045_stage13_5 : pluckerChunk 130 39 39 16 169 9 20 cML_ug_w131_7045_stage13 rIL_ug_w131_7045_stage13 408 26 52 2560497 97825679 = (2583018, 100306117) := by decide +kernel
private theorem ug_w131_7045_stage13_6 : pluckerChunk 130 39 39 16 169 9 20 cML_ug_w131_7045_stage13 rIL_ug_w131_7045_stage13 408 26 26 2583018 100306117 = (2583018, 100306117) := by decide +kernel
private theorem ug_w131_7045_stage13_7 : pluckerChunk 130 39 39 16 169 9 20 cML_ug_w131_7045_stage13 rIL_ug_w131_7045_stage13 408 26 0 2583018 100306117 = (2583018, 100306117) := by decide +kernel
private theorem ug_w131_7045_stage13 : pluckerUGFast 130 39 39 16 169 9 = (2583018, 100306117) := by
  apply pluckerUGFast_of_chunk cMF_ug_w131_7045_stage13 root_ug_w131_7045_stage13 cm_ug_w131_7045_stage13 rl_ug_w131_7045_stage13
  rw [show 39 + 169 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage13_0]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage13_1]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage13_2]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage13_3]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage13_4]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage13_5]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage13_6]
  exact ug_w131_7045_stage13_7
private def cML_other_w131_7045_stage13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 288, 303, 317, 330, 342, 353, 363, 372, 380, 387, 393, 398, 402, 405, 407]
private def rIL_other_w131_7045_stage13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404]
private theorem cMF_other_w131_7045_stage13 : cFastB 39 39 16 169 39 39 = 408 := by decide +kernel
private theorem root_other_w131_7045_stage13 : Nat.sqrt 408 = 20 := by decide +kernel
private theorem cm_other_w131_7045_stage13 : buildCMid 39 39 16 169 (nmin (130 + 1) 39) 0 = cML_other_w131_7045_stage13 := by decide +kernel
private theorem rl_other_w131_7045_stage13 : buildRInf 16 408 200 1 = rIL_other_w131_7045_stage13 := by decide +kernel
private theorem other_w131_7045_stage13_0 : pluckerChunk 130 39 39 16 169 16 20 cML_other_w131_7045_stage13 rIL_other_w131_7045_stage13 408 26 182 0 0 = (177863, 3351123) := by decide +kernel
private theorem other_w131_7045_stage13_1 : pluckerChunk 130 39 39 16 169 16 20 cML_other_w131_7045_stage13 rIL_other_w131_7045_stage13 408 26 156 177863 3351123 = (980238, 22897945) := by decide +kernel
private theorem other_w131_7045_stage13_2 : pluckerChunk 130 39 39 16 169 16 20 cML_other_w131_7045_stage13 rIL_other_w131_7045_stage13 408 26 130 980238 22897945 = (1666482, 54632817) := by decide +kernel
private theorem other_w131_7045_stage13_3 : pluckerChunk 130 39 39 16 169 16 20 cML_other_w131_7045_stage13 rIL_other_w131_7045_stage13 408 26 104 1666482 54632817 = (2076918, 84128777) := by decide +kernel
private theorem other_w131_7045_stage13_4 : pluckerChunk 130 39 39 16 169 16 20 cML_other_w131_7045_stage13 rIL_other_w131_7045_stage13 408 26 78 2076918 84128777 = (2215642, 97467313) := by decide +kernel
private theorem other_w131_7045_stage13_5 : pluckerChunk 130 39 39 16 169 16 20 cML_other_w131_7045_stage13 rIL_other_w131_7045_stage13 408 26 52 2215642 97467313 = (2218092, 97759205) := by decide +kernel
private theorem other_w131_7045_stage13_6 : pluckerChunk 130 39 39 16 169 16 20 cML_other_w131_7045_stage13 rIL_other_w131_7045_stage13 408 26 26 2218092 97759205 = (2218092, 97759205) := by decide +kernel
private theorem other_w131_7045_stage13_7 : pluckerChunk 130 39 39 16 169 16 20 cML_other_w131_7045_stage13 rIL_other_w131_7045_stage13 408 26 0 2218092 97759205 = (2218092, 97759205) := by decide +kernel
private theorem other_w131_7045_stage13 : pluckerUGFast 130 39 39 16 169 16 = (2218092, 97759205) := by
  apply pluckerUGFast_of_chunk cMF_other_w131_7045_stage13 root_other_w131_7045_stage13 cm_other_w131_7045_stage13 rl_other_w131_7045_stage13
  rw [show 39 + 169 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage13_0]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage13_1]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage13_2]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage13_3]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage13_4]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage13_5]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage13_6]
  exact other_w131_7045_stage13_7
theorem w131_7045_stage13 : skewCheck 1761 2030 25000 16 ⟨95,130,39,39,16,9,199⟩ = true :=
  skewCheck_of_vals stats_w131_7045_stage13 rank_w131_7045_stage13 other_w131_7045_stage13 ug_w131_7045_stage13 (by decide +kernel)

private theorem stats_w131_7045_stage14 : triStatsFast 128 40 40 19 = (47960, 3532870, 1237510) := by decide +kernel
private theorem rank_w131_7045_stage14_0 : triRankChunk 94 40 40 19 70 59 0 = 357780 := by decide +kernel
private theorem rank_w131_7045_stage14_1 : triRankChunk 94 40 40 19 59 0 357780 = 1317771 := by decide +kernel
private theorem rank_w131_7045_stage14 : triRankFastB 94 128 40 40 19 = 1317771 := by
  apply triRankFastB_of_chunk
  rw [show 128 + 1 = 70 + 59 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_stage14_0]
  exact rank_w131_7045_stage14_1
private def cML_ug_w131_7045_stage14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 269, 287, 304, 320, 335, 349, 362, 374, 385, 395, 404, 412, 419, 425, 430, 434, 437, 439]
private def rIL_ug_w131_7045_stage14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357, 378, 399, 421]
private theorem cMF_ug_w131_7045_stage14 : cFastB 40 40 19 168 40 40 = 440 := by decide +kernel
private theorem root_ug_w131_7045_stage14 : Nat.sqrt 440 = 20 := by decide +kernel
private theorem cm_ug_w131_7045_stage14 : buildCMid 40 40 19 168 (nmin (128 + 1) 40) 0 = cML_ug_w131_7045_stage14 := by decide +kernel
private theorem rl_ug_w131_7045_stage14 : buildRInf 6 440 200 1 = rIL_ug_w131_7045_stage14 := by decide +kernel
private theorem ug_w131_7045_stage14_0 : pluckerChunk 128 40 40 19 168 6 20 cML_ug_w131_7045_stage14 rIL_ug_w131_7045_stage14 440 26 182 0 0 = (191695, 1694405) := by decide +kernel
private theorem ug_w131_7045_stage14_1 : pluckerChunk 128 40 40 19 168 6 20 cML_ug_w131_7045_stage14 rIL_ug_w131_7045_stage14 440 26 156 191695 1694405 = (1116796, 13805921) := by decide +kernel
private theorem ug_w131_7045_stage14_2 : pluckerChunk 128 40 40 19 168 6 20 cML_ug_w131_7045_stage14 rIL_ug_w131_7045_stage14 440 26 130 1116796 13805921 = (1992549, 41653547) := by decide +kernel
private theorem ug_w131_7045_stage14_3 : pluckerChunk 128 40 40 19 168 6 20 cML_ug_w131_7045_stage14 rIL_ug_w131_7045_stage14 440 26 104 1992549 41653547 = (2571933, 74863451) := by decide +kernel
private theorem ug_w131_7045_stage14_4 : pluckerChunk 128 40 40 19 168 6 20 cML_ug_w131_7045_stage14 rIL_ug_w131_7045_stage14 440 26 78 2571933 74863451 = (2854133, 98071293) := by decide +kernel
private theorem ug_w131_7045_stage14_5 : pluckerChunk 128 40 40 19 168 6 20 cML_ug_w131_7045_stage14 rIL_ug_w131_7045_stage14 440 26 52 2854133 98071293 = (2898119, 102655573) := by decide +kernel
private theorem ug_w131_7045_stage14_6 : pluckerChunk 128 40 40 19 168 6 20 cML_ug_w131_7045_stage14 rIL_ug_w131_7045_stage14 440 26 26 2898119 102655573 = (2898119, 102655573) := by decide +kernel
private theorem ug_w131_7045_stage14_7 : pluckerChunk 128 40 40 19 168 6 20 cML_ug_w131_7045_stage14 rIL_ug_w131_7045_stage14 440 26 0 2898119 102655573 = (2898119, 102655573) := by decide +kernel
private theorem ug_w131_7045_stage14 : pluckerUGFast 128 40 40 19 168 6 = (2898119, 102655573) := by
  apply pluckerUGFast_of_chunk cMF_ug_w131_7045_stage14 root_ug_w131_7045_stage14 cm_ug_w131_7045_stage14 rl_ug_w131_7045_stage14
  rw [show 40 + 168 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage14_0]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage14_1]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage14_2]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage14_3]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage14_4]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage14_5]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage14_6]
  exact ug_w131_7045_stage14_7
private def cML_other_w131_7045_stage14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 269, 287, 304, 320, 335, 349, 362, 374, 385, 395, 404, 412, 419, 425, 430, 434, 437, 439]
private def rIL_other_w131_7045_stage14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422]
private theorem cMF_other_w131_7045_stage14 : cFastB 40 40 19 168 40 40 = 440 := by decide +kernel
private theorem root_other_w131_7045_stage14 : Nat.sqrt 440 = 20 := by decide +kernel
private theorem cm_other_w131_7045_stage14 : buildCMid 40 40 19 168 (nmin (128 + 1) 40) 0 = cML_other_w131_7045_stage14 := by decide +kernel
private theorem rl_other_w131_7045_stage14 : buildRInf 19 440 200 1 = rIL_other_w131_7045_stage14 := by decide +kernel
private theorem other_w131_7045_stage14_0 : pluckerChunk 128 40 40 19 168 19 20 cML_other_w131_7045_stage14 rIL_other_w131_7045_stage14 440 26 182 0 0 = (169218, 3696132) := by decide +kernel
private theorem other_w131_7045_stage14_1 : pluckerChunk 128 40 40 19 168 19 20 cML_other_w131_7045_stage14 rIL_other_w131_7045_stage14 440 26 156 169218 3696132 = (962416, 25041496) := by decide +kernel
private theorem other_w131_7045_stage14_2 : pluckerChunk 128 40 40 19 168 19 20 cML_other_w131_7045_stage14 rIL_other_w131_7045_stage14 440 26 130 962416 25041496 = (1650948, 58235982) := by decide +kernel
private theorem other_w131_7045_stage14_3 : pluckerChunk 128 40 40 19 168 19 20 cML_other_w131_7045_stage14 rIL_other_w131_7045_stage14 440 26 104 1650948 58235982 = (2042040, 87079732) := by decide +kernel
private theorem other_w131_7045_stage14_4 : pluckerChunk 128 40 40 19 168 19 20 cML_other_w131_7045_stage14 rIL_other_w131_7045_stage14 440 26 78 2042040 87079732 = (2147847, 97388068) := by decide +kernel
private theorem other_w131_7045_stage14_5 : pluckerChunk 128 40 40 19 168 19 20 cML_other_w131_7045_stage14 rIL_other_w131_7045_stage14 440 26 52 2147847 97388068 = (2148079, 97416500) := by decide +kernel
private theorem other_w131_7045_stage14_6 : pluckerChunk 128 40 40 19 168 19 20 cML_other_w131_7045_stage14 rIL_other_w131_7045_stage14 440 26 26 2148079 97416500 = (2148079, 97416500) := by decide +kernel
private theorem other_w131_7045_stage14_7 : pluckerChunk 128 40 40 19 168 19 20 cML_other_w131_7045_stage14 rIL_other_w131_7045_stage14 440 26 0 2148079 97416500 = (2148079, 97416500) := by decide +kernel
private theorem other_w131_7045_stage14 : pluckerUGFast 128 40 40 19 168 19 = (2148079, 97416500) := by
  apply pluckerUGFast_of_chunk cMF_other_w131_7045_stage14 root_other_w131_7045_stage14 cm_other_w131_7045_stage14 rl_other_w131_7045_stage14
  rw [show 40 + 168 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage14_0]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage14_1]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage14_2]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage14_3]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage14_4]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage14_5]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage14_6]
  exact other_w131_7045_stage14_7
theorem w131_7045_stage14 : skewCheck 1761 2030 25000 19 ⟨94,128,40,40,19,6,158⟩ = true :=
  skewCheck_of_vals stats_w131_7045_stage14 rank_w131_7045_stage14 other_w131_7045_stage14 ug_w131_7045_stage14 (by decide +kernel)

private theorem stats_w131_7045_stage15 : triStatsFast 121 37 37 17 = (39123, 2716812, 931995) := by decide +kernel
private theorem rank_w131_7045_stage15_0 : triRankChunk 89 37 37 17 70 52 0 = 325410 := by decide +kernel
private theorem rank_w131_7045_stage15_1 : triRankChunk 89 37 37 17 52 0 325410 = 1024395 := by decide +kernel
private theorem rank_w131_7045_stage15 : triRankFastB 89 121 37 37 17 = 1024395 := by
  apply triRankFastB_of_chunk
  rw [show 121 + 1 = 70 + 52 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_stage15_0]
  exact rank_w131_7045_stage15_1
private def cML_ug_w131_7045_stage15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 242, 258, 273, 287, 300, 312, 323, 333, 342, 350, 357, 363, 368, 372, 375, 377]
private def rIL_ug_w131_7045_stage15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162, 177, 193, 209, 226, 243, 261, 279, 298, 317, 337, 357]
private theorem cMF_ug_w131_7045_stage15 : cFastB 37 37 17 158 37 37 = 378 := by decide +kernel
private theorem root_ug_w131_7045_stage15 : Nat.sqrt 378 = 19 := by decide +kernel
private theorem cm_ug_w131_7045_stage15 : buildCMid 37 37 17 158 (nmin (121 + 1) 37) 0 = cML_ug_w131_7045_stage15 := by decide +kernel
private theorem rl_ug_w131_7045_stage15 : buildRInf 6 378 200 1 = rIL_ug_w131_7045_stage15 := by decide +kernel
private theorem ug_w131_7045_stage15_0 : pluckerChunk 121 37 37 17 158 6 19 cML_ug_w131_7045_stage15 rIL_ug_w131_7045_stage15 378 26 169 0 0 = (179592, 1587732) := by decide +kernel
private theorem ug_w131_7045_stage15_1 : pluckerChunk 121 37 37 17 158 6 19 cML_ug_w131_7045_stage15 rIL_ug_w131_7045_stage15 378 26 143 179592 1587732 = (963659, 12652976) := by decide +kernel
private theorem ug_w131_7045_stage15_2 : pluckerChunk 121 37 37 17 158 6 19 cML_ug_w131_7045_stage15 rIL_ug_w131_7045_stage15 378 26 117 963659 12652976 = (1630567, 35920283) := by decide +kernel
private theorem ug_w131_7045_stage15_3 : pluckerChunk 121 37 37 17 158 6 19 cML_ug_w131_7045_stage15 rIL_ug_w131_7045_stage15 378 26 91 1630567 35920283 = (2042069, 60774476) := by decide +kernel
private theorem ug_w131_7045_stage15_4 : pluckerChunk 121 37 37 17 158 6 19 cML_ug_w131_7045_stage15 rIL_ug_w131_7045_stage15 378 26 65 2042069 60774476 = (2200997, 74222623) := by decide +kernel
private theorem ug_w131_7045_stage15_5 : pluckerChunk 121 37 37 17 158 6 19 cML_ug_w131_7045_stage15 rIL_ug_w131_7045_stage15 378 26 39 2200997 74222623 = (2209768, 75149793) := by decide +kernel
private theorem ug_w131_7045_stage15_6 : pluckerChunk 121 37 37 17 158 6 19 cML_ug_w131_7045_stage15 rIL_ug_w131_7045_stage15 378 26 13 2209768 75149793 = (2209768, 75149793) := by decide +kernel
private theorem ug_w131_7045_stage15_7 : pluckerChunk 121 37 37 17 158 6 19 cML_ug_w131_7045_stage15 rIL_ug_w131_7045_stage15 378 13 0 2209768 75149793 = (2209768, 75149793) := by decide +kernel
private theorem ug_w131_7045_stage15 : pluckerUGFast 121 37 37 17 158 6 = (2209768, 75149793) := by
  apply pluckerUGFast_of_chunk cMF_ug_w131_7045_stage15 root_ug_w131_7045_stage15 cm_ug_w131_7045_stage15 rl_ug_w131_7045_stage15
  rw [show 37 + 158 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage15_0]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage15_1]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage15_2]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage15_3]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage15_4]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage15_5]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage15_6]
  exact ug_w131_7045_stage15_7
private def cML_other_w131_7045_stage15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 242, 258, 273, 287, 300, 312, 323, 333, 342, 350, 357, 363, 368, 372, 375, 377]
private def rIL_other_w131_7045_stage15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353]
private theorem cMF_other_w131_7045_stage15 : cFastB 37 37 17 158 37 37 = 378 := by decide +kernel
private theorem root_other_w131_7045_stage15 : Nat.sqrt 378 = 19 := by decide +kernel
private theorem cm_other_w131_7045_stage15 : buildCMid 37 37 17 158 (nmin (121 + 1) 37) 0 = cML_other_w131_7045_stage15 := by decide +kernel
private theorem rl_other_w131_7045_stage15 : buildRInf 17 378 200 1 = rIL_other_w131_7045_stage15 := by decide +kernel
private theorem other_w131_7045_stage15_0 : pluckerChunk 121 37 37 17 158 17 19 cML_other_w131_7045_stage15 rIL_other_w131_7045_stage15 378 26 169 0 0 = (160573, 3186406) := by decide +kernel
private theorem other_w131_7045_stage15_1 : pluckerChunk 121 37 37 17 158 17 19 cML_other_w131_7045_stage15 rIL_other_w131_7045_stage15 378 26 143 160573 3186406 = (839707, 20905919) := by decide +kernel
private theorem other_w131_7045_stage15_2 : pluckerChunk 121 37 37 17 158 17 19 cML_other_w131_7045_stage15 rIL_other_w131_7045_stage15 378 26 117 839707 20905919 = (1370575, 46793196) := by decide +kernel
private theorem other_w131_7045_stage15_3 : pluckerChunk 121 37 37 17 158 17 19 cML_other_w131_7045_stage15 rIL_other_w131_7045_stage15 378 26 91 1370575 46793196 = (1645915, 67194723) := by decide +kernel
private theorem other_w131_7045_stage15_4 : pluckerChunk 121 37 37 17 158 17 19 cML_other_w131_7045_stage15 rIL_other_w131_7045_stage15 378 26 65 1645915 67194723 = (1693937, 71827614) := by decide +kernel
private theorem other_w131_7045_stage15_5 : pluckerChunk 121 37 37 17 158 17 19 cML_other_w131_7045_stage15 rIL_other_w131_7045_stage15 378 26 39 1693937 71827614 = (1693937, 71827614) := by decide +kernel
private theorem other_w131_7045_stage15_6 : pluckerChunk 121 37 37 17 158 17 19 cML_other_w131_7045_stage15 rIL_other_w131_7045_stage15 378 26 13 1693937 71827614 = (1693937, 71827614) := by decide +kernel
private theorem other_w131_7045_stage15_7 : pluckerChunk 121 37 37 17 158 17 19 cML_other_w131_7045_stage15 rIL_other_w131_7045_stage15 378 13 0 1693937 71827614 = (1693937, 71827614) := by decide +kernel
private theorem other_w131_7045_stage15 : pluckerUGFast 121 37 37 17 158 17 = (1693937, 71827614) := by
  apply pluckerUGFast_of_chunk cMF_other_w131_7045_stage15 root_other_w131_7045_stage15 cm_other_w131_7045_stage15 rl_other_w131_7045_stage15
  rw [show 37 + 158 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage15_0]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage15_1]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage15_2]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage15_3]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage15_4]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage15_5]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage15_6]
  exact other_w131_7045_stage15_7
theorem w131_7045_stage15 : skewCheck 1761 2030 25000 17 ⟨89,121,37,37,17,6,181⟩ = true :=
  skewCheck_of_vals stats_w131_7045_stage15 rank_w131_7045_stage15 other_w131_7045_stage15 ug_w131_7045_stage15 (by decide +kernel)

private theorem stats_w131_7045_stage17 : triStatsFast 184 58 58 27 = (139776, 14818720, 5235608) := by decide +kernel
private theorem rank_w131_7045_stage17_0 : triRankChunk 135 58 58 27 70 115 0 = 489974 := by decide +kernel
private theorem rank_w131_7045_stage17_1 : triRankChunk 135 58 58 27 70 45 489974 = 3964844 := by decide +kernel
private theorem rank_w131_7045_stage17_2 : triRankChunk 135 58 58 27 45 0 3964844 = 5483949 := by decide +kernel
private theorem rank_w131_7045_stage17 : triRankFastB 135 184 58 58 27 = 5483949 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 70 + 115 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_stage17_0]
  rw [show 115 = 70 + 45 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_stage17_1]
  exact rank_w131_7045_stage17_2
private def cML_ug_w131_7045_stage17 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_ug_w131_7045_stage17 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867]
private theorem cMF_ug_w131_7045_stage17 : cFastB 58 58 27 242 58 58 = 896 := by decide +kernel
private theorem root_ug_w131_7045_stage17 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem cm_ug_w131_7045_stage17 : buildCMid 58 58 27 242 (nmin (184 + 1) 58) 0 = cML_ug_w131_7045_stage17 := by decide +kernel
private theorem rl_ug_w131_7045_stage17 : buildRInf 40 896 200 1 = rIL_ug_w131_7045_stage17 := by decide +kernel
private theorem ug_w131_7045_stage17_0 : pluckerChunk 184 58 58 27 242 40 29 cML_ug_w131_7045_stage17 rIL_ug_w131_7045_stage17 896 26 274 0 0 = (229733, 9840585) := by decide +kernel
private theorem ug_w131_7045_stage17_1 : pluckerChunk 184 58 58 27 242 40 29 cML_ug_w131_7045_stage17 rIL_ug_w131_7045_stage17 896 26 248 229733 9840585 = (1542681, 69515349) := by decide +kernel
private theorem ug_w131_7045_stage17_2 : pluckerChunk 184 58 58 27 242 40 29 cML_ug_w131_7045_stage17 rIL_ug_w131_7045_stage17 896 26 222 1542681 69515349 = (3849000, 195751450) := by decide +kernel
private theorem ug_w131_7045_stage17_3 : pluckerChunk 184 58 58 27 242 40 29 cML_ug_w131_7045_stage17 rIL_ug_w131_7045_stage17 896 26 196 3849000 195751450 = (5620432, 337059240) := by decide +kernel
private theorem ug_w131_7045_stage17_4 : pluckerChunk 184 58 58 27 242 40 29 cML_ug_w131_7045_stage17 rIL_ug_w131_7045_stage17 896 26 170 5620432 337059240 = (6786168, 460244822) := by decide +kernel
private theorem ug_w131_7045_stage17_5 : pluckerChunk 184 58 58 27 242 40 29 cML_ug_w131_7045_stage17 rIL_ug_w131_7045_stage17 896 26 144 6786168 460244822 = (7347504, 533978946) := by decide +kernel
private theorem ug_w131_7045_stage17_6 : pluckerChunk 184 58 58 27 242 40 29 cML_ug_w131_7045_stage17 rIL_ug_w131_7045_stage17 896 26 118 7347504 533978946 = (7430521, 546893397) := by decide +kernel
private theorem ug_w131_7045_stage17_7 : pluckerChunk 184 58 58 27 242 40 29 cML_ug_w131_7045_stage17 rIL_ug_w131_7045_stage17 896 26 92 7430521 546893397 = (7430521, 546893397) := by decide +kernel
private theorem ug_w131_7045_stage17_8 : pluckerChunk 184 58 58 27 242 40 29 cML_ug_w131_7045_stage17 rIL_ug_w131_7045_stage17 896 26 66 7430521 546893397 = (7430521, 546893397) := by decide +kernel
private theorem ug_w131_7045_stage17_9 : pluckerChunk 184 58 58 27 242 40 29 cML_ug_w131_7045_stage17 rIL_ug_w131_7045_stage17 896 26 40 7430521 546893397 = (7430521, 546893397) := by decide +kernel
private theorem ug_w131_7045_stage17_10 : pluckerChunk 184 58 58 27 242 40 29 cML_ug_w131_7045_stage17 rIL_ug_w131_7045_stage17 896 26 14 7430521 546893397 = (7430521, 546893397) := by decide +kernel
private theorem ug_w131_7045_stage17_11 : pluckerChunk 184 58 58 27 242 40 29 cML_ug_w131_7045_stage17 rIL_ug_w131_7045_stage17 896 14 0 7430521 546893397 = (7430521, 546893397) := by decide +kernel
private theorem ug_w131_7045_stage17 : pluckerUGFast 184 58 58 27 242 40 = (7430521, 546893397) := by
  apply pluckerUGFast_of_chunk cMF_ug_w131_7045_stage17 root_ug_w131_7045_stage17 cm_ug_w131_7045_stage17 rl_ug_w131_7045_stage17
  rw [show 58 + 242 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage17_0]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage17_1]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage17_2]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage17_3]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage17_4]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage17_5]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage17_6]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage17_7]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage17_8]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage17_9]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage17_10]
  exact ug_w131_7045_stage17_11
private def cML_other_w131_7045_stage17 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_other_w131_7045_stage17 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884]
private theorem cMF_other_w131_7045_stage17 : cFastB 58 58 27 242 58 58 = 896 := by decide +kernel
private theorem root_other_w131_7045_stage17 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem cm_other_w131_7045_stage17 : buildCMid 58 58 27 242 (nmin (184 + 1) 58) 0 = cML_other_w131_7045_stage17 := by decide +kernel
private theorem rl_other_w131_7045_stage17 : buildRInf 8 896 200 1 = rIL_other_w131_7045_stage17 := by decide +kernel
private theorem other_w131_7045_stage17_0 : pluckerChunk 184 58 58 27 242 8 29 cML_other_w131_7045_stage17 rIL_other_w131_7045_stage17 896 26 274 0 0 = (285061, 3087433) := by decide +kernel
private theorem other_w131_7045_stage17_1 : pluckerChunk 184 58 58 27 242 8 29 cML_other_w131_7045_stage17 rIL_other_w131_7045_stage17 896 26 248 285061 3087433 = (1950777, 25442421) := by decide +kernel
private theorem other_w131_7045_stage17_2 : pluckerChunk 184 58 58 27 242 8 29 cML_other_w131_7045_stage17 rIL_other_w131_7045_stage17 896 26 222 1950777 25442421 = (5035222, 88835100) := by decide +kernel
private theorem other_w131_7045_stage17_3 : pluckerChunk 184 58 58 27 242 8 29 cML_other_w131_7045_stage17 rIL_other_w131_7045_stage17 896 26 196 5035222 88835100 = (7679205, 200134844) := by decide +kernel
private theorem other_w131_7045_stage17_4 : pluckerChunk 184 58 58 27 242 8 29 cML_other_w131_7045_stage17 rIL_other_w131_7045_stage17 896 26 170 7679205 200134844 = (9720933, 338511680) := by decide +kernel
private theorem other_w131_7045_stage17_5 : pluckerChunk 184 58 58 27 242 8 29 cML_other_w131_7045_stage17 rIL_other_w131_7045_stage17 896 26 144 9720933 338511680 = (11156965, 472821700) := by decide +kernel
private theorem other_w131_7045_stage17_6 : pluckerChunk 184 58 58 27 242 8 29 cML_other_w131_7045_stage17 rIL_other_w131_7045_stage17 896 26 118 11156965 472821700 = (11987382, 571579359) := by decide +kernel
private theorem other_w131_7045_stage17_7 : pluckerChunk 184 58 58 27 242 8 29 cML_other_w131_7045_stage17 rIL_other_w131_7045_stage17 896 26 92 11987382 571579359 = (12264827, 611340743) := by decide +kernel
private theorem other_w131_7045_stage17_8 : pluckerChunk 184 58 58 27 242 8 29 cML_other_w131_7045_stage17 rIL_other_w131_7045_stage17 896 26 66 12264827 611340743 = (12279611, 613797238) := by decide +kernel
private theorem other_w131_7045_stage17_9 : pluckerChunk 184 58 58 27 242 8 29 cML_other_w131_7045_stage17 rIL_other_w131_7045_stage17 896 26 40 12279611 613797238 = (12279611, 613797238) := by decide +kernel
private theorem other_w131_7045_stage17_10 : pluckerChunk 184 58 58 27 242 8 29 cML_other_w131_7045_stage17 rIL_other_w131_7045_stage17 896 26 14 12279611 613797238 = (12279611, 613797238) := by decide +kernel
private theorem other_w131_7045_stage17_11 : pluckerChunk 184 58 58 27 242 8 29 cML_other_w131_7045_stage17 rIL_other_w131_7045_stage17 896 14 0 12279611 613797238 = (12279611, 613797238) := by decide +kernel
private theorem other_w131_7045_stage17 : pluckerUGFast 184 58 58 27 242 8 = (12279611, 613797238) := by
  apply pluckerUGFast_of_chunk cMF_other_w131_7045_stage17 root_other_w131_7045_stage17 cm_other_w131_7045_stage17 rl_other_w131_7045_stage17
  rw [show 58 + 242 = 26 + 274 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage17_0]
  rw [show 274 = 26 + 248 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage17_1]
  rw [show 248 = 26 + 222 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage17_2]
  rw [show 222 = 26 + 196 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage17_3]
  rw [show 196 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage17_4]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage17_5]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage17_6]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage17_7]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage17_8]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage17_9]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage17_10]
  exact other_w131_7045_stage17_11
theorem w131_7045_stage17 : skewCheck 1761 2030 25000 8 ⟨135,184,58,58,27,40,158⟩ = true :=
  skewCheck_of_vals stats_w131_7045_stage17 rank_w131_7045_stage17 other_w131_7045_stage17 ug_w131_7045_stage17 (by decide +kernel)

private theorem stats_w131_7045_stage19 : triStatsFast 178 56 56 26 = (126387, 12958992, 4569453) := by decide +kernel
private theorem rank_w131_7045_stage19_0 : triRankChunk 131 56 56 26 70 109 0 = 482513 := by decide +kernel
private theorem rank_w131_7045_stage19_1 : triRankChunk 131 56 56 26 70 39 482513 = 3788061 := by decide +kernel
private theorem rank_w131_7045_stage19_2 : triRankChunk 131 56 56 26 39 0 3788061 = 4834488 := by decide +kernel
private theorem rank_w131_7045_stage19 : triRankFastB 131 178 56 56 26 = 4834488 := by
  apply triRankFastB_of_chunk
  rw [show 178 + 1 = 70 + 109 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_stage19_0]
  rw [show 109 = 70 + 39 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_stage19_1]
  exact rank_w131_7045_stage19_2
private def cML_ug_w131_7045_stage19 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_ug_w131_7045_stage19 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 630, 672, 715, 758, 802]
private theorem cMF_ug_w131_7045_stage19 : cFastB 56 56 26 234 56 56 = 837 := by decide +kernel
private theorem root_ug_w131_7045_stage19 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem cm_ug_w131_7045_stage19 : buildCMid 56 56 26 234 (nmin (178 + 1) 56) 0 = cML_ug_w131_7045_stage19 := by decide +kernel
private theorem rl_ug_w131_7045_stage19 : buildRInf 27 837 200 1 = rIL_ug_w131_7045_stage19 := by decide +kernel
private theorem ug_w131_7045_stage19_0 : pluckerChunk 178 56 56 26 234 27 28 cML_ug_w131_7045_stage19 rIL_ug_w131_7045_stage19 837 26 264 0 0 = (241836, 7214892) := by decide +kernel
private theorem ug_w131_7045_stage19_1 : pluckerChunk 178 56 56 26 234 27 28 cML_ug_w131_7045_stage19 rIL_ug_w131_7045_stage19 837 26 238 241836 7214892 = (1631952, 52314459) := by decide +kernel
private theorem ug_w131_7045_stage19_2 : pluckerChunk 178 56 56 26 234 27 28 cML_ug_w131_7045_stage19 rIL_ug_w131_7045_stage19 837 26 212 1631952 52314459 = (3954797, 152130385) := by decide +kernel
private theorem ug_w131_7045_stage19_3 : pluckerChunk 178 56 56 26 234 27 28 cML_ug_w131_7045_stage19 rIL_ug_w131_7045_stage19 837 26 186 3954797 152130385 = (5746028, 274789285) := by decide +kernel
private theorem ug_w131_7045_stage19_4 : pluckerChunk 178 56 56 26 234 27 28 cML_ug_w131_7045_stage19 rIL_ug_w131_7045_stage19 837 26 160 5746028 274789285 = (6971447, 390443473) := by decide +kernel
private theorem ug_w131_7045_stage19_5 : pluckerChunk 178 56 56 26 234 27 28 cML_ug_w131_7045_stage19 rIL_ug_w131_7045_stage19 837 26 134 6971447 390443473 = (7631093, 469673949) := by decide +kernel
private theorem ug_w131_7045_stage19_6 : pluckerChunk 178 56 56 26 234 27 28 cML_ug_w131_7045_stage19 rIL_ug_w131_7045_stage19 837 26 108 7631093 469673949 = (7782564, 491590850) := by decide +kernel
private theorem ug_w131_7045_stage19_7 : pluckerChunk 178 56 56 26 234 27 28 cML_ug_w131_7045_stage19 rIL_ug_w131_7045_stage19 837 26 82 7782564 491590850 = (7782713, 491616644) := by decide +kernel
private theorem ug_w131_7045_stage19_8 : pluckerChunk 178 56 56 26 234 27 28 cML_ug_w131_7045_stage19 rIL_ug_w131_7045_stage19 837 26 56 7782713 491616644 = (7782713, 491616644) := by decide +kernel
private theorem ug_w131_7045_stage19_9 : pluckerChunk 178 56 56 26 234 27 28 cML_ug_w131_7045_stage19 rIL_ug_w131_7045_stage19 837 26 30 7782713 491616644 = (7782713, 491616644) := by decide +kernel
private theorem ug_w131_7045_stage19_10 : pluckerChunk 178 56 56 26 234 27 28 cML_ug_w131_7045_stage19 rIL_ug_w131_7045_stage19 837 26 4 7782713 491616644 = (7782713, 491616644) := by decide +kernel
private theorem ug_w131_7045_stage19_11 : pluckerChunk 178 56 56 26 234 27 28 cML_ug_w131_7045_stage19 rIL_ug_w131_7045_stage19 837 4 0 7782713 491616644 = (7782713, 491616644) := by decide +kernel
private theorem ug_w131_7045_stage19 : pluckerUGFast 178 56 56 26 234 27 = (7782713, 491616644) := by
  apply pluckerUGFast_of_chunk cMF_ug_w131_7045_stage19 root_ug_w131_7045_stage19 cm_ug_w131_7045_stage19 rl_ug_w131_7045_stage19
  rw [show 56 + 234 = 26 + 264 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage19_0]
  rw [show 264 = 26 + 238 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage19_1]
  rw [show 238 = 26 + 212 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage19_2]
  rw [show 212 = 26 + 186 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage19_3]
  rw [show 186 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage19_4]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage19_5]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage19_6]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage19_7]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage19_8]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage19_9]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage19_10]
  exact ug_w131_7045_stage19_11
private def cML_other_w131_7045_stage19 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 512, 537, 561, 584, 606, 627, 647, 666, 684, 701, 717, 732, 746, 759, 771, 782, 792, 801, 809, 816, 822, 827, 831, 834, 836]
private def rIL_other_w131_7045_stage19 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696, 729, 762, 796, 830]
private theorem cMF_other_w131_7045_stage19 : cFastB 56 56 26 234 56 56 = 837 := by decide +kernel
private theorem root_other_w131_7045_stage19 : Nat.sqrt 837 = 28 := by decide +kernel
private theorem cm_other_w131_7045_stage19 : buildCMid 56 56 26 234 (nmin (178 + 1) 56) 0 = cML_other_w131_7045_stage19 := by decide +kernel
private theorem rl_other_w131_7045_stage19 : buildRInf 15 837 200 1 = rIL_other_w131_7045_stage19 := by decide +kernel
private theorem other_w131_7045_stage19_0 : pluckerChunk 178 56 56 26 234 15 28 cML_other_w131_7045_stage19 rIL_other_w131_7045_stage19 837 26 264 0 0 = (262584, 4682460) := by decide +kernel
private theorem other_w131_7045_stage19_1 : pluckerChunk 178 56 56 26 234 15 28 cML_other_w131_7045_stage19 rIL_other_w131_7045_stage19 837 26 238 262584 4682460 = (1784988, 35787111) := by decide +kernel
private theorem other_w131_7045_stage19_2 : pluckerChunk 178 56 56 26 234 15 28 cML_other_w131_7045_stage19 rIL_other_w131_7045_stage19 837 26 212 1784988 35787111 = (4386236, 113922597) := by decide +kernel
private theorem other_w131_7045_stage19_3 : pluckerChunk 178 56 56 26 234 15 28 cML_other_w131_7045_stage19 rIL_other_w131_7045_stage19 837 26 186 4386236 113922597 = (6472567, 228302759) := by decide +kernel
private theorem other_w131_7045_stage19_4 : pluckerChunk 178 56 56 26 234 15 28 cML_other_w131_7045_stage19 rIL_other_w131_7045_stage19 837 26 160 6472567 228302759 = (7993086, 351023409) := by decide +kernel
private theorem other_w131_7045_stage19_5 : pluckerChunk 178 56 56 26 234 15 28 cML_other_w131_7045_stage19 rIL_other_w131_7045_stage19 837 26 134 7993086 351023409 = (8947793, 452662323) := by decide +kernel
private theorem other_w131_7045_stage19_6 : pluckerChunk 178 56 56 26 234 15 28 cML_other_w131_7045_stage19 rIL_other_w131_7045_stage19 837 26 108 8947793 452662323 = (9344828, 504917637) := by decide +kernel
private theorem other_w131_7045_stage19_7 : pluckerChunk 178 56 56 26 234 15 28 cML_other_w131_7045_stage19 rIL_other_w131_7045_stage19 837 26 82 9344828 504917637 = (9382758, 510797438) := by decide +kernel
private theorem other_w131_7045_stage19_8 : pluckerChunk 178 56 56 26 234 15 28 cML_other_w131_7045_stage19 rIL_other_w131_7045_stage19 837 26 56 9382758 510797438 = (9382758, 510797438) := by decide +kernel
private theorem other_w131_7045_stage19_9 : pluckerChunk 178 56 56 26 234 15 28 cML_other_w131_7045_stage19 rIL_other_w131_7045_stage19 837 26 30 9382758 510797438 = (9382758, 510797438) := by decide +kernel
private theorem other_w131_7045_stage19_10 : pluckerChunk 178 56 56 26 234 15 28 cML_other_w131_7045_stage19 rIL_other_w131_7045_stage19 837 26 4 9382758 510797438 = (9382758, 510797438) := by decide +kernel
private theorem other_w131_7045_stage19_11 : pluckerChunk 178 56 56 26 234 15 28 cML_other_w131_7045_stage19 rIL_other_w131_7045_stage19 837 4 0 9382758 510797438 = (9382758, 510797438) := by decide +kernel
private theorem other_w131_7045_stage19 : pluckerUGFast 178 56 56 26 234 15 = (9382758, 510797438) := by
  apply pluckerUGFast_of_chunk cMF_other_w131_7045_stage19 root_other_w131_7045_stage19 cm_other_w131_7045_stage19 rl_other_w131_7045_stage19
  rw [show 56 + 234 = 26 + 264 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage19_0]
  rw [show 264 = 26 + 238 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage19_1]
  rw [show 238 = 26 + 212 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage19_2]
  rw [show 212 = 26 + 186 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage19_3]
  rw [show 186 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage19_4]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage19_5]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage19_6]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage19_7]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage19_8]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage19_9]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage19_10]
  exact other_w131_7045_stage19_11
theorem w131_7045_stage19 : skewCheck 1761 2030 25000 15 ⟨131,178,56,56,26,27,167⟩ = true :=
  skewCheck_of_vals stats_w131_7045_stage19 rank_w131_7045_stage19 other_w131_7045_stage19 ug_w131_7045_stage19 (by decide +kernel)

private theorem stats_w131_7045_stage20 : triStatsFast 188 58 58 26 = (142560, 15400341, 5328522) := by decide +kernel
private theorem rank_w131_7045_stage20_0 : triRankChunk 138 58 58 26 70 119 0 = 465860 := by decide +kernel
private theorem rank_w131_7045_stage20_1 : triRankChunk 138 58 58 26 70 49 465860 = 3887553 := by decide +kernel
private theorem rank_w131_7045_stage20_2 : triRankChunk 138 58 58 26 49 0 3887553 = 5742417 := by decide +kernel
private theorem rank_w131_7045_stage20 : triRankFastB 138 188 58 58 26 = 5742417 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 70 + 119 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_stage20_0]
  rw [show 119 = 70 + 49 by decide, triRankChunk_add, Nat.zero_add, rank_w131_7045_stage20_1]
  exact rank_w131_7045_stage20_2
private def cML_ug_w131_7045_stage20 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 566, 591, 615, 638, 660, 681, 701, 720, 738, 755, 771, 786, 800, 813, 825, 836, 846, 855, 863, 870, 876, 881, 885, 888, 890]
private def rIL_ug_w131_7045_stage20 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 587, 628, 669, 711, 753, 796, 839, 883]
private theorem cMF_ug_w131_7045_stage20 : cFastB 58 58 26 246 58 58 = 891 := by decide +kernel
private theorem root_ug_w131_7045_stage20 : Nat.sqrt 891 = 29 := by decide +kernel
private theorem cm_ug_w131_7045_stage20 : buildCMid 58 58 26 246 (nmin (188 + 1) 58) 0 = cML_ug_w131_7045_stage20 := by decide +kernel
private theorem rl_ug_w131_7045_stage20 : buildRInf 26 891 200 1 = rIL_ug_w131_7045_stage20 := by decide +kernel
private theorem ug_w131_7045_stage20_0 : pluckerChunk 188 58 58 26 246 26 29 cML_ug_w131_7045_stage20 rIL_ug_w131_7045_stage20 891 26 278 0 0 = (260855, 7521065) := by decide +kernel
private theorem ug_w131_7045_stage20_1 : pluckerChunk 188 58 58 26 246 26 29 cML_ug_w131_7045_stage20 rIL_ug_w131_7045_stage20 891 26 252 260855 7521065 = (1772235, 55027023) := by decide +kernel
private theorem ug_w131_7045_stage20_2 : pluckerChunk 188 58 58 26 246 26 29 cML_ug_w131_7045_stage20 rIL_ug_w131_7045_stage20 891 26 226 1772235 55027023 = (4474707, 165079934) := by decide +kernel
private theorem ug_w131_7045_stage20_3 : pluckerChunk 188 58 58 26 246 26 29 cML_ug_w131_7045_stage20 rIL_ug_w131_7045_stage20 891 26 200 4474707 165079934 = (6654144, 308407391) := by decide +kernel
private theorem ug_w131_7045_stage20_4 : pluckerChunk 188 58 58 26 246 26 29 cML_ug_w131_7045_stage20 rIL_ug_w131_7045_stage20 891 26 174 6654144 308407391 = (8231265, 453034796) := by decide +kernel
private theorem ug_w131_7045_stage20_5 : pluckerChunk 188 58 58 26 246 26 29 cML_ug_w131_7045_stage20 rIL_ug_w131_7045_stage20 891 26 148 8231265 453034796 = (9206070, 567641717) := by decide +kernel
private theorem ug_w131_7045_stage20_6 : pluckerChunk 188 58 58 26 246 26 29 cML_ug_w131_7045_stage20 rIL_ug_w131_7045_stage20 891 26 122 9206070 567641717 = (9588559, 622352609) := by decide +kernel
private theorem ug_w131_7045_stage20_7 : pluckerChunk 188 58 58 26 246 26 29 cML_ug_w131_7045_stage20 rIL_ug_w131_7045_stage20 891 26 96 9588559 622352609 = (9613053, 626451325) := by decide +kernel
private theorem ug_w131_7045_stage20_8 : pluckerChunk 188 58 58 26 246 26 29 cML_ug_w131_7045_stage20 rIL_ug_w131_7045_stage20 891 26 70 9613053 626451325 = (9613053, 626451325) := by decide +kernel
private theorem ug_w131_7045_stage20_9 : pluckerChunk 188 58 58 26 246 26 29 cML_ug_w131_7045_stage20 rIL_ug_w131_7045_stage20 891 26 44 9613053 626451325 = (9613053, 626451325) := by decide +kernel
private theorem ug_w131_7045_stage20_10 : pluckerChunk 188 58 58 26 246 26 29 cML_ug_w131_7045_stage20 rIL_ug_w131_7045_stage20 891 26 18 9613053 626451325 = (9613053, 626451325) := by decide +kernel
private theorem ug_w131_7045_stage20_11 : pluckerChunk 188 58 58 26 246 26 29 cML_ug_w131_7045_stage20 rIL_ug_w131_7045_stage20 891 18 0 9613053 626451325 = (9613053, 626451325) := by decide +kernel
private theorem ug_w131_7045_stage20 : pluckerUGFast 188 58 58 26 246 26 = (9613053, 626451325) := by
  apply pluckerUGFast_of_chunk cMF_ug_w131_7045_stage20 root_ug_w131_7045_stage20 cm_ug_w131_7045_stage20 rl_ug_w131_7045_stage20
  rw [show 58 + 246 = 26 + 278 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage20_0]
  rw [show 278 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage20_1]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage20_2]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage20_3]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage20_4]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage20_5]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage20_6]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage20_7]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage20_8]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage20_9]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, ug_w131_7045_stage20_10]
  exact ug_w131_7045_stage20_11
private def cML_other_w131_7045_stage20 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 566, 591, 615, 638, 660, 681, 701, 720, 738, 755, 771, 786, 800, 813, 825, 836, 846, 855, 863, 870, 876, 881, 885, 888, 890]
private def rIL_other_w131_7045_stage20 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702, 739, 776, 814, 852]
private theorem cMF_other_w131_7045_stage20 : cFastB 58 58 26 246 58 58 = 891 := by decide +kernel
private theorem root_other_w131_7045_stage20 : Nat.sqrt 891 = 29 := by decide +kernel
private theorem cm_other_w131_7045_stage20 : buildCMid 58 58 26 246 (nmin (188 + 1) 58) 0 = cML_other_w131_7045_stage20 := by decide +kernel
private theorem rl_other_w131_7045_stage20 : buildRInf 20 891 200 1 = rIL_other_w131_7045_stage20 := by decide +kernel
private theorem other_w131_7045_stage20_0 : pluckerChunk 188 58 58 26 246 20 29 cML_other_w131_7045_stage20 rIL_other_w131_7045_stage20 891 26 278 0 0 = (271229, 6192605) := by decide +kernel
private theorem other_w131_7045_stage20_1 : pluckerChunk 188 58 58 26 246 20 29 cML_other_w131_7045_stage20 rIL_other_w131_7045_stage20 891 26 252 271229 6192605 = (1848753, 46304241) := by decide +kernel
private theorem other_w131_7045_stage20_2 : pluckerChunk 188 58 58 26 246 20 29 cML_other_w131_7045_stage20 rIL_other_w131_7045_stage20 891 26 226 1848753 46304241 = (4694106, 144198317) := by decide +kernel
private theorem other_w131_7045_stage20_3 : pluckerChunk 188 58 58 26 246 20 29 cML_other_w131_7045_stage20 rIL_other_w131_7045_stage20 891 26 200 4694106 144198317 = (7024993, 282168448) := by decide +kernel
private theorem other_w131_7045_stage20_4 : pluckerChunk 188 58 58 26 246 20 29 cML_other_w131_7045_stage20 rIL_other_w131_7045_stage20 891 26 174 7024993 282168448 = (8753564, 429313927) := by decide +kernel
private theorem other_w131_7045_stage20_5 : pluckerChunk 188 58 58 26 246 20 29 cML_other_w131_7045_stage20 rIL_other_w131_7045_stage20 891 26 148 8753564 429313927 = (9879819, 554314322) := by decide +kernel
private theorem other_w131_7045_stage20_6 : pluckerChunk 188 58 58 26 246 20 29 cML_other_w131_7045_stage20 rIL_other_w131_7045_stage20 891 26 122 9879819 554314322 = (10406159, 626179560) := by decide +kernel
private theorem other_w131_7045_stage20_7 : pluckerChunk 188 58 58 26 246 20 29 cML_other_w131_7045_stage20 rIL_other_w131_7045_stage20 891 26 96 10406159 626179560 = (10479239, 637915521) := by decide +kernel
private theorem other_w131_7045_stage20_8 : pluckerChunk 188 58 58 26 246 20 29 cML_other_w131_7045_stage20 rIL_other_w131_7045_stage20 891 26 70 10479239 637915521 = (10479239, 637915521) := by decide +kernel
private theorem other_w131_7045_stage20_9 : pluckerChunk 188 58 58 26 246 20 29 cML_other_w131_7045_stage20 rIL_other_w131_7045_stage20 891 26 44 10479239 637915521 = (10479239, 637915521) := by decide +kernel
private theorem other_w131_7045_stage20_10 : pluckerChunk 188 58 58 26 246 20 29 cML_other_w131_7045_stage20 rIL_other_w131_7045_stage20 891 26 18 10479239 637915521 = (10479239, 637915521) := by decide +kernel
private theorem other_w131_7045_stage20_11 : pluckerChunk 188 58 58 26 246 20 29 cML_other_w131_7045_stage20 rIL_other_w131_7045_stage20 891 18 0 10479239 637915521 = (10479239, 637915521) := by decide +kernel
private theorem other_w131_7045_stage20 : pluckerUGFast 188 58 58 26 246 20 = (10479239, 637915521) := by
  apply pluckerUGFast_of_chunk cMF_other_w131_7045_stage20 root_other_w131_7045_stage20 cm_other_w131_7045_stage20 rl_other_w131_7045_stage20
  rw [show 58 + 246 = 26 + 278 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage20_0]
  rw [show 278 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage20_1]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage20_2]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage20_3]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage20_4]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage20_5]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage20_6]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage20_7]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage20_8]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage20_9]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, other_w131_7045_stage20_10]
  exact other_w131_7045_stage20_11
theorem w131_7045_stage20 : skewCheck 1761 2030 25000 20 ⟨138,188,58,58,26,26,186⟩ = true :=
  skewCheck_of_vals stats_w131_7045_stage20 rank_w131_7045_stage20 other_w131_7045_stage20 ug_w131_7045_stage20 (by decide +kernel)

theorem w131_7045_window_dimensions : windowCheck win704631 = true :=
  windowCheck_of_rows (W := win704631) (by decide) (by decide) (by decide) w131_7045_row0 w131_7045_row0 w131_7045_row0 w131_7045_row0 w131_7045_row0 w131_7045_row0 w131_7045_row6 w131_7045_row6 w131_7045_row6 w131_7045_row9 w131_7045_row10 w131_7045_row10

#print axioms w131_7045_window_dimensions

end Koala7000.MiddleBanks
