import ProximityPrize.SubmissionLower.FractionalDimensions7040W11
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704012 : WindowCert :=
  { lo := 2901, hi := 3000
    ones := ![
    ⟨191,260,84,84,39,2,81838⟩,
    ⟨191,260,84,84,39,2,81838⟩,
    ⟨191,260,84,84,39,2,81838⟩,
    ⟨191,260,84,84,39,2,81838⟩,
    ⟨191,260,84,84,39,2,81838⟩,
    ⟨191,260,84,84,39,2,81838⟩,
    ⟨302,411,133,133,63,8,14739⟩,
    ⟨292,396,130,130,62,8,306985⟩,
    ⟨308,419,136,136,65,9,335646⟩,
    ⟨293,398,130,130,62,3,1594⟩]
    h0 := ⟨60,82,26,26,13,1,64⟩
    h1 := ⟨60,82,26,26,13,1,64⟩
    mI := 0
    skI := ⟨128,203,65,65,29,195,1⟩
    mT := 0
    skT := ⟨66,202,69,69,32,202,1⟩
    mU := 0
    skU := ⟨66,202,69,69,32,202,1⟩
  }

private theorem stats_r0 : triStatsFast 260 84 84 39 = (402960, 60562220, 21878020) := by decide +kernel
private theorem rank_r0_0 : triRankChunk 191 84 84 39 70 191 0 = 722419 := by decide +kernel
private theorem rank_r0_1 : triRankChunk 191 84 84 39 70 121 722419 = 5986735 := by decide +kernel
private theorem rank_r0_2 : triRankChunk 191 84 84 39 70 51 5986735 = 18711975 := by decide +kernel
private theorem rank_r0_3 : triRankChunk 191 84 84 39 51 0 18711975 = 22261855 := by decide +kernel
private theorem rank_r0 : triRankFastB 191 260 84 84 39 = 22261855 := by
  apply triRankFastB_of_chunk
  rw [show 260 + 1 = 70 + 191 by decide, triRankChunk_add, Nat.zero_add, rank_r0_0]
  rw [show 191 = 70 + 121 by decide, triRankChunk_add, Nat.zero_add, rank_r0_1]
  rw [show 121 = 70 + 51 by decide, triRankChunk_add, Nat.zero_add, rank_r0_2]
  exact rank_r0_3
private def cML_ug_r0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 860, 900, 940, 980, 1020, 1060, 1099, 1137, 1174, 1210, 1245, 1279, 1312, 1344, 1375, 1405, 1434, 1462, 1489, 1515, 1540, 1564, 1587, 1609, 1630, 1650, 1669, 1687, 1704, 1720, 1735, 1749, 1762, 1774, 1785, 1795, 1804, 1812, 1819, 1825, 1830, 1834, 1837, 1839]
private def rIL_ug_r0 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797]
private theorem cMF_ug_r0 : cFastB 84 84 39 344 84 84 = 1840 := by decide +kernel
private theorem root_ug_r0 : Nat.sqrt 1840 = 42 := by decide +kernel
private theorem cm_ug_r0 : buildCMid 84 84 39 344 (nmin (260 + 1) 84) 0 = cML_ug_r0 := by decide +kernel
private theorem rl_ug_r0 : buildRInf 2 1840 200 1 = rIL_ug_r0 := by decide +kernel
private theorem ug_r0_0 : pluckerChunk 260 84 84 39 344 2 42 cML_ug_r0 rIL_ug_r0 1840 26 402 0 0 = (426839, 2059553) := by decide +kernel
private theorem ug_r0_1 : pluckerChunk 260 84 84 39 344 2 42 cML_ug_r0 rIL_ug_r0 1840 26 376 426839 2059553 = (2996523, 21026247) := by decide +kernel
private theorem ug_r0_2 : pluckerChunk 260 84 84 39 344 2 42 cML_ug_r0 rIL_ug_r0 1840 26 350 2996523 21026247 = (9337029, 86305617) := by decide +kernel
private theorem ug_r0_3 : pluckerChunk 260 84 84 39 344 2 42 cML_ug_r0 rIL_ug_r0 1840 26 324 9337029 86305617 = (18924505, 236542816) := by decide +kernel
private theorem ug_r0_4 : pluckerChunk 260 84 84 39 344 2 42 cML_ug_r0 rIL_ug_r0 1840 26 298 18924505 236542816 = (27956716, 508712424) := by decide +kernel
private theorem ug_r0_5 : pluckerChunk 260 84 84 39 344 2 42 cML_ug_r0 rIL_ug_r0 1840 26 272 27956716 508712424 = (35948167, 919903055) := by decide +kernel
private theorem ug_r0_6 : pluckerChunk 260 84 84 39 344 2 42 cML_ug_r0 rIL_ug_r0 1840 26 246 35948167 919903055 = (42722115, 1439408629) := by decide +kernel
private theorem ug_r0_7 : pluckerChunk 260 84 84 39 344 2 42 cML_ug_r0 rIL_ug_r0 1840 26 220 42722115 1439408629 = (48252289, 2006414575) := by decide +kernel
private theorem ug_r0_8 : pluckerChunk 260 84 84 39 344 2 42 cML_ug_r0 rIL_ug_r0 1840 26 194 48252289 2006414575 = (52538623, 2556248769) := by decide +kernel
private theorem ug_r0_9 : pluckerChunk 260 84 84 39 344 2 42 cML_ug_r0 rIL_ug_r0 1840 26 168 52538623 2556248769 = (55581118, 3024231699) := by decide +kernel
private theorem ug_r0_10 : pluckerChunk 260 84 84 39 344 2 42 cML_ug_r0 rIL_ug_r0 1840 26 142 55581118 3024231699 = (57400637, 3349715544) := by decide +kernel
private theorem ug_r0_11 : pluckerChunk 260 84 84 39 344 2 42 cML_ug_r0 rIL_ug_r0 1840 26 116 57400637 3349715544 = (58173201, 3507015621) := by decide +kernel
private theorem ug_r0_12 : pluckerChunk 260 84 84 39 344 2 42 cML_ug_r0 rIL_ug_r0 1840 26 90 58173201 3507015621 = (58303058, 3536637566) := by decide +kernel
private theorem ug_r0_13 : pluckerChunk 260 84 84 39 344 2 42 cML_ug_r0 rIL_ug_r0 1840 26 64 58303058 3536637566 = (58303058, 3536637566) := by decide +kernel
private theorem ug_r0_14 : pluckerChunk 260 84 84 39 344 2 42 cML_ug_r0 rIL_ug_r0 1840 26 38 58303058 3536637566 = (58303058, 3536637566) := by decide +kernel
private theorem ug_r0_15 : pluckerChunk 260 84 84 39 344 2 42 cML_ug_r0 rIL_ug_r0 1840 26 12 58303058 3536637566 = (58303058, 3536637566) := by decide +kernel
private theorem ug_r0_16 : pluckerChunk 260 84 84 39 344 2 42 cML_ug_r0 rIL_ug_r0 1840 12 0 58303058 3536637566 = (58303058, 3536637566) := by decide +kernel
private theorem ug_r0 : pluckerUGFast 260 84 84 39 344 2 = (58303058, 3536637566) := by
  apply pluckerUGFast_of_chunk cMF_ug_r0 root_ug_r0 cm_ug_r0 rl_ug_r0
  rw [show 84 + 344 = 26 + 402 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_0]
  rw [show 402 = 26 + 376 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_1]
  rw [show 376 = 26 + 350 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_2]
  rw [show 350 = 26 + 324 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_3]
  rw [show 324 = 26 + 298 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_4]
  rw [show 298 = 26 + 272 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_5]
  rw [show 272 = 26 + 246 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_6]
  rw [show 246 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_7]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_8]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_9]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_10]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_11]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_12]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_13]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_14]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, ug_r0_15]
  exact ug_r0_16
private theorem r0 : rowCheck 2901 3000 1 ⟨191,260,84,84,39,2,81838⟩ = true :=
  rowCheck_of_vals stats_r0 rank_r0 ug_r0 (by decide +kernel)

private theorem stats_r6 : triStatsFast 411 133 133 63 = (1569952, 373096480, 135304736) := by decide +kernel
private theorem rank_r6_0 : triRankChunk 302 133 133 63 70 342 0 = 1138111 := by decide +kernel
private theorem rank_r6_1 : triRankChunk 302 133 133 63 70 272 1138111 = 9103236 := by decide +kernel
private theorem rank_r6_2 : triRankChunk 302 133 133 63 70 202 9103236 = 31543577 := by decide +kernel
private theorem rank_r6_3 : triRankChunk 302 133 133 63 70 132 31543577 = 74662816 := by decide +kernel
private theorem rank_r6_4 : triRankChunk 302 133 133 63 70 62 74662816 = 126209850 := by decide +kernel
private theorem rank_r6_5 : triRankChunk 302 133 133 63 62 0 126209850 = 136886250 := by decide +kernel
private theorem rank_r6 : triRankFastB 302 411 133 133 63 = 136886250 := by
  apply triRankFastB_of_chunk
  rw [show 411 + 1 = 70 + 342 by decide, triRankChunk_add, Nat.zero_add, rank_r6_0]
  rw [show 342 = 70 + 272 by decide, triRankChunk_add, Nat.zero_add, rank_r6_1]
  rw [show 272 = 70 + 202 by decide, triRankChunk_add, Nat.zero_add, rank_r6_2]
  rw [show 202 = 70 + 132 by decide, triRankChunk_add, Nat.zero_add, rank_r6_3]
  rw [show 132 = 70 + 62 by decide, triRankChunk_add, Nat.zero_add, rank_r6_4]
  exact rank_r6_5
private def cML_ug_r6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2144, 2208, 2272, 2336, 2400, 2464, 2528, 2591, 2653, 2714, 2774, 2833, 2891, 2948, 3004, 3059, 3113, 3166, 3218, 3269, 3319, 3368, 3416, 3463, 3509, 3554, 3598, 3641, 3683, 3724, 3764, 3803, 3841, 3878, 3914, 3949, 3983, 4016, 4048, 4079, 4109, 4138, 4166, 4193, 4219, 4244, 4268, 4291, 4313, 4334, 4354, 4373, 4391, 4408, 4424, 4439, 4453, 4466, 4478, 4489, 4499, 4508, 4516, 4523, 4529, 4534, 4538, 4541, 4543]
private def rIL_ug_r6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198, 3256, 3314, 3373, 3432, 3492, 3552, 3613, 3674, 3736, 3798, 3861, 3924, 3988, 4052, 4117, 4182, 4248, 4314, 4381, 4448, 4516]
private theorem cMF_ug_r6 : cFastB 133 133 63 544 133 133 = 4544 := by decide +kernel
private theorem root_ug_r6 : Nat.sqrt 4544 = 67 := by decide +kernel
private theorem cm_ug_r6 : buildCMid 133 133 63 544 (nmin (411 + 1) 133) 0 = cML_ug_r6 := by decide +kernel
private theorem rl_ug_r6 : buildRInf 8 4544 200 1 = rIL_ug_r6 := by decide +kernel
private theorem ug_r6_0 : pluckerChunk 411 133 133 63 544 8 67 cML_ug_r6 rIL_ug_r6 4544 26 651 0 0 = (677544, 7331652) := by decide +kernel
private theorem ug_r6_1 : pluckerChunk 411 133 133 63 544 8 67 cML_ug_r6 rIL_ug_r6 4544 26 625 677544 7331652 = (4845708, 62988675) := by decide +kernel
private theorem ug_r6_2 : pluckerChunk 411 133 133 63 544 8 67 cML_ug_r6 rIL_ug_r6 4544 26 599 4845708 62988675 = (15406729, 234178186) := by decide +kernel
private theorem ug_r6_3 : pluckerChunk 411 133 133 63 544 8 67 cML_ug_r6 rIL_ug_r6 4544 26 573 15406729 234178186 = (34843949, 606978790) := by decide +kernel
private theorem ug_r6_4 : pluckerChunk 411 133 133 63 544 8 67 cML_ug_r6 rIL_ug_r6 4544 26 547 34843949 606978790 = (65220773, 1282268897) := by decide +kernel
private theorem ug_r6_5 : pluckerChunk 411 133 133 63 544 8 67 cML_ug_r6 rIL_ug_r6 4544 26 521 65220773 1282268897 = (102566313, 2364437563) := by decide +kernel
private theorem ug_r6_6 : pluckerChunk 411 133 133 63 544 8 67 cML_ug_r6 rIL_ug_r6 4544 26 495 102566313 2364437563 = (138175495, 3941345341) := by decide +kernel
private theorem ug_r6_7 : pluckerChunk 411 133 133 63 544 8 67 cML_ug_r6 rIL_ug_r6 4544 26 469 138175495 3941345341 = (171390921, 6073143258) := by decide +kernel
private theorem ug_r6_8 : pluckerChunk 411 133 133 63 544 8 67 cML_ug_r6 rIL_ug_r6 4544 26 443 171390921 6073143258 = (201796320, 8739602109) := by decide +kernel
private theorem ug_r6_9 : pluckerChunk 411 133 133 63 544 8 67 cML_ug_r6 rIL_ug_r6 4544 26 417 201796320 8739602109 = (229178062, 11838179553) := by decide +kernel
private theorem ug_r6_10 : pluckerChunk 411 133 133 63 544 8 67 cML_ug_r6 rIL_ug_r6 4544 26 391 229178062 11838179553 = (253488530, 15219394065) := by decide +kernel
private theorem ug_r6_11 : pluckerChunk 411 133 133 63 544 8 67 cML_ug_r6 rIL_ug_r6 4544 26 365 253488530 15219394065 = (274727254, 18723600017) := by decide +kernel
private theorem ug_r6_12 : pluckerChunk 411 133 133 63 544 8 67 cML_ug_r6 rIL_ug_r6 4544 26 339 274727254 18723600017 = (292894234, 22191066721) := by decide +kernel
private theorem ug_r6_13 : pluckerChunk 411 133 133 63 544 8 67 cML_ug_r6 rIL_ug_r6 4544 26 313 292894234 22191066721 = (307989470, 25462063489) := by decide +kernel
private theorem ug_r6_14 : pluckerChunk 411 133 133 63 544 8 67 cML_ug_r6 rIL_ug_r6 4544 26 287 307989470 25462063489 = (320012962, 28376859633) := by decide +kernel
private theorem ug_r6_15 : pluckerChunk 411 133 133 63 544 8 67 cML_ug_r6 rIL_ug_r6 4544 26 261 320012962 28376859633 = (328966480, 30776225354) := by decide +kernel
private theorem ug_r6_16 : pluckerChunk 411 133 133 63 544 8 67 cML_ug_r6 rIL_ug_r6 4544 26 235 328966480 30776225354 = (334953344, 32532211649) := by decide +kernel
private theorem ug_r6_17 : pluckerChunk 411 133 133 63 544 8 67 cML_ug_r6 rIL_ug_r6 4544 26 209 334953344 32532211649 = (338344368, 33613053311) := by decide +kernel
private theorem ug_r6_18 : pluckerChunk 411 133 133 63 544 8 67 cML_ug_r6 rIL_ug_r6 4544 26 183 338344368 33613053311 = (339745924, 34096776494) := by decide +kernel
private theorem ug_r6_19 : pluckerChunk 411 133 133 63 544 8 67 cML_ug_r6 rIL_ug_r6 4544 26 157 339745924 34096776494 = (339992872, 34188845014) := by decide +kernel
private theorem ug_r6_20 : pluckerChunk 411 133 133 63 544 8 67 cML_ug_r6 rIL_ug_r6 4544 26 131 339992872 34188845014 = (339993024, 34188906719) := by decide +kernel
private theorem ug_r6_21 : pluckerChunk 411 133 133 63 544 8 67 cML_ug_r6 rIL_ug_r6 4544 26 105 339993024 34188906719 = (339993024, 34188906719) := by decide +kernel
private theorem ug_r6_22 : pluckerChunk 411 133 133 63 544 8 67 cML_ug_r6 rIL_ug_r6 4544 26 79 339993024 34188906719 = (339993024, 34188906719) := by decide +kernel
private theorem ug_r6_23 : pluckerChunk 411 133 133 63 544 8 67 cML_ug_r6 rIL_ug_r6 4544 26 53 339993024 34188906719 = (339993024, 34188906719) := by decide +kernel
private theorem ug_r6_24 : pluckerChunk 411 133 133 63 544 8 67 cML_ug_r6 rIL_ug_r6 4544 26 27 339993024 34188906719 = (339993024, 34188906719) := by decide +kernel
private theorem ug_r6_25 : pluckerChunk 411 133 133 63 544 8 67 cML_ug_r6 rIL_ug_r6 4544 26 1 339993024 34188906719 = (339993024, 34188906719) := by decide +kernel
private theorem ug_r6_26 : pluckerChunk 411 133 133 63 544 8 67 cML_ug_r6 rIL_ug_r6 4544 1 0 339993024 34188906719 = (339993024, 34188906719) := by decide +kernel
private theorem ug_r6 : pluckerUGFast 411 133 133 63 544 8 = (339993024, 34188906719) := by
  apply pluckerUGFast_of_chunk cMF_ug_r6 root_ug_r6 cm_ug_r6 rl_ug_r6
  rw [show 133 + 544 = 26 + 651 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_0]
  rw [show 651 = 26 + 625 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_1]
  rw [show 625 = 26 + 599 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_2]
  rw [show 599 = 26 + 573 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_3]
  rw [show 573 = 26 + 547 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_4]
  rw [show 547 = 26 + 521 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_5]
  rw [show 521 = 26 + 495 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_6]
  rw [show 495 = 26 + 469 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_7]
  rw [show 469 = 26 + 443 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_8]
  rw [show 443 = 26 + 417 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_9]
  rw [show 417 = 26 + 391 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_10]
  rw [show 391 = 26 + 365 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_11]
  rw [show 365 = 26 + 339 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_12]
  rw [show 339 = 26 + 313 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_13]
  rw [show 313 = 26 + 287 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_14]
  rw [show 287 = 26 + 261 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_15]
  rw [show 261 = 26 + 235 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_16]
  rw [show 235 = 26 + 209 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_17]
  rw [show 209 = 26 + 183 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_18]
  rw [show 183 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_19]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_20]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_21]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_22]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_23]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_24]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_25]
  exact ug_r6_26
private theorem r6 : rowCheck 2901 3000 1 ⟨302,411,133,133,63,8,14739⟩ = true :=
  rowCheck_of_vals stats_r6 rank_r6 ug_r6 (by decide +kernel)

private theorem stats_r7 : triStatsFast 396 130 130 62 = (1443204, 331077663, 121553418) := by decide +kernel
private theorem rank_r7_0 : triRankChunk 292 130 130 62 70 327 0 = 1230827 := by decide +kernel
private theorem rank_r7_1 : triRankChunk 292 130 130 62 70 257 1230827 = 9426777 := by decide +kernel
private theorem rank_r7_2 : triRankChunk 292 130 130 62 70 187 9426777 = 32062230 := by decide +kernel
private theorem rank_r7_3 : triRankChunk 292 130 130 62 70 117 32062230 = 74743501 := by decide +kernel
private theorem rank_r7_4 : triRankChunk 292 130 130 62 70 47 74743501 = 117206306 := by decide +kernel
private theorem rank_r7_5 : triRankChunk 292 130 130 62 47 0 117206306 = 121950486 := by decide +kernel
private theorem rank_r7 : triRankFastB 292 396 130 130 62 = 121950486 := by
  apply triRankFastB_of_chunk
  rw [show 396 + 1 = 70 + 327 by decide, triRankChunk_add, Nat.zero_add, rank_r7_0]
  rw [show 327 = 70 + 257 by decide, triRankChunk_add, Nat.zero_add, rank_r7_1]
  rw [show 257 = 70 + 187 by decide, triRankChunk_add, Nat.zero_add, rank_r7_2]
  rw [show 187 = 70 + 117 by decide, triRankChunk_add, Nat.zero_add, rank_r7_3]
  rw [show 117 = 70 + 47 by decide, triRankChunk_add, Nat.zero_add, rank_r7_4]
  exact rank_r7_5
private def cML_ug_r7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2079, 2142, 2205, 2268, 2331, 2394, 2456, 2517, 2577, 2636, 2694, 2751, 2807, 2862, 2916, 2969, 3021, 3072, 3122, 3171, 3219, 3266, 3312, 3357, 3401, 3444, 3486, 3527, 3567, 3606, 3644, 3681, 3717, 3752, 3786, 3819, 3851, 3882, 3912, 3941, 3969, 3996, 4022, 4047, 4071, 4094, 4116, 4137, 4157, 4176, 4194, 4211, 4227, 4242, 4256, 4269, 4281, 4292, 4302, 4311, 4319, 4326, 4332, 4337, 4341, 4344, 4346]
private def rIL_ug_r7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198, 3256, 3314, 3373, 3432, 3492, 3552, 3613, 3674, 3736, 3798, 3861, 3924, 3988, 4052, 4117, 4182, 4248, 4314]
private theorem cMF_ug_r7 : cFastB 130 130 62 526 130 130 = 4347 := by decide +kernel
private theorem root_ug_r7 : Nat.sqrt 4347 = 65 := by decide +kernel
private theorem cm_ug_r7 : buildCMid 130 130 62 526 (nmin (396 + 1) 130) 0 = cML_ug_r7 := by decide +kernel
private theorem rl_ug_r7 : buildRInf 8 4347 200 1 = rIL_ug_r7 := by decide +kernel
private theorem ug_r7_0 : pluckerChunk 396 130 130 62 526 8 65 cML_ug_r7 rIL_ug_r7 4347 26 630 0 0 = (651609, 7051197) := by decide +kernel
private theorem ug_r7_1 : pluckerChunk 396 130 130 62 526 8 65 cML_ug_r7 rIL_ug_r7 4347 26 604 651609 7051197 = (4654413, 60507645) := by decide +kernel
private theorem ug_r7_2 : pluckerChunk 396 130 130 62 526 8 65 cML_ug_r7 rIL_ug_r7 4347 26 578 4654413 60507645 = (14778829, 224676421) := by decide +kernel
private theorem ug_r7_3 : pluckerChunk 396 130 130 62 526 8 65 cML_ug_r7 rIL_ug_r7 4347 26 552 14778829 224676421 = (33376379, 581593645) := by decide +kernel
private theorem ug_r7_4 : pluckerChunk 396 130 130 62 526 8 65 cML_ug_r7 rIL_ug_r7 4347 26 526 33376379 581593645 = (62375363, 1226950190) := by decide +kernel
private theorem ug_r7_5 : pluckerChunk 396 130 130 62 526 8 65 cML_ug_r7 rIL_ug_r7 4347 26 500 62375363 1226950190 = (96544943, 2256715575) := by decide +kernel
private theorem ug_r7_6 : pluckerChunk 396 130 130 62 526 8 65 cML_ug_r7 rIL_ug_r7 4347 26 474 96544943 2256715575 = (128859258, 3750043315) := by decide +kernel
private theorem ug_r7_7 : pluckerChunk 396 130 130 62 526 8 65 cML_ug_r7 rIL_ug_r7 4347 26 448 128859258 3750043315 = (158799272, 5751742754) := by decide +kernel
private theorem ug_r7_8 : pluckerChunk 396 130 130 62 526 8 65 cML_ug_r7 rIL_ug_r7 4347 26 422 158799272 5751742754 = (185995979, 8223375169) := by decide +kernel
private theorem ug_r7_9 : pluckerChunk 396 130 130 62 526 8 65 cML_ug_r7 rIL_ug_r7 4347 26 396 185995979 8223375169 = (210279639, 11053511361) := by decide +kernel
private theorem ug_r7_10 : pluckerChunk 396 130 130 62 526 8 65 cML_ug_r7 rIL_ug_r7 4347 26 370 210279639 11053511361 = (231624742, 14094387420) := by decide +kernel
private theorem ug_r7_11 : pluckerChunk 396 130 130 62 526 8 65 cML_ug_r7 rIL_ug_r7 4347 26 344 231624742 14094387420 = (250031273, 17193200059) := by decide +kernel
private theorem ug_r7_12 : pluckerChunk 396 130 130 62 526 8 65 cML_ug_r7 rIL_ug_r7 4347 26 318 250031273 17193200059 = (265499232, 20197143534) := by decide +kernel
private theorem ug_r7_13 : pluckerChunk 396 130 130 62 526 8 65 cML_ug_r7 rIL_ug_r7 4347 26 292 265499232 20197143534 = (278028619, 22953412101) := by decide +kernel
private theorem ug_r7_14 : pluckerChunk 396 130 130 62 526 8 65 cML_ug_r7 rIL_ug_r7 4347 26 266 278028619 22953412101 = (287619435, 25309200276) := by decide +kernel
private theorem ug_r7_15 : pluckerChunk 396 130 130 62 526 8 65 cML_ug_r7 rIL_ug_r7 4347 26 240 287619435 25309200276 = (294304108, 27120950337) := by decide +kernel
private theorem ug_r7_16 : pluckerChunk 396 130 130 62 526 8 65 cML_ug_r7 rIL_ug_r7 4347 26 214 294304108 27120950337 = (298338424, 28316473273) := by decide +kernel
private theorem ug_r7_17 : pluckerChunk 396 130 130 62 526 8 65 cML_ug_r7 rIL_ug_r7 4347 26 188 298338424 28316473273 = (300232017, 28926612192) := by decide +kernel
private theorem ug_r7_18 : pluckerChunk 396 130 130 62 526 8 65 cML_ug_r7 rIL_ug_r7 4347 26 162 300232017 28926612192 = (300723079, 29098295398) := by decide +kernel
private theorem ug_r7_19 : pluckerChunk 396 130 130 62 526 8 65 cML_ug_r7 rIL_ug_r7 4347 26 136 300723079 29098295398 = (300735654, 29103052254) := by decide +kernel
private theorem ug_r7_20 : pluckerChunk 396 130 130 62 526 8 65 cML_ug_r7 rIL_ug_r7 4347 26 110 300735654 29103052254 = (300735654, 29103052254) := by decide +kernel
private theorem ug_r7_21 : pluckerChunk 396 130 130 62 526 8 65 cML_ug_r7 rIL_ug_r7 4347 26 84 300735654 29103052254 = (300735654, 29103052254) := by decide +kernel
private theorem ug_r7_22 : pluckerChunk 396 130 130 62 526 8 65 cML_ug_r7 rIL_ug_r7 4347 26 58 300735654 29103052254 = (300735654, 29103052254) := by decide +kernel
private theorem ug_r7_23 : pluckerChunk 396 130 130 62 526 8 65 cML_ug_r7 rIL_ug_r7 4347 26 32 300735654 29103052254 = (300735654, 29103052254) := by decide +kernel
private theorem ug_r7_24 : pluckerChunk 396 130 130 62 526 8 65 cML_ug_r7 rIL_ug_r7 4347 26 6 300735654 29103052254 = (300735654, 29103052254) := by decide +kernel
private theorem ug_r7_25 : pluckerChunk 396 130 130 62 526 8 65 cML_ug_r7 rIL_ug_r7 4347 6 0 300735654 29103052254 = (300735654, 29103052254) := by decide +kernel
private theorem ug_r7 : pluckerUGFast 396 130 130 62 526 8 = (300735654, 29103052254) := by
  apply pluckerUGFast_of_chunk cMF_ug_r7 root_ug_r7 cm_ug_r7 rl_ug_r7
  rw [show 130 + 526 = 26 + 630 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_0]
  rw [show 630 = 26 + 604 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_1]
  rw [show 604 = 26 + 578 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_2]
  rw [show 578 = 26 + 552 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_3]
  rw [show 552 = 26 + 526 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_4]
  rw [show 526 = 26 + 500 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_5]
  rw [show 500 = 26 + 474 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_6]
  rw [show 474 = 26 + 448 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_7]
  rw [show 448 = 26 + 422 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_8]
  rw [show 422 = 26 + 396 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_9]
  rw [show 396 = 26 + 370 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_10]
  rw [show 370 = 26 + 344 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_11]
  rw [show 344 = 26 + 318 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_12]
  rw [show 318 = 26 + 292 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_13]
  rw [show 292 = 26 + 266 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_14]
  rw [show 266 = 26 + 240 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_15]
  rw [show 240 = 26 + 214 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_16]
  rw [show 214 = 26 + 188 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_17]
  rw [show 188 = 26 + 162 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_18]
  rw [show 162 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_19]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_20]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_21]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_22]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_23]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_24]
  exact ug_r7_25
private theorem r7 : rowCheck 2901 3000 1 ⟨292,396,130,130,62,8,306985⟩ = true :=
  rowCheck_of_vals stats_r7 rank_r7 ug_r7 (by decide +kernel)

private theorem stats_r8 : triStatsFast 419 136 136 65 = (1672704, 405414900, 147467144) := by decide +kernel
private theorem rank_r8_0 : triRankChunk 308 136 136 65 70 350 0 = 1187434 := by decide +kernel
private theorem rank_r8_1 : triRankChunk 308 136 136 65 70 280 1187434 = 9389824 := by decide +kernel
private theorem rank_r8_2 : triRankChunk 308 136 136 65 70 210 9389824 = 32433887 := by decide +kernel
private theorem rank_r8_3 : triRankChunk 308 136 136 65 70 140 32433887 = 76874997 := by decide +kernel
private theorem rank_r8_4 : triRankChunk 308 136 136 65 70 70 76874997 = 133454014 := by decide +kernel
private theorem rank_r8_5 : triRankChunk 308 136 136 65 70 0 133454014 = 148731969 := by decide +kernel
private theorem rank_r8 : triRankFastB 308 419 136 136 65 = 148731969 := by
  apply triRankFastB_of_chunk
  rw [show 419 + 1 = 70 + 350 by decide, triRankChunk_add, Nat.zero_add, rank_r8_0]
  rw [show 350 = 70 + 280 by decide, triRankChunk_add, Nat.zero_add, rank_r8_1]
  rw [show 280 = 70 + 210 by decide, triRankChunk_add, Nat.zero_add, rank_r8_2]
  rw [show 210 = 70 + 140 by decide, triRankChunk_add, Nat.zero_add, rank_r8_3]
  rw [show 140 = 70 + 70 by decide, triRankChunk_add, Nat.zero_add, rank_r8_4]
  exact rank_r8_5
private def cML_ug_r8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2277, 2343, 2409, 2475, 2541, 2607, 2672, 2736, 2799, 2861, 2922, 2982, 3041, 3099, 3156, 3212, 3267, 3321, 3374, 3426, 3477, 3527, 3576, 3624, 3671, 3717, 3762, 3806, 3849, 3891, 3932, 3972, 4011, 4049, 4086, 4122, 4157, 4191, 4224, 4256, 4287, 4317, 4346, 4374, 4401, 4427, 4452, 4476, 4499, 4521, 4542, 4562, 4581, 4599, 4616, 4632, 4647, 4661, 4674, 4686, 4697, 4707, 4716, 4724, 4731, 4737, 4742, 4746, 4749, 4751]
private def rIL_ug_r8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354, 4421, 4489, 4557, 4626, 4695]
private theorem cMF_ug_r8 : cFastB 136 136 65 555 136 136 = 4752 := by decide +kernel
private theorem root_ug_r8 : Nat.sqrt 4752 = 68 := by decide +kernel
private theorem cm_ug_r8 : buildCMid 136 136 65 555 (nmin (419 + 1) 136) 0 = cML_ug_r8 := by decide +kernel
private theorem rl_ug_r8 : buildRInf 9 4752 200 1 = rIL_ug_r8 := by decide +kernel
private theorem ug_r8_0 : pluckerChunk 419 136 136 65 555 9 68 cML_ug_r8 rIL_ug_r8 4752 26 665 0 0 = (689647, 8152178) := by decide +kernel
private theorem ug_r8_1 : pluckerChunk 419 136 136 65 555 9 68 cML_ug_r8 rIL_ug_r8 4752 26 639 689647 8152178 = (4934979, 69081468) := by decide +kernel
private theorem ug_r8_2 : pluckerChunk 419 136 136 65 555 9 68 cML_ug_r8 rIL_ug_r8 4752 26 613 4934979 69081468 = (15699749, 254312092) := by decide +kernel
private theorem ug_r8_3 : pluckerChunk 419 136 136 65 555 9 68 cML_ug_r8 rIL_ug_r8 4752 26 587 15699749 254312092 = (35528815, 654354006) := by decide +kernel
private theorem ug_r8_4 : pluckerChunk 419 136 136 65 555 9 68 cML_ug_r8 rIL_ug_r8 4752 26 561 35528815 654354006 = (66548141, 1374632016) := by decide +kernel
private theorem ug_r8_5 : pluckerChunk 419 136 136 65 555 9 68 cML_ug_r8 rIL_ug_r8 4752 26 535 66548141 1374632016 = (106107658, 2525628470) := by decide +kernel
private theorem ug_r8_6 : pluckerChunk 419 136 136 65 555 9 68 cML_ug_r8 rIL_ug_r8 4752 26 509 106107658 2525628470 = (144198816, 4199372472) := by decide +kernel
private theorem ug_r8_7 : pluckerChunk 419 136 136 65 555 9 68 cML_ug_r8 rIL_ug_r8 4752 26 483 144198816 4199372472 = (179827113, 6462274001) := by decide +kernel
private theorem ug_r8_8 : pluckerChunk 419 136 136 65 555 9 68 cML_ug_r8 rIL_ug_r8 4752 26 457 179827113 6462274001 = (212550949, 9300874198) := by decide +kernel
private theorem ug_r8_9 : pluckerChunk 419 136 136 65 555 9 68 cML_ug_r8 rIL_ug_r8 4752 26 431 212550949 9300874198 = (242129354, 12615496772) := by decide +kernel
private theorem ug_r8_10 : pluckerChunk 419 136 136 65 555 9 68 cML_ug_r8 rIL_ug_r8 4752 26 405 242129354 12615496772 = (268496734, 16253746556) := by decide +kernel
private theorem ug_r8_11 : pluckerChunk 419 136 136 65 555 9 68 cML_ug_r8 rIL_ug_r8 4752 26 379 268496734 16253746556 = (291651762, 20048831044) := by decide +kernel
private theorem ug_r8_12 : pluckerChunk 419 136 136 65 555 9 68 cML_ug_r8 rIL_ug_r8 4752 26 353 291651762 20048831044 = (311594438, 23833707932) := by decide +kernel
private theorem ug_r8_13 : pluckerChunk 419 136 136 65 555 9 68 cML_ug_r8 rIL_ug_r8 4752 26 327 311594438 23833707932 = (328324762, 27441334916) := by decide +kernel
private theorem ug_r8_14 : pluckerChunk 419 136 136 65 555 9 68 cML_ug_r8 rIL_ug_r8 4752 26 301 328324762 27441334916 = (341842734, 30704669692) := by decide +kernel
private theorem ug_r8_15 : pluckerChunk 419 136 136 65 555 9 68 cML_ug_r8 rIL_ug_r8 4752 26 275 341842734 30704669692 = (352148435, 33456692798) := by decide +kernel
private theorem ug_r8_16 : pluckerChunk 419 136 136 65 555 9 68 cML_ug_r8 rIL_ug_r8 4752 26 249 352148435 33456692798 = (359296532, 35547094714) := by decide +kernel
private theorem ug_r8_17 : pluckerChunk 419 136 136 65 555 9 68 cML_ug_r8 rIL_ug_r8 4752 26 223 359296532 35547094714 = (363599519, 36914699728) := by decide +kernel
private theorem ug_r8_18 : pluckerChunk 419 136 136 65 555 9 68 cML_ug_r8 rIL_ug_r8 4752 26 197 363599519 36914699728 = (365619823, 37609463062) := by decide +kernel
private theorem ug_r8_19 : pluckerChunk 419 136 136 65 555 9 68 cML_ug_r8 rIL_ug_r8 4752 26 171 365619823 37609463062 = (366148364, 37805880421) := by decide +kernel
private theorem ug_r8_20 : pluckerChunk 419 136 136 65 555 9 68 cML_ug_r8 rIL_ug_r8 4752 26 145 366148364 37805880421 = (366162754, 37811644819) := by decide +kernel
private theorem ug_r8_21 : pluckerChunk 419 136 136 65 555 9 68 cML_ug_r8 rIL_ug_r8 4752 26 119 366162754 37811644819 = (366162754, 37811644819) := by decide +kernel
private theorem ug_r8_22 : pluckerChunk 419 136 136 65 555 9 68 cML_ug_r8 rIL_ug_r8 4752 26 93 366162754 37811644819 = (366162754, 37811644819) := by decide +kernel
private theorem ug_r8_23 : pluckerChunk 419 136 136 65 555 9 68 cML_ug_r8 rIL_ug_r8 4752 26 67 366162754 37811644819 = (366162754, 37811644819) := by decide +kernel
private theorem ug_r8_24 : pluckerChunk 419 136 136 65 555 9 68 cML_ug_r8 rIL_ug_r8 4752 26 41 366162754 37811644819 = (366162754, 37811644819) := by decide +kernel
private theorem ug_r8_25 : pluckerChunk 419 136 136 65 555 9 68 cML_ug_r8 rIL_ug_r8 4752 26 15 366162754 37811644819 = (366162754, 37811644819) := by decide +kernel
private theorem ug_r8_26 : pluckerChunk 419 136 136 65 555 9 68 cML_ug_r8 rIL_ug_r8 4752 15 0 366162754 37811644819 = (366162754, 37811644819) := by decide +kernel
private theorem ug_r8 : pluckerUGFast 419 136 136 65 555 9 = (366162754, 37811644819) := by
  apply pluckerUGFast_of_chunk cMF_ug_r8 root_ug_r8 cm_ug_r8 rl_ug_r8
  rw [show 136 + 555 = 26 + 665 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_0]
  rw [show 665 = 26 + 639 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_1]
  rw [show 639 = 26 + 613 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_2]
  rw [show 613 = 26 + 587 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_3]
  rw [show 587 = 26 + 561 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_4]
  rw [show 561 = 26 + 535 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_5]
  rw [show 535 = 26 + 509 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_6]
  rw [show 509 = 26 + 483 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_7]
  rw [show 483 = 26 + 457 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_8]
  rw [show 457 = 26 + 431 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_9]
  rw [show 431 = 26 + 405 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_10]
  rw [show 405 = 26 + 379 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_11]
  rw [show 379 = 26 + 353 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_12]
  rw [show 353 = 26 + 327 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_13]
  rw [show 327 = 26 + 301 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_14]
  rw [show 301 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_15]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_16]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_17]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_18]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_19]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_20]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_21]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_22]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_23]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_24]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_25]
  exact ug_r8_26
private theorem r8 : rowCheck 2901 3000 1 ⟨308,419,136,136,65,9,335646⟩ = true :=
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
private theorem r9 : rowCheck 2901 3000 1 ⟨293,398,130,130,62,3,1594⟩ = true :=
  rowCheck_of_vals stats_r9 rank_r9 ug_r9 (by decide +kernel)

private theorem stats_r10 : triStatsFast 82 26 26 13 = (13720, 648515, 229320) := by decide +kernel
private theorem rank_r10_0 : triRankChunk 60 26 26 13 70 13 0 = 216983 := by decide +kernel
private theorem rank_r10_1 : triRankChunk 60 26 26 13 13 0 216983 = 240188 := by decide +kernel
private theorem rank_r10 : triRankFastB 60 82 26 26 13 = 240188 := by
  apply triRankFastB_of_chunk
  rw [show 82 + 1 = 70 + 13 by decide, triRankChunk_add, Nat.zero_add, rank_r10_0]
  exact rank_r10_1
private def cML_ug_r10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 118, 130, 141, 151, 160, 168, 175, 181, 186, 190, 193, 195]
private def rIL_ug_r10 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193]
private theorem cMF_ug_r10 : cFastB 26 26 13 108 26 26 = 196 := by decide +kernel
private theorem root_ug_r10 : Nat.sqrt 196 = 14 := by decide +kernel
private theorem cm_ug_r10 : buildCMid 26 26 13 108 (nmin (82 + 1) 26) 0 = cML_ug_r10 := by decide +kernel
private theorem rl_ug_r10 : buildRInf 1 196 200 1 = rIL_ug_r10 := by decide +kernel
private theorem ug_r10_0 : pluckerChunk 82 26 26 13 108 1 14 cML_ug_r10 rIL_ug_r10 196 26 108 0 0 = (120806, 465576) := by decide +kernel
private theorem ug_r10_1 : pluckerChunk 82 26 26 13 108 1 14 cML_ug_r10 rIL_ug_r10 196 26 82 120806 465576 = (409767, 4121773) := by decide +kernel
private theorem ug_r10_2 : pluckerChunk 82 26 26 13 108 1 14 cML_ug_r10 rIL_ug_r10 196 26 56 409767 4121773 = (573229, 10012749) := by decide +kernel
private theorem ug_r10_3 : pluckerChunk 82 26 26 13 108 1 14 cML_ug_r10 rIL_ug_r10 196 26 30 573229 10012749 = (612830, 12315450) := by decide +kernel
private theorem ug_r10_4 : pluckerChunk 82 26 26 13 108 1 14 cML_ug_r10 rIL_ug_r10 196 26 4 612830 12315450 = (612853, 12317286) := by decide +kernel
private theorem ug_r10_5 : pluckerChunk 82 26 26 13 108 1 14 cML_ug_r10 rIL_ug_r10 196 4 0 612853 12317286 = (612853, 12317286) := by decide +kernel
private theorem ug_r10 : pluckerUGFast 82 26 26 13 108 1 = (612853, 12317286) := by
  apply pluckerUGFast_of_chunk cMF_ug_r10 root_ug_r10 cm_ug_r10 rl_ug_r10
  rw [show 26 + 108 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_0]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_1]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_2]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_3]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_4]
  exact ug_r10_5
private theorem r10 : rowCheck 2901 3000 2 ⟨60,82,26,26,13,1,64⟩ = true :=
  rowCheck_of_vals stats_r10 rank_r10 ug_r10 (by decide +kernel)

private theorem stats_w12_stage0 : triStatsFast 203 65 65 29 = (190365, 22310630, 7966565) := by decide +kernel
private theorem rank_w12_stage0_0 : triRankChunk 149 65 65 29 70 134 0 = 555908 := by decide +kernel
private theorem rank_w12_stage0_1 : triRankChunk 149 65 65 29 70 64 555908 = 4574925 := by decide +kernel
private theorem rank_w12_stage0_2 : triRankChunk 149 65 65 29 64 0 4574925 = 8220065 := by decide +kernel
private theorem rank_w12_stage0 : triRankFastB 149 203 65 65 29 = 8220065 := by
  apply triRankFastB_of_chunk
  rw [show 203 + 1 = 70 + 134 by decide, triRankChunk_add, Nat.zero_add, rank_w12_stage0_0]
  rw [show 134 = 70 + 64 by decide, triRankChunk_add, Nat.zero_add, rank_w12_stage0_1]
  exact rank_w12_stage0_2
private def cML_ug_w12_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 704, 732, 759, 785, 810, 834, 857, 879, 900, 920, 939, 957, 974, 990, 1005, 1019, 1032, 1044, 1055, 1065, 1074, 1082, 1089, 1095, 1100, 1104, 1107, 1109]
private def rIL_ug_w12_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083]
private theorem cMF_ug_w12_stage0 : cFastB 65 65 29 268 65 65 = 1110 := by decide +kernel
private theorem root_ug_w12_stage0 : Nat.sqrt 1110 = 33 := by decide +kernel
private theorem cm_ug_w12_stage0 : buildCMid 65 65 29 268 (nmin (203 + 1) 65) 0 = cML_ug_w12_stage0 := by decide +kernel
private theorem rl_ug_w12_stage0 : buildRInf 61 1110 200 1 = rIL_ug_w12_stage0 := by decide +kernel
private theorem ug_w12_stage0_0 : pluckerChunk 203 65 65 29 268 61 33 cML_ug_w12_stage0 rIL_ug_w12_stage0 1110 26 307 0 0 = (226275, 14444310) := by decide +kernel
private theorem ug_w12_stage0_1 : pluckerChunk 203 65 65 29 268 61 33 cML_ug_w12_stage0 rIL_ug_w12_stage0 1110 26 281 226275 14444310 = (1517175, 100229028) := by decide +kernel
private theorem ug_w12_stage0_2 : pluckerChunk 203 65 65 29 268 61 33 cML_ug_w12_stage0 rIL_ug_w12_stage0 1110 26 255 1517175 100229028 = (4153740, 290989905) := by decide +kernel
private theorem ug_w12_stage0_3 : pluckerChunk 203 65 65 29 268 61 33 cML_ug_w12_stage0 rIL_ug_w12_stage0 1110 26 229 4153740 290989905 = (6365716, 500716890) := by decide +kernel
private theorem ug_w12_stage0_4 : pluckerChunk 203 65 65 29 268 61 33 cML_ug_w12_stage0 rIL_ug_w12_stage0 1110 26 203 6365716 500716890 = (7827332, 677270527) := by decide +kernel
private theorem ug_w12_stage0_5 : pluckerChunk 203 65 65 29 268 61 33 cML_ug_w12_stage0 rIL_ug_w12_stage0 1110 26 177 7827332 677270527 = (8540989, 781972573) := by decide +kernel
private theorem ug_w12_stage0_6 : pluckerChunk 203 65 65 29 268 61 33 cML_ug_w12_stage0 rIL_ug_w12_stage0 1110 26 151 8540989 781972573 = (8659453, 802314291) := by decide +kernel
private theorem ug_w12_stage0_7 : pluckerChunk 203 65 65 29 268 61 33 cML_ug_w12_stage0 rIL_ug_w12_stage0 1110 26 125 8659453 802314291 = (8659453, 802314291) := by decide +kernel
private theorem ug_w12_stage0_8 : pluckerChunk 203 65 65 29 268 61 33 cML_ug_w12_stage0 rIL_ug_w12_stage0 1110 26 99 8659453 802314291 = (8659453, 802314291) := by decide +kernel
private theorem ug_w12_stage0_9 : pluckerChunk 203 65 65 29 268 61 33 cML_ug_w12_stage0 rIL_ug_w12_stage0 1110 26 73 8659453 802314291 = (8659453, 802314291) := by decide +kernel
private theorem ug_w12_stage0_10 : pluckerChunk 203 65 65 29 268 61 33 cML_ug_w12_stage0 rIL_ug_w12_stage0 1110 26 47 8659453 802314291 = (8659453, 802314291) := by decide +kernel
private theorem ug_w12_stage0_11 : pluckerChunk 203 65 65 29 268 61 33 cML_ug_w12_stage0 rIL_ug_w12_stage0 1110 26 21 8659453 802314291 = (8659453, 802314291) := by decide +kernel
private theorem ug_w12_stage0_12 : pluckerChunk 203 65 65 29 268 61 33 cML_ug_w12_stage0 rIL_ug_w12_stage0 1110 21 0 8659453 802314291 = (8659453, 802314291) := by decide +kernel
private theorem ug_w12_stage0 : pluckerUGFast 203 65 65 29 268 61 = (8659453, 802314291) := by
  apply pluckerUGFast_of_chunk cMF_ug_w12_stage0 root_ug_w12_stage0 cm_ug_w12_stage0 rl_ug_w12_stage0
  rw [show 65 + 268 = 26 + 307 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage0_0]
  rw [show 307 = 26 + 281 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage0_1]
  rw [show 281 = 26 + 255 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage0_2]
  rw [show 255 = 26 + 229 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage0_3]
  rw [show 229 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage0_4]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage0_5]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage0_6]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage0_7]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage0_8]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage0_9]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage0_10]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage0_11]
  exact ug_w12_stage0_12
private def cML_other_w12_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 704, 732, 759, 785, 810, 834, 857, 879, 900, 920, 939, 957, 974, 990, 1005, 1019, 1032, 1044, 1055, 1065, 1074, 1082, 1089, 1095, 1100, 1104, 1107, 1109]
private def rIL_other_w12_stage0 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092]
private theorem cMF_other_w12_stage0 : cFastB 65 65 29 268 65 65 = 1110 := by decide +kernel
private theorem root_other_w12_stage0 : Nat.sqrt 1110 = 33 := by decide +kernel
private theorem cm_other_w12_stage0 : buildCMid 65 65 29 268 (nmin (203 + 1) 65) 0 = cML_other_w12_stage0 := by decide +kernel
private theorem rl_other_w12_stage0 : buildRInf 4 1110 200 1 = rIL_other_w12_stage0 := by decide +kernel
private theorem other_w12_stage0_0 : pluckerChunk 203 65 65 29 268 4 33 cML_other_w12_stage0 rIL_other_w12_stage0 1110 26 307 0 0 = (324828, 2218152) := by decide +kernel
private theorem other_w12_stage0_1 : pluckerChunk 203 65 65 29 268 4 33 cML_other_w12_stage0 rIL_other_w12_stage0 1110 26 281 324828 2218152 = (2244096, 20270283) := by decide +kernel
private theorem other_w12_stage0_2 : pluckerChunk 203 65 65 29 268 4 33 cML_other_w12_stage0 rIL_other_w12_stage0 1110 26 255 2244096 20270283 = (6415894, 77171976) := by decide +kernel
private theorem other_w12_stage0_3 : pluckerChunk 203 65 65 29 268 4 33 cML_other_w12_stage0 rIL_other_w12_stage0 1110 26 229 6415894 77171976 = (10535955, 194779432) := by decide +kernel
private theorem other_w12_stage0_4 : pluckerChunk 203 65 65 29 268 4 33 cML_other_w12_stage0 rIL_other_w12_stage0 1110 26 203 10535955 194779432 = (13969725, 373100331) := by decide +kernel
private theorem other_w12_stage0_5 : pluckerChunk 203 65 65 29 268 4 33 cML_other_w12_stage0 rIL_other_w12_stage0 1110 26 177 13969725 373100331 = (16654901, 581690544) := by decide +kernel
private theorem other_w12_stage0_6 : pluckerChunk 203 65 65 29 268 4 33 cML_other_w12_stage0 rIL_other_w12_stage0 1110 26 151 16654901 581690544 = (18589717, 781713809) := by decide +kernel
private theorem other_w12_stage0_7 : pluckerChunk 203 65 65 29 268 4 33 cML_other_w12_stage0 rIL_other_w12_stage0 1110 26 125 18589717 781713809 = (19774568, 934207870) := by decide +kernel
private theorem other_w12_stage0_8 : pluckerChunk 203 65 65 29 268 4 33 cML_other_w12_stage0 rIL_other_w12_stage0 1110 26 99 19774568 934207870 = (20266098, 1009518935) := by decide +kernel
private theorem other_w12_stage0_9 : pluckerChunk 203 65 65 29 268 4 33 cML_other_w12_stage0 rIL_other_w12_stage0 1110 26 73 20266098 1009518935 = (20333018, 1021319089) := by decide +kernel
private theorem other_w12_stage0_10 : pluckerChunk 203 65 65 29 268 4 33 cML_other_w12_stage0 rIL_other_w12_stage0 1110 26 47 20333018 1021319089 = (20333018, 1021319089) := by decide +kernel
private theorem other_w12_stage0_11 : pluckerChunk 203 65 65 29 268 4 33 cML_other_w12_stage0 rIL_other_w12_stage0 1110 26 21 20333018 1021319089 = (20333018, 1021319089) := by decide +kernel
private theorem other_w12_stage0_12 : pluckerChunk 203 65 65 29 268 4 33 cML_other_w12_stage0 rIL_other_w12_stage0 1110 21 0 20333018 1021319089 = (20333018, 1021319089) := by decide +kernel
private theorem other_w12_stage0 : pluckerUGFast 203 65 65 29 268 4 = (20333018, 1021319089) := by
  apply pluckerUGFast_of_chunk cMF_other_w12_stage0 root_other_w12_stage0 cm_other_w12_stage0 rl_other_w12_stage0
  rw [show 65 + 268 = 26 + 307 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage0_0]
  rw [show 307 = 26 + 281 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage0_1]
  rw [show 281 = 26 + 255 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage0_2]
  rw [show 255 = 26 + 229 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage0_3]
  rw [show 229 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage0_4]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage0_5]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage0_6]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage0_7]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage0_8]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage0_9]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage0_10]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage0_11]
  exact other_w12_stage0_12
theorem w12_stage0 : skewCheck 2901 3000 25000 4 ⟨149,203,65,65,29,61,123⟩ = true :=
  skewCheck_of_vals stats_w12_stage0 rank_w12_stage0 other_w12_stage0 ug_w12_stage0 (by decide +kernel)

private theorem stats_w12_stage1 : triStatsFast 187 58 58 28 = (142941, 15370203, 5366073) := by decide +kernel
private theorem rank_w12_stage1_0 : triRankChunk 137 58 58 28 70 118 0 = 470360 := by decide +kernel
private theorem rank_w12_stage1_1 : triRankChunk 137 58 58 28 70 48 470360 = 3917995 := by decide +kernel
private theorem rank_w12_stage1_2 : triRankChunk 137 58 58 28 48 0 3917995 = 5695524 := by decide +kernel
private theorem rank_w12_stage1 : triRankFastB 137 187 58 58 28 = 5695524 := by
  apply triRankFastB_of_chunk
  rw [show 187 + 1 = 70 + 118 by decide, triRankChunk_add, Nat.zero_add, rank_w12_stage1_0]
  rw [show 118 = 70 + 48 by decide, triRankChunk_add, Nat.zero_add, rank_w12_stage1_1]
  exact rank_w12_stage1_2
private def cML_ug_w12_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 521, 548, 574, 599, 623, 646, 668, 689, 709, 728, 746, 763, 779, 794, 808, 821, 833, 844, 854, 863, 871, 878, 884, 889, 893, 896, 898]
private def rIL_ug_w12_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867]
private theorem cMF_ug_w12_stage1 : cFastB 58 58 28 245 58 58 = 899 := by decide +kernel
private theorem root_ug_w12_stage1 : Nat.sqrt 899 = 29 := by decide +kernel
private theorem cm_ug_w12_stage1 : buildCMid 58 58 28 245 (nmin (187 + 1) 58) 0 = cML_ug_w12_stage1 := by decide +kernel
private theorem rl_ug_w12_stage1 : buildRInf 40 899 200 1 = rIL_ug_w12_stage1 := by decide +kernel
private theorem ug_w12_stage1_0 : pluckerChunk 187 58 58 28 245 40 29 cML_ug_w12_stage1 rIL_ug_w12_stage1 899 26 277 0 0 = (234920, 10062660) := by decide +kernel
private theorem ug_w12_stage1_1 : pluckerChunk 187 58 58 28 245 40 29 cML_ug_w12_stage1 rIL_ug_w12_stage1 899 26 251 234920 10062660 = (1580940, 71235843) := by decide +kernel
private theorem ug_w12_stage1_2 : pluckerChunk 187 58 58 28 245 40 29 cML_ug_w12_stage1 rIL_ug_w12_stage1 899 26 225 1580940 71235843 = (3962611, 201527256) := by decide +kernel
private theorem ug_w12_stage1_3 : pluckerChunk 187 58 58 28 245 40 29 cML_ug_w12_stage1 rIL_ug_w12_stage1 899 26 199 3962611 201527256 = (5810990, 348907606) := by decide +kernel
private theorem ug_w12_stage1_4 : pluckerChunk 187 58 58 28 245 40 29 cML_ug_w12_stage1 rIL_ug_w12_stage1 899 26 173 5810990 348907606 = (7051645, 479974724) := by decide +kernel
private theorem ug_w12_stage1_5 : pluckerChunk 187 58 58 28 245 40 29 cML_ug_w12_stage1 rIL_ug_w12_stage1 899 26 147 7051645 479974724 = (7684986, 563177838) := by decide +kernel
private theorem ug_w12_stage1_6 : pluckerChunk 187 58 58 28 245 40 29 cML_ug_w12_stage1 rIL_ug_w12_stage1 899 26 121 7684986 563177838 = (7803572, 581653716) := by decide +kernel
private theorem ug_w12_stage1_7 : pluckerChunk 187 58 58 28 245 40 29 cML_ug_w12_stage1 rIL_ug_w12_stage1 899 26 95 7803572 581653716 = (7803572, 581653716) := by decide +kernel
private theorem ug_w12_stage1_8 : pluckerChunk 187 58 58 28 245 40 29 cML_ug_w12_stage1 rIL_ug_w12_stage1 899 26 69 7803572 581653716 = (7803572, 581653716) := by decide +kernel
private theorem ug_w12_stage1_9 : pluckerChunk 187 58 58 28 245 40 29 cML_ug_w12_stage1 rIL_ug_w12_stage1 899 26 43 7803572 581653716 = (7803572, 581653716) := by decide +kernel
private theorem ug_w12_stage1_10 : pluckerChunk 187 58 58 28 245 40 29 cML_ug_w12_stage1 rIL_ug_w12_stage1 899 26 17 7803572 581653716 = (7803572, 581653716) := by decide +kernel
private theorem ug_w12_stage1_11 : pluckerChunk 187 58 58 28 245 40 29 cML_ug_w12_stage1 rIL_ug_w12_stage1 899 17 0 7803572 581653716 = (7803572, 581653716) := by decide +kernel
private theorem ug_w12_stage1 : pluckerUGFast 187 58 58 28 245 40 = (7803572, 581653716) := by
  apply pluckerUGFast_of_chunk cMF_ug_w12_stage1 root_ug_w12_stage1 cm_ug_w12_stage1 rl_ug_w12_stage1
  rw [show 58 + 245 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage1_0]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage1_1]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage1_2]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage1_3]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage1_4]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage1_5]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage1_6]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage1_7]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage1_8]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage1_9]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage1_10]
  exact ug_w12_stage1_11
private def cML_other_w12_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 521, 548, 574, 599, 623, 646, 668, 689, 709, 728, 746, 763, 779, 794, 808, 821, 833, 844, 854, 863, 871, 878, 884, 889, 893, 896, 898]
private def rIL_other_w12_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884]
private theorem cMF_other_w12_stage1 : cFastB 58 58 28 245 58 58 = 899 := by decide +kernel
private theorem root_other_w12_stage1 : Nat.sqrt 899 = 29 := by decide +kernel
private theorem cm_other_w12_stage1 : buildCMid 58 58 28 245 (nmin (187 + 1) 58) 0 = cML_other_w12_stage1 := by decide +kernel
private theorem rl_other_w12_stage1 : buildRInf 8 899 200 1 = rIL_other_w12_stage1 := by decide +kernel
private theorem other_w12_stage1_0 : pluckerChunk 187 58 58 28 245 8 29 cML_other_w12_stage1 rIL_other_w12_stage1 899 26 277 0 0 = (290248, 3143524) := by decide +kernel
private theorem other_w12_stage1_1 : pluckerChunk 187 58 58 28 245 8 29 cML_other_w12_stage1 rIL_other_w12_stage1 899 26 251 290248 3143524 = (1989036, 25938627) := by decide +kernel
private theorem other_w12_stage1_2 : pluckerChunk 187 58 58 28 245 8 29 cML_other_w12_stage1 rIL_other_w12_stage1 899 26 225 1989036 25938627 = (5151282, 90790151) := by decide +kernel
private theorem other_w12_stage1_3 : pluckerChunk 187 58 58 28 245 8 29 cML_other_w12_stage1 rIL_other_w12_stage1 899 26 199 5151282 90790151 = (7875587, 205331550) := by decide +kernel
private theorem other_w12_stage1_4 : pluckerChunk 187 58 58 28 245 8 29 cML_other_w12_stage1 rIL_other_w12_stage1 899 26 173 7875587 205331550 = (9995666, 348920684) := by decide +kernel
private theorem other_w12_stage1_5 : pluckerChunk 187 58 58 28 245 8 29 cML_other_w12_stage1 rIL_other_w12_stage1 899 26 147 9995666 348920684 = (11508021, 490324986) := by decide +kernel
private theorem other_w12_stage1_6 : pluckerChunk 187 58 58 28 245 8 29 cML_other_w12_stage1 rIL_other_w12_stage1 899 26 121 11508021 490324986 = (12412657, 597943467) := by decide +kernel
private theorem other_w12_stage1_7 : pluckerChunk 187 58 58 28 245 8 29 cML_other_w12_stage1 rIL_other_w12_stage1 899 26 95 12412657 597943467 = (12746449, 645836636) := by decide +kernel
private theorem other_w12_stage1_8 : pluckerChunk 187 58 58 28 245 8 29 cML_other_w12_stage1 rIL_other_w12_stage1 899 26 69 12746449 645836636 = (12772696, 650199088) := by decide +kernel
private theorem other_w12_stage1_9 : pluckerChunk 187 58 58 28 245 8 29 cML_other_w12_stage1 rIL_other_w12_stage1 899 26 43 12772696 650199088 = (12772696, 650199088) := by decide +kernel
private theorem other_w12_stage1_10 : pluckerChunk 187 58 58 28 245 8 29 cML_other_w12_stage1 rIL_other_w12_stage1 899 26 17 12772696 650199088 = (12772696, 650199088) := by decide +kernel
private theorem other_w12_stage1_11 : pluckerChunk 187 58 58 28 245 8 29 cML_other_w12_stage1 rIL_other_w12_stage1 899 17 0 12772696 650199088 = (12772696, 650199088) := by decide +kernel
private theorem other_w12_stage1 : pluckerUGFast 187 58 58 28 245 8 = (12772696, 650199088) := by
  apply pluckerUGFast_of_chunk cMF_other_w12_stage1 root_other_w12_stage1 cm_other_w12_stage1 rl_other_w12_stage1
  rw [show 58 + 245 = 26 + 277 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage1_0]
  rw [show 277 = 26 + 251 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage1_1]
  rw [show 251 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage1_2]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage1_3]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage1_4]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage1_5]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage1_6]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage1_7]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage1_8]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage1_9]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage1_10]
  exact other_w12_stage1_11
theorem w12_stage1 : skewCheck 2901 3000 25000 8 ⟨137,187,58,58,28,40,122⟩ = true :=
  skewCheck_of_vals stats_w12_stage1 rank_w12_stage1 other_w12_stage1 ug_w12_stage1 (by decide +kernel)

private theorem stats_w12_stage2 : triStatsFast 181 57 57 25 = (131703, 13732862, 4824781) := by decide +kernel
private theorem rank_w12_stage2_0 : triRankChunk 133 57 57 25 70 112 0 = 481484 := by decide +kernel
private theorem rank_w12_stage2_1 : triRankChunk 133 57 57 25 70 42 481484 = 3842538 := by decide +kernel
private theorem rank_w12_stage2_2 : triRankChunk 133 57 57 25 42 0 3842538 = 5103095 := by decide +kernel
private theorem rank_w12_stage2 : triRankFastB 133 181 57 57 25 = 5103095 := by
  apply triRankFastB_of_chunk
  rw [show 181 + 1 = 70 + 112 by decide, triRankChunk_add, Nat.zero_add, rank_w12_stage2_0]
  rw [show 112 = 70 + 42 by decide, triRankChunk_add, Nat.zero_add, rank_w12_stage2_1]
  exact rank_w12_stage2_2
private def cML_ug_w12_stage2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 558, 582, 605, 627, 648, 668, 687, 705, 722, 738, 753, 767, 780, 792, 803, 813, 822, 830, 837, 843, 848, 852, 855, 857]
private def rIL_ug_w12_stage2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 767, 814]
private theorem cMF_ug_w12_stage2 : cFastB 57 57 25 238 57 57 = 858 := by decide +kernel
private theorem root_ug_w12_stage2 : Nat.sqrt 858 = 29 := by decide +kernel
private theorem cm_ug_w12_stage2 : buildCMid 57 57 25 238 (nmin (181 + 1) 57) 0 = cML_ug_w12_stage2 := by decide +kernel
private theorem rl_ug_w12_stage2 : buildRInf 30 858 200 1 = rIL_ug_w12_stage2 := by decide +kernel
private theorem ug_w12_stage2_0 : pluckerChunk 181 57 57 25 238 30 29 cML_ug_w12_stage2 rIL_ug_w12_stage2 858 26 269 0 0 = (241836, 7940400) := by decide +kernel
private theorem ug_w12_stage2_1 : pluckerChunk 181 57 57 25 238 30 29 cML_ug_w12_stage2 rIL_ug_w12_stage2 858 26 243 241836 7940400 = (1631952, 57210315) := by decide +kernel
private theorem ug_w12_stage2_2 : pluckerChunk 181 57 57 25 238 30 29 cML_ug_w12_stage2 rIL_ug_w12_stage2 858 26 217 1631952 57210315 = (4003899, 165031118) := by decide +kernel
private theorem ug_w12_stage2_3 : pluckerChunk 181 57 57 25 238 30 29 cML_ug_w12_stage2 rIL_ug_w12_stage2 858 26 191 4003899 165031118 = (5845375, 295357717) := by decide +kernel
private theorem ug_w12_stage2_4 : pluckerChunk 181 57 57 25 238 30 29 cML_ug_w12_stage2 rIL_ug_w12_stage2 858 26 165 5845375 295357717 = (7106843, 417329632) := by decide +kernel
private theorem ug_w12_stage2_5 : pluckerChunk 181 57 57 25 238 30 29 cML_ug_w12_stage2 rIL_ug_w12_stage2 858 26 139 7106843 417329632 = (7788342, 500789749) := by decide +kernel
private theorem ug_w12_stage2_6 : pluckerChunk 181 57 57 25 238 30 29 cML_ug_w12_stage2 rIL_ug_w12_stage2 858 26 113 7788342 500789749 = (7947475, 524215790) := by decide +kernel
private theorem ug_w12_stage2_7 : pluckerChunk 181 57 57 25 238 30 29 cML_ug_w12_stage2 rIL_ug_w12_stage2 858 26 87 7947475 524215790 = (7947654, 524247245) := by decide +kernel
private theorem ug_w12_stage2_8 : pluckerChunk 181 57 57 25 238 30 29 cML_ug_w12_stage2 rIL_ug_w12_stage2 858 26 61 7947654 524247245 = (7947654, 524247245) := by decide +kernel
private theorem ug_w12_stage2_9 : pluckerChunk 181 57 57 25 238 30 29 cML_ug_w12_stage2 rIL_ug_w12_stage2 858 26 35 7947654 524247245 = (7947654, 524247245) := by decide +kernel
private theorem ug_w12_stage2_10 : pluckerChunk 181 57 57 25 238 30 29 cML_ug_w12_stage2 rIL_ug_w12_stage2 858 26 9 7947654 524247245 = (7947654, 524247245) := by decide +kernel
private theorem ug_w12_stage2_11 : pluckerChunk 181 57 57 25 238 30 29 cML_ug_w12_stage2 rIL_ug_w12_stage2 858 9 0 7947654 524247245 = (7947654, 524247245) := by decide +kernel
private theorem ug_w12_stage2 : pluckerUGFast 181 57 57 25 238 30 = (7947654, 524247245) := by
  apply pluckerUGFast_of_chunk cMF_ug_w12_stage2 root_ug_w12_stage2 cm_ug_w12_stage2 rl_ug_w12_stage2
  rw [show 57 + 238 = 26 + 269 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage2_0]
  rw [show 269 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage2_1]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage2_2]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage2_3]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage2_4]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage2_5]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage2_6]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage2_7]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage2_8]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage2_9]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage2_10]
  exact ug_w12_stage2_11
private def cML_other_w12_stage2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 533, 558, 582, 605, 627, 648, 668, 687, 705, 722, 738, 753, 767, 780, 792, 803, 813, 822, 830, 837, 843, 848, 852, 855, 857]
private def rIL_other_w12_stage2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855]
private theorem cMF_other_w12_stage2 : cFastB 57 57 25 238 57 57 = 858 := by decide +kernel
private theorem root_other_w12_stage2 : Nat.sqrt 858 = 29 := by decide +kernel
private theorem cm_other_w12_stage2 : buildCMid 57 57 25 238 (nmin (181 + 1) 57) 0 = cML_other_w12_stage2 := by decide +kernel
private theorem rl_other_w12_stage2 : buildRInf 12 858 200 1 = rIL_other_w12_stage2 := by decide +kernel
private theorem other_w12_stage2_0 : pluckerChunk 181 57 57 25 238 12 29 cML_other_w12_stage2 rIL_other_w12_stage2 858 26 269 0 0 = (272958, 4048386) := by decide +kernel
private theorem other_w12_stage2_1 : pluckerChunk 181 57 57 25 238 12 29 cML_other_w12_stage2 rIL_other_w12_stage2 858 26 243 272958 4048386 = (1861506, 31730631) := by decide +kernel
private theorem other_w12_stage2_2 : pluckerChunk 181 57 57 25 238 12 29 cML_other_w12_stage2 rIL_other_w12_stage2 858 26 217 1861506 31730631 = (4660222, 104573378) := by decide +kernel
private theorem other_w12_stage2_3 : pluckerChunk 181 57 57 25 238 12 29 cML_other_w12_stage2 rIL_other_w12_stage2 858 26 191 4660222 104573378 = (6966797, 219357929) := by decide +kernel
private theorem other_w12_stage2_4 : pluckerChunk 181 57 57 25 238 12 29 cML_other_w12_stage2 rIL_other_w12_stage2 858 26 165 6966797 219357929 = (8693509, 349967460) := by decide +kernel
private theorem other_w12_stage2_5 : pluckerChunk 181 57 57 25 238 12 29 cML_other_w12_stage2 rIL_other_w12_stage2 858 26 139 8693509 349967460 = (9840213, 466254579) := by decide +kernel
private theorem other_w12_stage2_6 : pluckerChunk 181 57 57 25 238 12 29 cML_other_w12_stage2 rIL_other_w12_stage2 858 26 113 9840213 466254579 = (10408694, 538298927) := by decide +kernel
private theorem other_w12_stage2_7 : pluckerChunk 181 57 57 25 238 12 29 cML_other_w12_stage2 rIL_other_w12_stage2 858 26 87 10408694 538298927 = (10517712, 554720151) := by decide +kernel
private theorem other_w12_stage2_8 : pluckerChunk 181 57 57 25 238 12 29 cML_other_w12_stage2 rIL_other_w12_stage2 858 26 61 10517712 554720151 = (10517754, 554727623) := by decide +kernel
private theorem other_w12_stage2_9 : pluckerChunk 181 57 57 25 238 12 29 cML_other_w12_stage2 rIL_other_w12_stage2 858 26 35 10517754 554727623 = (10517754, 554727623) := by decide +kernel
private theorem other_w12_stage2_10 : pluckerChunk 181 57 57 25 238 12 29 cML_other_w12_stage2 rIL_other_w12_stage2 858 26 9 10517754 554727623 = (10517754, 554727623) := by decide +kernel
private theorem other_w12_stage2_11 : pluckerChunk 181 57 57 25 238 12 29 cML_other_w12_stage2 rIL_other_w12_stage2 858 9 0 10517754 554727623 = (10517754, 554727623) := by decide +kernel
private theorem other_w12_stage2 : pluckerUGFast 181 57 57 25 238 12 = (10517754, 554727623) := by
  apply pluckerUGFast_of_chunk cMF_other_w12_stage2 root_other_w12_stage2 cm_other_w12_stage2 rl_other_w12_stage2
  rw [show 57 + 238 = 26 + 269 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage2_0]
  rw [show 269 = 26 + 243 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage2_1]
  rw [show 243 = 26 + 217 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage2_2]
  rw [show 217 = 26 + 191 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage2_3]
  rw [show 191 = 26 + 165 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage2_4]
  rw [show 165 = 26 + 139 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage2_5]
  rw [show 139 = 26 + 113 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage2_6]
  rw [show 113 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage2_7]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage2_8]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage2_9]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage2_10]
  exact other_w12_stage2_11
theorem w12_stage2 : skewCheck 2901 3000 25000 12 ⟨133,181,57,57,25,30,123⟩ = true :=
  skewCheck_of_vals stats_w12_stage2 rank_w12_stage2 other_w12_stage2 ug_w12_stage2 (by decide +kernel)

private theorem stats_w12_stage3 : triStatsFast 163 51 51 25 = (97227, 9122607, 3207438) := by decide +kernel
private theorem rank_w12_stage3_0 : triRankChunk 120 51 51 25 70 94 0 = 444612 := by decide +kernel
private theorem rank_w12_stage3_1 : triRankChunk 120 51 51 25 70 24 444612 = 3146571 := by decide +kernel
private theorem rank_w12_stage3_2 : triRankChunk 120 51 51 25 24 0 3146571 = 3413721 := by decide +kernel
private theorem rank_w12_stage3 : triRankFastB 120 163 51 51 25 = 3413721 := by
  apply triRankFastB_of_chunk
  rw [show 163 + 1 = 70 + 94 by decide, triRankChunk_add, Nat.zero_add, rank_w12_stage3_0]
  rw [show 94 = 70 + 24 by decide, triRankChunk_add, Nat.zero_add, rank_w12_stage3_1]
  exact rank_w12_stage3_2
private def cML_ug_w12_stage3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 402, 426, 449, 471, 492, 512, 531, 549, 566, 582, 597, 611, 624, 636, 647, 657, 666, 674, 681, 687, 692, 696, 699, 701]
private def rIL_ug_w12_stage3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 506, 544, 582, 621, 660, 700]
private theorem cMF_ug_w12_stage3 : cFastB 51 51 25 214 51 51 = 702 := by decide +kernel
private theorem root_ug_w12_stage3 : Nat.sqrt 702 = 26 := by decide +kernel
private theorem cm_ug_w12_stage3 : buildCMid 51 51 25 214 (nmin (163 + 1) 51) 0 = cML_ug_w12_stage3 := by decide +kernel
private theorem rl_ug_w12_stage3 : buildRInf 24 702 200 1 = rIL_ug_w12_stage3 := by decide +kernel
private theorem ug_w12_stage3_0 : pluckerChunk 163 51 51 25 214 24 26 cML_ug_w12_stage3 rIL_ug_w12_stage3 702 26 239 0 0 = (221088, 5933052) := by decide +kernel
private theorem ug_w12_stage3_1 : pluckerChunk 163 51 51 25 214 24 26 cML_ug_w12_stage3 rIL_ug_w12_stage3 702 26 213 221088 5933052 = (1478916, 42985203) := by decide +kernel
private theorem ug_w12_stage3_2 : pluckerChunk 163 51 51 25 214 24 26 cML_ug_w12_stage3 rIL_ug_w12_stage3 702 26 187 1478916 42985203 = (3202947, 118463299) := by decide +kernel
private theorem ug_w12_stage3_3 : pluckerChunk 163 51 51 25 214 24 26 cML_ug_w12_stage3 rIL_ug_w12_stage3 702 26 161 3202947 118463299 = (4452221, 205533516) := by decide +kernel
private theorem ug_w12_stage3_4 : pluckerChunk 163 51 51 25 214 24 26 cML_ug_w12_stage3 rIL_ug_w12_stage3 702 26 135 4452221 205533516 = (5226943, 279502177) := by decide +kernel
private theorem ug_w12_stage3_5 : pluckerChunk 163 51 51 25 214 24 26 cML_ug_w12_stage3 rIL_ug_w12_stage3 702 26 109 5226943 279502177 = (5532333, 316340825) := by decide +kernel
private theorem ug_w12_stage3_6 : pluckerChunk 163 51 51 25 214 24 26 cML_ug_w12_stage3 rIL_ug_w12_stage3 702 26 83 5532333 316340825 = (5549833, 318863823) := by decide +kernel
private theorem ug_w12_stage3_7 : pluckerChunk 163 51 51 25 214 24 26 cML_ug_w12_stage3 rIL_ug_w12_stage3 702 26 57 5549833 318863823 = (5549833, 318863823) := by decide +kernel
private theorem ug_w12_stage3_8 : pluckerChunk 163 51 51 25 214 24 26 cML_ug_w12_stage3 rIL_ug_w12_stage3 702 26 31 5549833 318863823 = (5549833, 318863823) := by decide +kernel
private theorem ug_w12_stage3_9 : pluckerChunk 163 51 51 25 214 24 26 cML_ug_w12_stage3 rIL_ug_w12_stage3 702 26 5 5549833 318863823 = (5549833, 318863823) := by decide +kernel
private theorem ug_w12_stage3_10 : pluckerChunk 163 51 51 25 214 24 26 cML_ug_w12_stage3 rIL_ug_w12_stage3 702 5 0 5549833 318863823 = (5549833, 318863823) := by decide +kernel
private theorem ug_w12_stage3 : pluckerUGFast 163 51 51 25 214 24 = (5549833, 318863823) := by
  apply pluckerUGFast_of_chunk cMF_ug_w12_stage3 root_ug_w12_stage3 cm_ug_w12_stage3 rl_ug_w12_stage3
  rw [show 51 + 214 = 26 + 239 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage3_0]
  rw [show 239 = 26 + 213 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage3_1]
  rw [show 213 = 26 + 187 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage3_2]
  rw [show 187 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage3_3]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage3_4]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage3_5]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage3_6]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage3_7]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage3_8]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage3_9]
  exact ug_w12_stage3_10
private def cML_other_w12_stage3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 402, 426, 449, 471, 492, 512, 531, 549, 566, 582, 597, 611, 624, 636, 647, 657, 666, 674, 681, 687, 692, 696, 699, 701]
private def rIL_other_w12_stage3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483, 511, 539, 568, 597, 627, 657, 688]
private theorem cMF_other_w12_stage3 : cFastB 51 51 25 214 51 51 = 702 := by decide +kernel
private theorem root_other_w12_stage3 : Nat.sqrt 702 = 26 := by decide +kernel
private theorem cm_other_w12_stage3 : buildCMid 51 51 25 214 (nmin (163 + 1) 51) 0 = cML_other_w12_stage3 := by decide +kernel
private theorem rl_other_w12_stage3 : buildRInf 13 702 200 1 = rIL_other_w12_stage3 := by decide +kernel
private theorem other_w12_stage3_0 : pluckerChunk 163 51 51 25 214 13 26 cML_other_w12_stage3 rIL_other_w12_stage3 702 26 239 0 0 = (240107, 3801846) := by decide +kernel
private theorem other_w12_stage3_1 : pluckerChunk 163 51 51 25 214 13 26 cML_other_w12_stage3 rIL_other_w12_stage3 702 26 213 240107 3801846 = (1619199, 29237964) := by decide +kernel
private theorem other_w12_stage3_2 : pluckerChunk 163 51 51 25 214 13 26 cML_other_w12_stage3 rIL_other_w12_stage3 702 26 187 1619199 29237964 = (3567982, 90562388) := by decide +kernel
private theorem other_w12_stage3_3 : pluckerChunk 163 51 51 25 214 13 26 cML_other_w12_stage3 rIL_other_w12_stage3 702 26 161 3567982 90562388 = (5047980, 174884431) := by decide +kernel
private theorem other_w12_stage3_4 : pluckerChunk 163 51 51 25 214 13 26 cML_other_w12_stage3 rIL_other_w12_stage3 702 26 135 5047980 174884431 = (6053426, 258102566) := by decide +kernel
private theorem other_w12_stage3_5 : pluckerChunk 163 51 51 25 214 13 26 cML_other_w12_stage3 rIL_other_w12_stage3 702 26 109 6053426 258102566 = (6584401, 315549069) := by decide +kernel
private theorem other_w12_stage3_6 : pluckerChunk 163 51 51 25 214 13 26 cML_other_w12_stage3 rIL_other_w12_stage3 702 26 83 6584401 315549069 = (6701353, 330985375) := by decide +kernel
private theorem other_w12_stage3_7 : pluckerChunk 163 51 51 25 214 13 26 cML_other_w12_stage3 rIL_other_w12_stage3 702 26 57 6701353 330985375 = (6701560, 331018032) := by decide +kernel
private theorem other_w12_stage3_8 : pluckerChunk 163 51 51 25 214 13 26 cML_other_w12_stage3 rIL_other_w12_stage3 702 26 31 6701560 331018032 = (6701560, 331018032) := by decide +kernel
private theorem other_w12_stage3_9 : pluckerChunk 163 51 51 25 214 13 26 cML_other_w12_stage3 rIL_other_w12_stage3 702 26 5 6701560 331018032 = (6701560, 331018032) := by decide +kernel
private theorem other_w12_stage3_10 : pluckerChunk 163 51 51 25 214 13 26 cML_other_w12_stage3 rIL_other_w12_stage3 702 5 0 6701560 331018032 = (6701560, 331018032) := by decide +kernel
private theorem other_w12_stage3 : pluckerUGFast 163 51 51 25 214 13 = (6701560, 331018032) := by
  apply pluckerUGFast_of_chunk cMF_other_w12_stage3 root_other_w12_stage3 cm_other_w12_stage3 rl_other_w12_stage3
  rw [show 51 + 214 = 26 + 239 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage3_0]
  rw [show 239 = 26 + 213 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage3_1]
  rw [show 213 = 26 + 187 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage3_2]
  rw [show 187 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage3_3]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage3_4]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage3_5]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage3_6]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage3_7]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage3_8]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage3_9]
  exact other_w12_stage3_10
theorem w12_stage3 : skewCheck 2901 3000 25000 13 ⟨120,163,51,51,25,24,123⟩ = true :=
  skewCheck_of_vals stats_w12_stage3 rank_w12_stage3 other_w12_stage3 ug_w12_stage3 (by decide +kernel)

private theorem stats_w12_stage4 : triStatsFast 170 53 53 24 = (108375, 10600250, 3701550) := by decide +kernel
private theorem rank_w12_stage4_0 : triRankChunk 125 53 53 24 70 101 0 = 448843 := by decide +kernel
private theorem rank_w12_stage4_1 : triRankChunk 125 53 53 24 70 31 448843 = 3404890 := by decide +kernel
private theorem rank_w12_stage4_2 : triRankChunk 125 53 53 24 31 0 3404890 = 3958645 := by decide +kernel
private theorem rank_w12_stage4 : triRankFastB 125 170 53 53 24 = 3958645 := by
  apply triRankFastB_of_chunk
  rw [show 170 + 1 = 70 + 101 by decide, triRankChunk_add, Nat.zero_add, rank_w12_stage4_0]
  rw [show 101 = 70 + 31 by decide, triRankChunk_add, Nat.zero_add, rank_w12_stage4_1]
  exact rank_w12_stage4_2
private def cML_ug_w12_stage4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_ug_w12_stage4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702, 739]
private theorem cMF_ug_w12_stage4 : cFastB 53 53 24 223 53 53 = 750 := by decide +kernel
private theorem root_ug_w12_stage4 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem cm_ug_w12_stage4 : buildCMid 53 53 24 223 (nmin (170 + 1) 53) 0 = cML_ug_w12_stage4 := by decide +kernel
private theorem rl_ug_w12_stage4 : buildRInf 20 750 200 1 = rIL_ug_w12_stage4 := by decide +kernel
private theorem ug_w12_stage4_0 : pluckerChunk 170 53 53 24 223 20 27 cML_ug_w12_stage4 rIL_ug_w12_stage4 750 26 250 0 0 = (240107, 5482595) := by decide +kernel
private theorem ug_w12_stage4_1 : pluckerChunk 170 53 53 24 223 20 27 cML_ug_w12_stage4 rIL_ug_w12_stage4 750 26 224 240107 5482595 = (1618799, 40567123) := by decide +kernel
private theorem ug_w12_stage4_2 : pluckerChunk 170 53 53 24 223 20 27 cML_ug_w12_stage4 rIL_ug_w12_stage4 750 26 198 1618799 40567123 = (3690631, 119142290) := by decide +kernel
private theorem ug_w12_stage4_3 : pluckerChunk 170 53 53 24 223 20 27 cML_ug_w12_stage4 rIL_ug_w12_stage4 750 26 172 3690631 119142290 = (5259419, 219157257) := by decide +kernel
private theorem ug_w12_stage4_4 : pluckerChunk 170 53 53 24 223 20 27 cML_ug_w12_stage4 rIL_ug_w12_stage4 750 26 146 5259419 219157257 = (6321207, 314305700) := by decide +kernel
private theorem ug_w12_stage4_5 : pluckerChunk 170 53 53 24 223 20 27 cML_ug_w12_stage4 rIL_ug_w12_stage4 750 26 120 6321207 314305700 = (6876076, 378232066) := by decide +kernel
private theorem ug_w12_stage4_6 : pluckerChunk 170 53 53 24 223 20 27 cML_ug_w12_stage4 rIL_ug_w12_stage4 750 26 94 6876076 378232066 = (6988604, 393905125) := by decide +kernel
private theorem ug_w12_stage4_7 : pluckerChunk 170 53 53 24 223 20 27 cML_ug_w12_stage4 rIL_ug_w12_stage4 750 26 68 6988604 393905125 = (6988615, 393906977) := by decide +kernel
private theorem ug_w12_stage4_8 : pluckerChunk 170 53 53 24 223 20 27 cML_ug_w12_stage4 rIL_ug_w12_stage4 750 26 42 6988615 393906977 = (6988615, 393906977) := by decide +kernel
private theorem ug_w12_stage4_9 : pluckerChunk 170 53 53 24 223 20 27 cML_ug_w12_stage4 rIL_ug_w12_stage4 750 26 16 6988615 393906977 = (6988615, 393906977) := by decide +kernel
private theorem ug_w12_stage4_10 : pluckerChunk 170 53 53 24 223 20 27 cML_ug_w12_stage4 rIL_ug_w12_stage4 750 16 0 6988615 393906977 = (6988615, 393906977) := by decide +kernel
private theorem ug_w12_stage4 : pluckerUGFast 170 53 53 24 223 20 = (6988615, 393906977) := by
  apply pluckerUGFast_of_chunk cMF_ug_w12_stage4 root_ug_w12_stage4 cm_ug_w12_stage4 rl_ug_w12_stage4
  rw [show 53 + 223 = 26 + 250 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage4_0]
  rw [show 250 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage4_1]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage4_2]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage4_3]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage4_4]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage4_5]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage4_6]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage4_7]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage4_8]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage4_9]
  exact ug_w12_stage4_10
private def cML_other_w12_stage4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 350, 375, 400, 425, 450, 474, 497, 519, 540, 560, 579, 597, 614, 630, 645, 659, 672, 684, 695, 705, 714, 722, 729, 735, 740, 744, 747, 749]
private def rIL_other_w12_stage4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597, 630, 663, 697, 731]
private theorem cMF_other_w12_stage4 : cFastB 53 53 24 223 53 53 = 750 := by decide +kernel
private theorem root_other_w12_stage4 : Nat.sqrt 750 = 27 := by decide +kernel
private theorem cm_other_w12_stage4 : buildCMid 53 53 24 223 (nmin (170 + 1) 53) 0 = cML_other_w12_stage4 := by decide +kernel
private theorem rl_other_w12_stage4 : buildRInf 17 750 200 1 = rIL_other_w12_stage4 := by decide +kernel
private theorem other_w12_stage4_0 : pluckerChunk 170 53 53 24 223 17 27 cML_other_w12_stage4 rIL_other_w12_stage4 750 26 250 0 0 = (245294, 4865048) := by decide +kernel
private theorem other_w12_stage4_1 : pluckerChunk 170 53 53 24 223 17 27 cML_other_w12_stage4 rIL_other_w12_stage4 750 26 224 245294 4865048 = (1657049, 36551179) := by decide +kernel
private theorem other_w12_stage4_2 : pluckerChunk 170 53 53 24 223 17 27 cML_other_w12_stage4 rIL_other_w12_stage4 750 26 198 1657049 36551179 = (3793772, 110474746) := by decide +kernel
private theorem other_w12_stage4_3 : pluckerChunk 170 53 53 24 223 17 27 cML_other_w12_stage4 rIL_other_w12_stage4 750 26 172 3793772 110474746 = (5429770, 209093955) := by decide +kernel
private theorem other_w12_stage4_4 : pluckerChunk 170 53 53 24 223 17 27 cML_other_w12_stage4 rIL_other_w12_stage4 750 26 146 5429770 209093955 = (6558768, 306341560) := by decide +kernel
private theorem other_w12_stage4_5 : pluckerChunk 170 53 53 24 223 17 27 cML_other_w12_stage4 rIL_other_w12_stage4 750 26 120 6558768 306341560 = (7180771, 375853729) := by decide +kernel
private theorem other_w12_stage4_6 : pluckerChunk 170 53 53 24 223 17 27 cML_other_w12_stage4 rIL_other_w12_stage4 750 26 94 7180771 375853729 = (7339254, 397429659) := by decide +kernel
private theorem other_w12_stage4_7 : pluckerChunk 170 53 53 24 223 17 27 cML_other_w12_stage4 rIL_other_w12_stage4 750 26 68 7339254 397429659 = (7340215, 397584956) := by decide +kernel
private theorem other_w12_stage4_8 : pluckerChunk 170 53 53 24 223 17 27 cML_other_w12_stage4 rIL_other_w12_stage4 750 26 42 7340215 397584956 = (7340215, 397584956) := by decide +kernel
private theorem other_w12_stage4_9 : pluckerChunk 170 53 53 24 223 17 27 cML_other_w12_stage4 rIL_other_w12_stage4 750 26 16 7340215 397584956 = (7340215, 397584956) := by decide +kernel
private theorem other_w12_stage4_10 : pluckerChunk 170 53 53 24 223 17 27 cML_other_w12_stage4 rIL_other_w12_stage4 750 16 0 7340215 397584956 = (7340215, 397584956) := by decide +kernel
private theorem other_w12_stage4 : pluckerUGFast 170 53 53 24 223 17 = (7340215, 397584956) := by
  apply pluckerUGFast_of_chunk cMF_other_w12_stage4 root_other_w12_stage4 cm_other_w12_stage4 rl_other_w12_stage4
  rw [show 53 + 223 = 26 + 250 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage4_0]
  rw [show 250 = 26 + 224 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage4_1]
  rw [show 224 = 26 + 198 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage4_2]
  rw [show 198 = 26 + 172 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage4_3]
  rw [show 172 = 26 + 146 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage4_4]
  rw [show 146 = 26 + 120 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage4_5]
  rw [show 120 = 26 + 94 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage4_6]
  rw [show 94 = 26 + 68 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage4_7]
  rw [show 68 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage4_8]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage4_9]
  exact other_w12_stage4_10
theorem w12_stage4 : skewCheck 2901 3000 25000 17 ⟨125,170,53,53,24,20,123⟩ = true :=
  skewCheck_of_vals stats_w12_stage4 rank_w12_stage4 other_w12_stage4 ug_w12_stage4 (by decide +kernel)

private theorem stats_w12_stage5 : triStatsFast 155 49 49 23 = (85212, 7612596, 2694820) := by decide +kernel
private theorem rank_w12_stage5_0 : triRankChunk 114 49 49 23 70 86 0 = 434693 := by decide +kernel
private theorem rank_w12_stage5_1 : triRankChunk 114 49 49 23 70 16 434693 = 2750775 := by decide +kernel
private theorem rank_w12_stage5_2 : triRankChunk 114 49 49 23 16 0 2750775 = 2834619 := by decide +kernel
private theorem rank_w12_stage5 : triRankFastB 114 155 49 49 23 = 2834619 := by
  apply triRankFastB_of_chunk
  rw [show 155 + 1 = 70 + 86 by decide, triRankChunk_add, Nat.zero_add, rank_w12_stage5_0]
  rw [show 86 = 70 + 16 by decide, triRankChunk_add, Nat.zero_add, rank_w12_stage5_1]
  exact rank_w12_stage5_2
private def cML_ug_w12_stage5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 395, 417, 438, 458, 477, 495, 512, 528, 543, 557, 570, 582, 593, 603, 612, 620, 627, 633, 638, 642, 645, 647]
private def rIL_ug_w12_stage5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616]
private theorem cMF_ug_w12_stage5 : cFastB 49 49 23 204 49 49 = 648 := by decide +kernel
private theorem root_ug_w12_stage5 : Nat.sqrt 648 = 25 := by decide +kernel
private theorem cm_ug_w12_stage5 : buildCMid 49 49 23 204 (nmin (155 + 1) 49) 0 = cML_ug_w12_stage5 := by decide +kernel
private theorem rl_ug_w12_stage5 : buildRInf 16 648 200 1 = rIL_ug_w12_stage5 := by decide +kernel
private theorem ug_w12_stage5_0 : pluckerChunk 155 49 49 23 204 16 25 cML_ug_w12_stage5 rIL_ug_w12_stage5 648 26 227 0 0 = (221088, 4164348) := by decide +kernel
private theorem ug_w12_stage5_1 : pluckerChunk 155 49 49 23 204 16 25 cML_ug_w12_stage5 rIL_ug_w12_stage5 648 26 201 221088 4164348 = (1469001, 31108678) := by decide +kernel
private theorem ug_w12_stage5_2 : pluckerChunk 155 49 49 23 204 16 25 cML_ug_w12_stage5 rIL_ug_w12_stage5 648 26 175 1469001 31108678 = (3057058, 89746826) := by decide +kernel
private theorem ug_w12_stage5_3 : pluckerChunk 155 49 49 23 204 16 25 cML_ug_w12_stage5 rIL_ug_w12_stage5 648 26 149 3057058 89746826 = (4207818, 161945758) := by decide +kernel
private theorem ug_w12_stage5_4 : pluckerChunk 155 49 49 23 204 16 25 cML_ug_w12_stage5 rIL_ug_w12_stage5 648 26 123 4207818 161945758 = (4920530, 224991650) := by decide +kernel
private theorem ug_w12_stage5_5 : pluckerChunk 155 49 49 23 204 16 25 cML_ug_w12_stage5 rIL_ug_w12_stage5 648 26 97 4920530 224991650 = (5200414, 256728990) := by decide +kernel
private theorem ug_w12_stage5_6 : pluckerChunk 155 49 49 23 204 16 25 cML_ug_w12_stage5 rIL_ug_w12_stage5 648 26 71 5200414 256728990 = (5217550, 259066634) := by decide +kernel
private theorem ug_w12_stage5_7 : pluckerChunk 155 49 49 23 204 16 25 cML_ug_w12_stage5 rIL_ug_w12_stage5 648 26 45 5217550 259066634 = (5217550, 259066634) := by decide +kernel
private theorem ug_w12_stage5_8 : pluckerChunk 155 49 49 23 204 16 25 cML_ug_w12_stage5 rIL_ug_w12_stage5 648 26 19 5217550 259066634 = (5217550, 259066634) := by decide +kernel
private theorem ug_w12_stage5_9 : pluckerChunk 155 49 49 23 204 16 25 cML_ug_w12_stage5 rIL_ug_w12_stage5 648 19 0 5217550 259066634 = (5217550, 259066634) := by decide +kernel
private theorem ug_w12_stage5 : pluckerUGFast 155 49 49 23 204 16 = (5217550, 259066634) := by
  apply pluckerUGFast_of_chunk cMF_ug_w12_stage5 root_ug_w12_stage5 cm_ug_w12_stage5 rl_ug_w12_stage5
  rw [show 49 + 204 = 26 + 227 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage5_0]
  rw [show 227 = 26 + 201 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage5_1]
  rw [show 201 = 26 + 175 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage5_2]
  rw [show 175 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage5_3]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage5_4]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage5_5]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage5_6]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage5_7]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage5_8]
  exact ug_w12_stage5_9
private def cML_other_w12_stage5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 395, 417, 438, 458, 477, 495, 512, 528, 543, 557, 570, 582, 593, 603, 612, 620, 627, 633, 638, 642, 645, 647]
private def rIL_other_w12_stage5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533, 565, 597, 630]
private theorem cMF_other_w12_stage5 : cFastB 49 49 23 204 49 49 = 648 := by decide +kernel
private theorem root_other_w12_stage5 : Nat.sqrt 648 = 25 := by decide +kernel
private theorem cm_other_w12_stage5 : buildCMid 49 49 23 204 (nmin (155 + 1) 49) 0 = cML_other_w12_stage5 := by decide +kernel
private theorem rl_other_w12_stage5 : buildRInf 17 648 200 1 = rIL_other_w12_stage5 := by decide +kernel
private theorem other_w12_stage5_0 : pluckerChunk 155 49 49 23 204 17 25 cML_other_w12_stage5 rIL_other_w12_stage5 648 26 227 0 0 = (219359, 4351178) := by decide +kernel
private theorem other_w12_stage5_1 : pluckerChunk 155 49 49 23 204 17 25 cML_other_w12_stage5 rIL_other_w12_stage5 648 26 201 219359 4351178 = (1456291, 32301443) := by decide +kernel
private theorem other_w12_stage5_2 : pluckerChunk 155 49 49 23 204 17 25 cML_other_w12_stage5 rIL_other_w12_stage5 648 26 175 1456291 32301443 = (3025056, 92027765) := by decide +kernel
private theorem other_w12_stage5_3 : pluckerChunk 155 49 49 23 204 17 25 cML_other_w12_stage5 rIL_other_w12_stage5 648 26 149 3025056 92027765 = (4156238, 164322247) := by decide +kernel
private theorem other_w12_stage5_4 : pluckerChunk 155 49 49 23 204 17 25 cML_other_w12_stage5 rIL_other_w12_stage5 648 26 123 4156238 164322247 = (4849372, 226445633) := by decide +kernel
private theorem other_w12_stage5_5 : pluckerChunk 155 49 49 23 204 17 25 cML_other_w12_stage5 rIL_other_w12_stage5 648 26 97 4849372 226445633 = (5111019, 256407628) := by decide +kernel
private theorem other_w12_stage5_6 : pluckerChunk 155 49 49 23 204 17 25 cML_other_w12_stage5 rIL_other_w12_stage5 648 26 71 5111019 256407628 = (5124088, 258207324) := by decide +kernel
private theorem other_w12_stage5_7 : pluckerChunk 155 49 49 23 204 17 25 cML_other_w12_stage5 rIL_other_w12_stage5 648 26 45 5124088 258207324 = (5124088, 258207324) := by decide +kernel
private theorem other_w12_stage5_8 : pluckerChunk 155 49 49 23 204 17 25 cML_other_w12_stage5 rIL_other_w12_stage5 648 26 19 5124088 258207324 = (5124088, 258207324) := by decide +kernel
private theorem other_w12_stage5_9 : pluckerChunk 155 49 49 23 204 17 25 cML_other_w12_stage5 rIL_other_w12_stage5 648 19 0 5124088 258207324 = (5124088, 258207324) := by decide +kernel
private theorem other_w12_stage5 : pluckerUGFast 155 49 49 23 204 17 = (5124088, 258207324) := by
  apply pluckerUGFast_of_chunk cMF_other_w12_stage5 root_other_w12_stage5 cm_other_w12_stage5 rl_other_w12_stage5
  rw [show 49 + 204 = 26 + 227 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage5_0]
  rw [show 227 = 26 + 201 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage5_1]
  rw [show 201 = 26 + 175 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage5_2]
  rw [show 175 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage5_3]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage5_4]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage5_5]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage5_6]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage5_7]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage5_8]
  exact other_w12_stage5_9
theorem w12_stage5 : skewCheck 2901 3000 25000 17 ⟨114,155,49,49,23,16,118⟩ = true :=
  skewCheck_of_vals stats_w12_stage5 rank_w12_stage5 other_w12_stage5 ug_w12_stage5 (by decide +kernel)

private theorem stats_w12_stage6 : triStatsFast 162 50 50 19 = (88320, 8220000, 2787660) := by decide +kernel
private theorem rank_w12_stage6_0 : triRankChunk 119 50 50 19 70 93 0 = 399708 := by decide +kernel
private theorem rank_w12_stage6_1 : triRankChunk 119 50 50 19 70 23 399708 = 2841619 := by decide +kernel
private theorem rank_w12_stage6_2 : triRankChunk 119 50 50 19 23 0 2841619 = 3076394 := by decide +kernel
private theorem rank_w12_stage6 : triRankFastB 119 162 50 50 19 = 3076394 := by
  apply triRankFastB_of_chunk
  rw [show 162 + 1 = 70 + 93 by decide, triRankChunk_add, Nat.zero_add, rank_w12_stage6_0]
  rw [show 93 = 70 + 23 by decide, triRankChunk_add, Nat.zero_add, rank_w12_stage6_1]
  exact rank_w12_stage6_2
private def cML_ug_w12_stage6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 450, 469, 487, 504, 520, 535, 549, 562, 574, 585, 595, 604, 612, 619, 625, 630, 634, 637, 639]
private def rIL_ug_w12_stage6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615]
private theorem cMF_ug_w12_stage6 : cFastB 50 50 19 212 50 50 = 640 := by decide +kernel
private theorem root_ug_w12_stage6 : Nat.sqrt 640 = 25 := by decide +kernel
private theorem cm_ug_w12_stage6 : buildCMid 50 50 19 212 (nmin (162 + 1) 50) 0 = cML_ug_w12_stage6 := by decide +kernel
private theorem rl_ug_w12_stage6 : buildRInf 14 640 200 1 = rIL_ug_w12_stage6 := by decide +kernel
private theorem ug_w12_stage6_0 : pluckerChunk 162 50 50 19 212 14 25 cML_ug_w12_stage6 rIL_ug_w12_stage6 640 26 236 0 0 = (236649, 3983811) := by decide +kernel
private theorem ug_w12_stage6_1 : pluckerChunk 162 50 50 19 212 14 25 cML_ug_w12_stage6 rIL_ug_w12_stage6 640 26 210 236649 3983811 = (1564775, 30130322) := by decide +kernel
private theorem ug_w12_stage6_2 : pluckerChunk 162 50 50 19 212 14 25 cML_ug_w12_stage6 rIL_ug_w12_stage6 640 26 184 1564775 30130322 = (3286297, 89186475) := by decide +kernel
private theorem ug_w12_stage6_3 : pluckerChunk 162 50 50 19 212 14 25 cML_ug_w12_stage6 rIL_ug_w12_stage6 640 26 158 3286297 89186475 = (4577587, 166703265) := by decide +kernel
private theorem ug_w12_stage6_4 : pluckerChunk 162 50 50 19 212 14 25 cML_ug_w12_stage6 rIL_ug_w12_stage6 640 26 132 4577587 166703265 = (5436237, 240414175) := by decide +kernel
private theorem ug_w12_stage6_5 : pluckerChunk 162 50 50 19 212 14 25 cML_ug_w12_stage6 rIL_ug_w12_stage6 640 26 106 5436237 240414175 = (5862503, 287850328) := by decide +kernel
private theorem ug_w12_stage6_6 : pluckerChunk 162 50 50 19 212 14 25 cML_ug_w12_stage6 rIL_ug_w12_stage6 640 26 80 5862503 287850328 = (5933147, 297374708) := by decide +kernel
private theorem ug_w12_stage6_7 : pluckerChunk 162 50 50 19 212 14 25 cML_ug_w12_stage6 rIL_ug_w12_stage6 640 26 54 5933147 297374708 = (5933147, 297374708) := by decide +kernel
private theorem ug_w12_stage6_8 : pluckerChunk 162 50 50 19 212 14 25 cML_ug_w12_stage6 rIL_ug_w12_stage6 640 26 28 5933147 297374708 = (5933147, 297374708) := by decide +kernel
private theorem ug_w12_stage6_9 : pluckerChunk 162 50 50 19 212 14 25 cML_ug_w12_stage6 rIL_ug_w12_stage6 640 26 2 5933147 297374708 = (5933147, 297374708) := by decide +kernel
private theorem ug_w12_stage6_10 : pluckerChunk 162 50 50 19 212 14 25 cML_ug_w12_stage6 rIL_ug_w12_stage6 640 2 0 5933147 297374708 = (5933147, 297374708) := by decide +kernel
private theorem ug_w12_stage6 : pluckerUGFast 162 50 50 19 212 14 = (5933147, 297374708) := by
  apply pluckerUGFast_of_chunk cMF_ug_w12_stage6 root_ug_w12_stage6 cm_ug_w12_stage6 rl_ug_w12_stage6
  rw [show 50 + 212 = 26 + 236 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage6_0]
  rw [show 236 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage6_1]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage6_2]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage6_3]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage6_4]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage6_5]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage6_6]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage6_7]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage6_8]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage6_9]
  exact ug_w12_stage6_10
private def cML_other_w12_stage6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 430, 450, 469, 487, 504, 520, 535, 549, 562, 574, 585, 595, 604, 612, 619, 625, 630, 634, 637, 639]
private def rIL_other_w12_stage6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620]
private theorem cMF_other_w12_stage6 : cFastB 50 50 19 212 50 50 = 640 := by decide +kernel
private theorem root_other_w12_stage6 : Nat.sqrt 640 = 25 := by decide +kernel
private theorem cm_other_w12_stage6 : buildCMid 50 50 19 212 (nmin (162 + 1) 50) 0 = cML_other_w12_stage6 := by decide +kernel
private theorem rl_other_w12_stage6 : buildRInf 19 640 200 1 = rIL_other_w12_stage6 := by decide +kernel
private theorem other_w12_stage6_0 : pluckerChunk 162 50 50 19 212 19 25 cML_other_w12_stage6 rIL_other_w12_stage6 640 26 236 0 0 = (228004, 4978476) := by decide +kernel
private theorem other_w12_stage6_1 : pluckerChunk 162 50 50 19 212 19 25 cML_other_w12_stage6 rIL_other_w12_stage6 640 26 210 228004 4978476 = (1502060, 36445702) := by decide +kernel
private theorem other_w12_stage6_2 : pluckerChunk 162 50 50 19 212 19 25 cML_other_w12_stage6 rIL_other_w12_stage6 640 26 184 1502060 36445702 = (3128516, 101543525) := by decide +kernel
private theorem other_w12_stage6_3 : pluckerChunk 162 50 50 19 212 19 25 cML_other_w12_stage6 rIL_other_w12_stage6 640 26 158 3128516 101543525 = (4322566, 180255665) := by decide +kernel
private theorem other_w12_stage6_4 : pluckerChunk 162 50 50 19 212 19 25 cML_other_w12_stage6 rIL_other_w12_stage6 640 26 132 4322566 180255665 = (5083976, 250105445) := by decide +kernel
private theorem other_w12_stage6_5 : pluckerChunk 162 50 50 19 212 19 25 cML_other_w12_stage6 rIL_other_w12_stage6 640 26 106 5083976 250105445 = (5414531, 288806799) := by decide +kernel
private theorem other_w12_stage6_6 : pluckerChunk 162 50 50 19 212 19 25 cML_other_w12_stage6 rIL_other_w12_stage6 640 26 80 5414531 288806799 = (5443921, 292935384) := by decide +kernel
private theorem other_w12_stage6_7 : pluckerChunk 162 50 50 19 212 19 25 cML_other_w12_stage6 rIL_other_w12_stage6 640 26 54 5443921 292935384 = (5443921, 292935384) := by decide +kernel
private theorem other_w12_stage6_8 : pluckerChunk 162 50 50 19 212 19 25 cML_other_w12_stage6 rIL_other_w12_stage6 640 26 28 5443921 292935384 = (5443921, 292935384) := by decide +kernel
private theorem other_w12_stage6_9 : pluckerChunk 162 50 50 19 212 19 25 cML_other_w12_stage6 rIL_other_w12_stage6 640 26 2 5443921 292935384 = (5443921, 292935384) := by decide +kernel
private theorem other_w12_stage6_10 : pluckerChunk 162 50 50 19 212 19 25 cML_other_w12_stage6 rIL_other_w12_stage6 640 2 0 5443921 292935384 = (5443921, 292935384) := by decide +kernel
private theorem other_w12_stage6 : pluckerUGFast 162 50 50 19 212 19 = (5443921, 292935384) := by
  apply pluckerUGFast_of_chunk cMF_other_w12_stage6 root_other_w12_stage6 cm_other_w12_stage6 rl_other_w12_stage6
  rw [show 50 + 212 = 26 + 236 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage6_0]
  rw [show 236 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage6_1]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage6_2]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage6_3]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage6_4]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage6_5]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage6_6]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage6_7]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage6_8]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage6_9]
  exact other_w12_stage6_10
theorem w12_stage6 : skewCheck 2901 3000 25000 19 ⟨119,162,50,50,19,14,121⟩ = true :=
  skewCheck_of_vals stats_w12_stage6 rank_w12_stage6 other_w12_stage6 ug_w12_stage6 (by decide +kernel)

private theorem stats_w12_stage7 : triStatsFast 145 44 44 16 = (61132, 5081351, 1686434) := by decide +kernel
private theorem rank_w12_stage7_0 : triRankChunk 106 44 44 16 70 76 0 = 337856 := by decide +kernel
private theorem rank_w12_stage7_1 : triRankChunk 106 44 44 16 70 6 337856 = 1886846 := by decide +kernel
private theorem rank_w12_stage7_2 : triRankChunk 106 44 44 16 6 0 1886846 = 1892572 := by decide +kernel
private theorem rank_w12_stage7 : triRankFastB 106 145 44 44 16 = 1892572 := by
  apply triRankFastB_of_chunk
  rw [show 145 + 1 = 70 + 76 by decide, triRankChunk_add, Nat.zero_add, rank_w12_stage7_0]
  rw [show 76 = 70 + 6 by decide, triRankChunk_add, Nat.zero_add, rank_w12_stage7_1]
  exact rank_w12_stage7_2
private def cML_ug_w12_stage7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 323, 340, 357, 373, 388, 402, 415, 427, 438, 448, 457, 465, 472, 478, 483, 487, 490, 492]
private def rIL_ug_w12_stage7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456, 483]
private theorem cMF_ug_w12_stage7 : cFastB 44 44 16 189 44 44 = 493 := by decide +kernel
private theorem root_ug_w12_stage7 : Nat.sqrt 493 = 22 := by decide +kernel
private theorem cm_ug_w12_stage7 : buildCMid 44 44 16 189 (nmin (145 + 1) 44) 0 = cML_ug_w12_stage7 := by decide +kernel
private theorem rl_ug_w12_stage7 : buildRInf 13 493 200 1 = rIL_ug_w12_stage7 := by decide +kernel
private theorem ug_w12_stage7_0 : pluckerChunk 145 44 44 16 189 13 22 cML_ug_w12_stage7 rIL_ug_w12_stage7 493 26 207 0 0 = (208985, 3309690) := by decide +kernel
private theorem ug_w12_stage7_1 : pluckerChunk 145 44 44 16 189 13 22 cML_ug_w12_stage7 rIL_ug_w12_stage7 493 26 181 208985 3309690 = (1268991, 24315507) := by decide +kernel
private theorem ug_w12_stage7_2 : pluckerChunk 145 44 44 16 189 13 22 cML_ug_w12_stage7 rIL_ug_w12_stage7 493 26 155 1268991 24315507 = (2357046, 66459792) := by decide +kernel
private theorem ug_w12_stage7_3 : pluckerChunk 145 44 44 16 189 13 22 cML_ug_w12_stage7 rIL_ug_w12_stage7 493 26 129 2357046 66459792 = (3111943, 115189915) := by decide +kernel
private theorem ug_w12_stage7_4 : pluckerChunk 145 44 44 16 189 13 22 cML_ug_w12_stage7 rIL_ug_w12_stage7 493 26 103 3111943 115189915 = (3533572, 153184481) := by decide +kernel
private theorem ug_w12_stage7_5 : pluckerChunk 145 44 44 16 189 13 22 cML_ug_w12_stage7 rIL_ug_w12_stage7 493 26 77 3533572 153184481 = (3642174, 165566949) := by decide +kernel
private theorem ug_w12_stage7_6 : pluckerChunk 145 44 44 16 189 13 22 cML_ug_w12_stage7 rIL_ug_w12_stage7 493 26 51 3642174 165566949 = (3642543, 165618158) := by decide +kernel
private theorem ug_w12_stage7_7 : pluckerChunk 145 44 44 16 189 13 22 cML_ug_w12_stage7 rIL_ug_w12_stage7 493 26 25 3642543 165618158 = (3642543, 165618158) := by decide +kernel
private theorem ug_w12_stage7_8 : pluckerChunk 145 44 44 16 189 13 22 cML_ug_w12_stage7 rIL_ug_w12_stage7 493 25 0 3642543 165618158 = (3642543, 165618158) := by decide +kernel
private theorem ug_w12_stage7 : pluckerUGFast 145 44 44 16 189 13 = (3642543, 165618158) := by
  apply pluckerUGFast_of_chunk cMF_ug_w12_stage7 root_ug_w12_stage7 cm_ug_w12_stage7 rl_ug_w12_stage7
  rw [show 44 + 189 = 26 + 207 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage7_0]
  rw [show 207 = 26 + 181 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage7_1]
  rw [show 181 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage7_2]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage7_3]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage7_4]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage7_5]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage7_6]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage7_7]
  exact ug_w12_stage7_8
private def cML_other_w12_stage7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 306, 323, 340, 357, 373, 388, 402, 415, 427, 438, 448, 457, 465, 472, 478, 483, 487, 490, 492]
private def rIL_other_w12_stage7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492]
private theorem cMF_other_w12_stage7 : cFastB 44 44 16 189 44 44 = 493 := by decide +kernel
private theorem root_other_w12_stage7 : Nat.sqrt 493 = 22 := by decide +kernel
private theorem cm_other_w12_stage7 : buildCMid 44 44 16 189 (nmin (145 + 1) 44) 0 = cML_other_w12_stage7 := by decide +kernel
private theorem rl_other_w12_stage7 : buildRInf 16 493 200 1 = rIL_other_w12_stage7 := by decide +kernel
private theorem other_w12_stage7_0 : pluckerChunk 145 44 44 16 189 16 22 cML_other_w12_stage7 rIL_other_w12_stage7 493 26 207 0 0 = (203798, 3839058) := by decide +kernel
private theorem other_w12_stage7_1 : pluckerChunk 145 44 44 16 189 16 22 cML_other_w12_stage7 rIL_other_w12_stage7 493 26 181 203798 3839058 = (1233207, 27406823) := by decide +kernel
private theorem other_w12_stage7_2 : pluckerChunk 145 44 44 16 189 16 22 cML_other_w12_stage7 rIL_other_w12_stage7 493 26 155 1233207 27406823 = (2276545, 71476558) := by decide +kernel
private theorem other_w12_stage7_3 : pluckerChunk 145 44 44 16 189 16 22 cML_other_w12_stage7 rIL_other_w12_stage7 493 26 129 2276545 71476558 = (2986618, 119809609) := by decide +kernel
private theorem other_w12_stage7_4 : pluckerChunk 145 44 44 16 189 16 22 cML_other_w12_stage7 rIL_other_w12_stage7 493 26 103 2986618 119809609 = (3363423, 155076130) := by decide +kernel
private theorem other_w12_stage7_5 : pluckerChunk 145 44 44 16 189 16 22 cML_other_w12_stage7 rIL_other_w12_stage7 493 26 77 3363423 155076130 = (3439680, 164000513) := by decide +kernel
private theorem other_w12_stage7_6 : pluckerChunk 145 44 44 16 189 16 22 cML_other_w12_stage7 rIL_other_w12_stage7 493 26 51 3439680 164000513 = (3439680, 164000513) := by decide +kernel
private theorem other_w12_stage7_7 : pluckerChunk 145 44 44 16 189 16 22 cML_other_w12_stage7 rIL_other_w12_stage7 493 26 25 3439680 164000513 = (3439680, 164000513) := by decide +kernel
private theorem other_w12_stage7_8 : pluckerChunk 145 44 44 16 189 16 22 cML_other_w12_stage7 rIL_other_w12_stage7 493 25 0 3439680 164000513 = (3439680, 164000513) := by decide +kernel
private theorem other_w12_stage7 : pluckerUGFast 145 44 44 16 189 16 = (3439680, 164000513) := by
  apply pluckerUGFast_of_chunk cMF_other_w12_stage7 root_other_w12_stage7 cm_other_w12_stage7 rl_other_w12_stage7
  rw [show 44 + 189 = 26 + 207 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage7_0]
  rw [show 207 = 26 + 181 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage7_1]
  rw [show 181 = 26 + 155 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage7_2]
  rw [show 155 = 26 + 129 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage7_3]
  rw [show 129 = 26 + 103 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage7_4]
  rw [show 103 = 26 + 77 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage7_5]
  rw [show 77 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage7_6]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage7_7]
  exact other_w12_stage7_8
theorem w12_stage7 : skewCheck 2901 3000 25000 16 ⟨106,145,44,44,16,13,123⟩ = true :=
  skewCheck_of_vals stats_w12_stage7 rank_w12_stage7 other_w12_stage7 ug_w12_stage7 (by decide +kernel)

private theorem stats_w12_stage8 : triStatsFast 134 39 39 14 = (45045, 3442595, 1099795) := by decide +kernel
private theorem rank_w12_stage8_0 : triRankChunk 98 39 39 14 70 65 0 = 287542 := by decide +kernel
private theorem rank_w12_stage8_1 : triRankChunk 98 39 39 14 65 0 287542 = 1300346 := by decide +kernel
private theorem rank_w12_stage8 : triRankFastB 98 134 39 39 14 = 1300346 := by
  apply triRankFastB_of_chunk
  rw [show 134 + 1 = 70 + 65 by decide, triRankChunk_add, Nat.zero_add, rank_w12_stage8_0]
  exact rank_w12_stage8_1
private def cML_ug_w12_stage8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 285, 299, 312, 324, 335, 345, 354, 362, 369, 375, 380, 384, 387, 389]
private def rIL_ug_w12_stage8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308, 331, 354, 378]
private theorem cMF_ug_w12_stage8 : cFastB 39 39 14 173 39 39 = 390 := by decide +kernel
private theorem root_ug_w12_stage8 : Nat.sqrt 390 = 19 := by decide +kernel
private theorem cm_ug_w12_stage8 : buildCMid 39 39 14 173 (nmin (134 + 1) 39) 0 = cML_ug_w12_stage8 := by decide +kernel
private theorem rl_ug_w12_stage8 : buildRInf 11 390 200 1 = rIL_ug_w12_stage8 := by decide +kernel
private theorem ug_w12_stage8_0 : pluckerChunk 134 39 39 14 173 11 19 cML_ug_w12_stage8 rIL_ug_w12_stage8 390 26 186 0 0 = (193424, 2676764) := by decide +kernel
private theorem ug_w12_stage8_1 : pluckerChunk 134 39 39 14 173 11 19 cML_ug_w12_stage8 rIL_ug_w12_stage8 390 26 160 193424 2676764 = (1048168, 19230102) := by decide +kernel
private theorem ug_w12_stage8_2 : pluckerChunk 134 39 39 14 173 11 19 cML_ug_w12_stage8 rIL_ug_w12_stage8 390 26 134 1048168 19230102 = (1798866, 49975427) := by decide +kernel
private theorem ug_w12_stage8_3 : pluckerChunk 134 39 39 14 173 11 19 cML_ug_w12_stage8 rIL_ug_w12_stage8 390 26 108 1798866 49975427 = (2285924, 82451988) := by decide +kernel
private theorem ug_w12_stage8_4 : pluckerChunk 134 39 39 14 173 11 19 cML_ug_w12_stage8 rIL_ug_w12_stage8 390 26 82 2285924 82451988 = (2509492, 102964659) := by decide +kernel
private theorem ug_w12_stage8_5 : pluckerChunk 134 39 39 14 173 11 19 cML_ug_w12_stage8 rIL_ug_w12_stage8 390 26 56 2509492 102964659 = (2532625, 105599289) := by decide +kernel
private theorem ug_w12_stage8_6 : pluckerChunk 134 39 39 14 173 11 19 cML_ug_w12_stage8 rIL_ug_w12_stage8 390 26 30 2532625 105599289 = (2532625, 105599289) := by decide +kernel
private theorem ug_w12_stage8_7 : pluckerChunk 134 39 39 14 173 11 19 cML_ug_w12_stage8 rIL_ug_w12_stage8 390 26 4 2532625 105599289 = (2532625, 105599289) := by decide +kernel
private theorem ug_w12_stage8_8 : pluckerChunk 134 39 39 14 173 11 19 cML_ug_w12_stage8 rIL_ug_w12_stage8 390 4 0 2532625 105599289 = (2532625, 105599289) := by decide +kernel
private theorem ug_w12_stage8 : pluckerUGFast 134 39 39 14 173 11 = (2532625, 105599289) := by
  apply pluckerUGFast_of_chunk cMF_ug_w12_stage8 root_ug_w12_stage8 cm_ug_w12_stage8 rl_ug_w12_stage8
  rw [show 39 + 173 = 26 + 186 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage8_0]
  rw [show 186 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage8_1]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage8_2]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage8_3]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage8_4]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage8_5]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage8_6]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage8_7]
  exact ug_w12_stage8_8
private def cML_other_w12_stage8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 285, 299, 312, 324, 335, 345, 354, 362, 369, 375, 380, 384, 387, 389]
private def rIL_other_w12_stage8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387]
private theorem cMF_other_w12_stage8 : cFastB 39 39 14 173 39 39 = 390 := by decide +kernel
private theorem root_other_w12_stage8 : Nat.sqrt 390 = 19 := by decide +kernel
private theorem cm_other_w12_stage8 : buildCMid 39 39 14 173 (nmin (134 + 1) 39) 0 = cML_other_w12_stage8 := by decide +kernel
private theorem rl_other_w12_stage8 : buildRInf 14 390 200 1 = rIL_other_w12_stage8 := by decide +kernel
private theorem other_w12_stage8_0 : pluckerChunk 134 39 39 14 173 14 19 cML_other_w12_stage8 rIL_other_w12_stage8 390 26 186 0 0 = (188237, 3169823) := by decide +kernel
private theorem other_w12_stage8_1 : pluckerChunk 134 39 39 14 173 14 19 cML_other_w12_stage8 rIL_other_w12_stage8 390 26 160 188237 3169823 = (1014934, 21809515) := by decide +kernel
private theorem other_w12_stage8_2 : pluckerChunk 134 39 39 14 173 14 19 cML_other_w12_stage8 rIL_other_w12_stage8 390 26 134 1014934 21809515 = (1729726, 53623986) := by decide +kernel
private theorem other_w12_stage8_3 : pluckerChunk 134 39 39 14 173 14 19 cML_other_w12_stage8 rIL_other_w12_stage8 390 26 108 1729726 53623986 = (2180878, 85302581) := by decide +kernel
private theorem other_w12_stage8_4 : pluckerChunk 134 39 39 14 173 14 19 cML_other_w12_stage8 rIL_other_w12_stage8 390 26 82 2180878 85302581 = (2369015, 103198229) := by decide +kernel
private theorem other_w12_stage8_5 : pluckerChunk 134 39 39 14 173 14 19 cML_other_w12_stage8 rIL_other_w12_stage8 390 26 56 2369015 103198229 = (2380564, 104553661) := by decide +kernel
private theorem other_w12_stage8_6 : pluckerChunk 134 39 39 14 173 14 19 cML_other_w12_stage8 rIL_other_w12_stage8 390 26 30 2380564 104553661 = (2380564, 104553661) := by decide +kernel
private theorem other_w12_stage8_7 : pluckerChunk 134 39 39 14 173 14 19 cML_other_w12_stage8 rIL_other_w12_stage8 390 26 4 2380564 104553661 = (2380564, 104553661) := by decide +kernel
private theorem other_w12_stage8_8 : pluckerChunk 134 39 39 14 173 14 19 cML_other_w12_stage8 rIL_other_w12_stage8 390 4 0 2380564 104553661 = (2380564, 104553661) := by decide +kernel
private theorem other_w12_stage8 : pluckerUGFast 134 39 39 14 173 14 = (2380564, 104553661) := by
  apply pluckerUGFast_of_chunk cMF_other_w12_stage8 root_other_w12_stage8 cm_other_w12_stage8 rl_other_w12_stage8
  rw [show 39 + 173 = 26 + 186 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage8_0]
  rw [show 186 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage8_1]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage8_2]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage8_3]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage8_4]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage8_5]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage8_6]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage8_7]
  exact other_w12_stage8_8
theorem w12_stage8 : skewCheck 2901 3000 25000 14 ⟨98,134,39,39,14,11,119⟩ = true :=
  skewCheck_of_vals stats_w12_stage8 rank_w12_stage8 other_w12_stage8 ug_w12_stage8 (by decide +kernel)

private theorem stats_w12_stage9 : triStatsFast 123 37 37 15 = (38824, 2734792, 913672) := by decide +kernel
private theorem rank_w12_stage9_0 : triRankChunk 90 37 37 15 70 54 0 = 303302 := by decide +kernel
private theorem rank_w12_stage9_1 : triRankChunk 90 37 37 15 54 0 303302 = 1024030 := by decide +kernel
private theorem rank_w12_stage9 : triRankFastB 90 123 37 37 15 = 1024030 := by
  apply triRankFastB_of_chunk
  rw [show 123 + 1 = 70 + 54 by decide, triRankChunk_add, Nat.zero_add, rank_w12_stage9_0]
  exact rank_w12_stage9_1
private def cML_ug_w12_stage9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 263, 277, 290, 302, 313, 323, 332, 340, 347, 353, 358, 362, 365, 367]
private def rIL_ug_w12_stage9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341, 364]
private theorem cMF_ug_w12_stage9 : cFastB 37 37 15 160 37 37 = 368 := by decide +kernel
private theorem root_ug_w12_stage9 : Nat.sqrt 368 = 19 := by decide +kernel
private theorem cm_ug_w12_stage9 : buildCMid 37 37 15 160 (nmin (123 + 1) 37) 0 = cML_ug_w12_stage9 := by decide +kernel
private theorem rl_ug_w12_stage9 : buildRInf 10 368 200 1 = rIL_ug_w12_stage9 := by decide +kernel
private theorem ug_w12_stage9_0 : pluckerChunk 123 37 37 15 160 10 19 cML_ug_w12_stage9 rIL_ug_w12_stage9 368 26 171 0 0 = (176134, 2261790) := by decide +kernel
private theorem ug_w12_stage9_1 : pluckerChunk 123 37 37 15 160 10 19 cML_ug_w12_stage9 rIL_ug_w12_stage9 368 26 145 176134 2261790 = (921334, 16295226) := by decide +kernel
private theorem ug_w12_stage9_2 : pluckerChunk 123 37 37 15 160 10 19 cML_ug_w12_stage9 rIL_ug_w12_stage9 368 26 119 921334 16295226 = (1531320, 41354000) := by decide +kernel
private theorem ug_w12_stage9_3 : pluckerChunk 123 37 37 15 160 10 19 cML_ug_w12_stage9 rIL_ug_w12_stage9 368 26 93 1531320 41354000 = (1892538, 65419054) := by decide +kernel
private theorem ug_w12_stage9_4 : pluckerChunk 123 37 37 15 160 10 19 cML_ug_w12_stage9 rIL_ug_w12_stage9 368 26 67 1892538 65419054 = (2010138, 76071329) := by decide +kernel
private theorem ug_w12_stage9_5 : pluckerChunk 123 37 37 15 160 10 19 cML_ug_w12_stage9 rIL_ug_w12_stage9 368 26 41 2010138 76071329 = (2012134, 76296590) := by decide +kernel
private theorem ug_w12_stage9_6 : pluckerChunk 123 37 37 15 160 10 19 cML_ug_w12_stage9 rIL_ug_w12_stage9 368 26 15 2012134 76296590 = (2012134, 76296590) := by decide +kernel
private theorem ug_w12_stage9_7 : pluckerChunk 123 37 37 15 160 10 19 cML_ug_w12_stage9 rIL_ug_w12_stage9 368 15 0 2012134 76296590 = (2012134, 76296590) := by decide +kernel
private theorem ug_w12_stage9 : pluckerUGFast 123 37 37 15 160 10 = (2012134, 76296590) := by
  apply pluckerUGFast_of_chunk cMF_ug_w12_stage9 root_ug_w12_stage9 cm_ug_w12_stage9 rl_ug_w12_stage9
  rw [show 37 + 160 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage9_0]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage9_1]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage9_2]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage9_3]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage9_4]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage9_5]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, ug_w12_stage9_6]
  exact ug_w12_stage9_7
private def cML_other_w12_stage9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 263, 277, 290, 302, 313, 323, 332, 340, 347, 353, 358, 362, 365, 367]
private def rIL_other_w12_stage9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342]
private theorem cMF_other_w12_stage9 : cFastB 37 37 15 160 37 37 = 368 := by decide +kernel
private theorem root_other_w12_stage9 : Nat.sqrt 368 = 19 := by decide +kernel
private theorem cm_other_w12_stage9 : buildCMid 37 37 15 160 (nmin (123 + 1) 37) 0 = cML_other_w12_stage9 := by decide +kernel
private theorem rl_other_w12_stage9 : buildRInf 15 368 200 1 = rIL_other_w12_stage9 := by decide +kernel
private theorem other_w12_stage9_0 : pluckerChunk 123 37 37 15 160 15 19 cML_other_w12_stage9 rIL_other_w12_stage9 368 26 171 0 0 = (167489, 2988460) := by decide +kernel
private theorem other_w12_stage9_1 : pluckerChunk 123 37 37 15 160 15 19 cML_other_w12_stage9 rIL_other_w12_stage9 368 26 145 167489 2988460 = (866877, 19896762) := by decide +kernel
private theorem other_w12_stage9_2 : pluckerChunk 123 37 37 15 160 15 19 cML_other_w12_stage9 rIL_other_w12_stage9 368 26 119 866877 19896762 = (1420963, 45899518) := by decide +kernel
private theorem other_w12_stage9_3 : pluckerChunk 123 37 37 15 160 15 19 cML_other_w12_stage9 rIL_other_w12_stage9 368 26 93 1420963 45899518 = (1726281, 68001754) := by decide +kernel
private theorem other_w12_stage9_4 : pluckerChunk 123 37 37 15 160 15 19 cML_other_w12_stage9 rIL_other_w12_stage9 368 26 67 1726281 68001754 = (1797402, 74791603) := by decide +kernel
private theorem other_w12_stage9_5 : pluckerChunk 123 37 37 15 160 15 19 cML_other_w12_stage9 rIL_other_w12_stage9 368 26 41 1797402 74791603 = (1797402, 74791603) := by decide +kernel
private theorem other_w12_stage9_6 : pluckerChunk 123 37 37 15 160 15 19 cML_other_w12_stage9 rIL_other_w12_stage9 368 26 15 1797402 74791603 = (1797402, 74791603) := by decide +kernel
private theorem other_w12_stage9_7 : pluckerChunk 123 37 37 15 160 15 19 cML_other_w12_stage9 rIL_other_w12_stage9 368 15 0 1797402 74791603 = (1797402, 74791603) := by decide +kernel
private theorem other_w12_stage9 : pluckerUGFast 123 37 37 15 160 15 = (1797402, 74791603) := by
  apply pluckerUGFast_of_chunk cMF_other_w12_stage9 root_other_w12_stage9 cm_other_w12_stage9 rl_other_w12_stage9
  rw [show 37 + 160 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage9_0]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage9_1]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage9_2]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage9_3]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage9_4]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage9_5]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, other_w12_stage9_6]
  exact other_w12_stage9_7
theorem w12_stage9 : skewCheck 2901 3000 25000 15 ⟨90,123,37,37,15,10,120⟩ = true :=
  skewCheck_of_vals stats_w12_stage9 rank_w12_stage9 other_w12_stage9 ug_w12_stage9 (by decide +kernel)

theorem w12_window_dimensions : windowCheck win704012 = true :=
  windowCheck_of_rows (W := win704012) (by decide) (by decide) (by decide) r0 r0 r0 r0 r0 r0 r6 r7 r8 r9 r10 r10

#print axioms w12_window_dimensions

end Koala7000.MiddleBanks
