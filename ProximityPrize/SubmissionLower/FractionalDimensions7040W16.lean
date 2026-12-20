import ProximityPrize.SubmissionLower.FractionalDimensions7040W15
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704016 : WindowCert :=
  { lo := 3281, hi := 3349
    ones := ![
    ⟨195,265,86,86,40,2,159498⟩,
    ⟨195,265,86,86,40,2,159498⟩,
    ⟨195,265,86,86,40,2,159498⟩,
    ⟨195,265,86,86,40,2,159498⟩,
    ⟨195,265,86,86,40,2,159498⟩,
    ⟨195,265,86,86,40,2,159498⟩,
    ⟨299,406,134,134,64,7,17419⟩,
    ⟨309,420,137,137,66,8,212984⟩,
    ⟨327,444,146,145,69,9,587017⟩,
    ⟨334,454,148,146,70,4,1994⟩]
    h0 := ⟨54,74,24,24,11,1,61⟩
    h1 := ⟨54,74,24,24,11,1,61⟩
    mI := 0
    skI := ⟨64,203,65,65,30,169,1⟩
    mT := 0
    skT := ⟨64,202,69,69,32,188,1⟩
    mU := 0
    skU := ⟨64,202,69,69,32,188,1⟩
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
private def rIL_ug_r0 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797, 1840, 1883]
private theorem cMF_ug_r0 : cFastB 86 86 40 351 86 86 = 1927 := by decide +kernel
private theorem root_ug_r0 : Nat.sqrt 1927 = 43 := by decide +kernel
private theorem cm_ug_r0 : buildCMid 86 86 40 351 (nmin (265 + 1) 86) 0 = cML_ug_r0 := by decide +kernel
private theorem rl_ug_r0 : buildRInf 2 1927 200 1 = rIL_ug_r0 := by decide +kernel
private theorem ug_r0_0 : pluckerChunk 265 86 86 40 351 2 43 cML_ug_r0 rIL_ug_r0 1927 26 411 0 0 = (435484, 2101168) := by decide +kernel
private theorem ug_r0_1 : pluckerChunk 265 86 86 40 351 2 43 cML_ug_r0 rIL_ug_r0 1927 26 385 435484 2101168 = (3060288, 21470667) := by decide +kernel
private theorem ug_r0_2 : pluckerChunk 265 86 86 40 351 2 43 cML_ug_r0 rIL_ug_r0 1927 26 359 3060288 21470667 = (9546329, 88217072) := by decide +kernel
private theorem ug_r0_3 : pluckerChunk 265 86 86 40 351 2 43 cML_ug_r0 rIL_ug_r0 1927 26 333 9546329 88217072 = (19697634, 242290786) := by decide +kernel
private theorem ug_r0_4 : pluckerChunk 265 86 86 40 351 2 43 cML_ug_r0 rIL_ug_r0 1927 26 307 19697634 242290786 = (29425184, 522782666) := by decide +kernel
private theorem ug_r0_5 : pluckerChunk 265 86 86 40 351 2 43 cML_ug_r0 rIL_ug_r0 1927 26 281 29425184 522782666 = (38098238, 951529954) := by decide +kernel
private theorem ug_r0_6 : pluckerChunk 265 86 86 40 351 2 43 cML_ug_r0 rIL_ug_r0 1927 26 255 38098238 951529954 = (45509178, 1502802935) := by decide +kernel
private theorem ug_r0_7 : pluckerChunk 265 86 86 40 351 2 43 cML_ug_r0 rIL_ug_r0 1927 26 229 45509178 1502802935 = (51617865, 2115057071) := by decide +kernel
private theorem ug_r0_8 : pluckerChunk 265 86 86 40 351 2 43 cML_ug_r0 rIL_ug_r0 1927 26 203 51617865 2115057071 = (56423900, 2720602583) := by decide +kernel
private theorem ug_r0_9 : pluckerChunk 265 86 86 40 351 2 43 cML_ug_r0 rIL_ug_r0 1927 26 177 56423900 2720602583 = (59927283, 3251701567) := by decide +kernel
private theorem ug_r0_10 : pluckerChunk 265 86 86 40 351 2 43 cML_ug_r0 rIL_ug_r0 1927 26 151 59927283 3251701567 = (62138189, 3642566573) := by decide +kernel
private theorem ug_r0_11 : pluckerChunk 265 86 86 40 351 2 43 cML_ug_r0 rIL_ug_r0 1927 26 125 62138189 3642566573 = (63191813, 3854943037) := by decide +kernel
private theorem ug_r0_12 : pluckerChunk 265 86 86 40 351 2 43 cML_ug_r0 rIL_ug_r0 1927 26 99 63191813 3854943037 = (63448433, 3913054852) := by decide +kernel
private theorem ug_r0_13 : pluckerChunk 265 86 86 40 351 2 43 cML_ug_r0 rIL_ug_r0 1927 26 73 63448433 3913054852 = (63452049, 3913968227) := by decide +kernel
private theorem ug_r0_14 : pluckerChunk 265 86 86 40 351 2 43 cML_ug_r0 rIL_ug_r0 1927 26 47 63452049 3913968227 = (63452049, 3913968227) := by decide +kernel
private theorem ug_r0_15 : pluckerChunk 265 86 86 40 351 2 43 cML_ug_r0 rIL_ug_r0 1927 26 21 63452049 3913968227 = (63452049, 3913968227) := by decide +kernel
private theorem ug_r0_16 : pluckerChunk 265 86 86 40 351 2 43 cML_ug_r0 rIL_ug_r0 1927 21 0 63452049 3913968227 = (63452049, 3913968227) := by decide +kernel
private theorem ug_r0 : pluckerUGFast 265 86 86 40 351 2 = (63452049, 3913968227) := by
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
private theorem r0 : rowCheck 3281 3349 1 ⟨195,265,86,86,40,2,159498⟩ = true :=
  rowCheck_of_vals stats_r0 rank_r0 ug_r0 (by decide +kernel)

private theorem stats_r6 : triStatsFast 406 134 134 64 = (1569100, 369310760, 136219720) := by decide +kernel
private theorem rank_r6_0 : triRankChunk 299 134 134 64 70 337 0 = 1283664 := by decide +kernel
private theorem rank_r6_1 : triRankChunk 299 134 134 64 70 267 1283664 = 9746625 := by decide +kernel
private theorem rank_r6_2 : triRankChunk 299 134 134 64 70 197 9746625 = 33103434 := by decide +kernel
private theorem rank_r6_3 : triRankChunk 299 134 134 64 70 127 33103434 = 77525878 := by decide +kernel
private theorem rank_r6_4 : triRankChunk 299 134 134 64 70 57 77525878 = 127039027 := by decide +kernel
private theorem rank_r6_5 : triRankChunk 299 134 134 64 57 0 127039027 = 135393840 := by decide +kernel
private theorem rank_r6 : triRankFastB 299 406 134 134 64 = 135393840 := by
  apply triRankFastB_of_chunk
  rw [show 406 + 1 = 70 + 337 by decide, triRankChunk_add, Nat.zero_add, rank_r6_0]
  rw [show 337 = 70 + 267 by decide, triRankChunk_add, Nat.zero_add, rank_r6_1]
  rw [show 267 = 70 + 197 by decide, triRankChunk_add, Nat.zero_add, rank_r6_2]
  rw [show 197 = 70 + 127 by decide, triRankChunk_add, Nat.zero_add, rank_r6_3]
  rw [show 127 = 70 + 57 by decide, triRankChunk_add, Nat.zero_add, rank_r6_4]
  exact rank_r6_5
private def cML_ug_r6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2210, 2275, 2340, 2405, 2470, 2535, 2599, 2662, 2724, 2785, 2845, 2904, 2962, 3019, 3075, 3130, 3184, 3237, 3289, 3340, 3390, 3439, 3487, 3534, 3580, 3625, 3669, 3712, 3754, 3795, 3835, 3874, 3912, 3949, 3985, 4020, 4054, 4087, 4119, 4150, 4180, 4209, 4237, 4264, 4290, 4315, 4339, 4362, 4384, 4405, 4425, 4444, 4462, 4479, 4495, 4510, 4524, 4537, 4549, 4560, 4570, 4579, 4587, 4594, 4600, 4605, 4609, 4612, 4614]
private def rIL_ug_r6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317, 2366, 2416, 2466, 2517, 2568, 2620, 2672, 2725, 2778, 2832, 2886, 2941, 2996, 3052, 3108, 3165, 3222, 3280, 3338, 3397, 3456, 3516, 3576, 3637, 3698, 3760, 3822, 3885, 3948, 4012, 4076, 4141, 4206, 4272, 4338, 4405, 4472, 4540, 4608]
private theorem cMF_ug_r6 : cFastB 134 134 64 540 134 134 = 4615 := by decide +kernel
private theorem root_ug_r6 : Nat.sqrt 4615 = 67 := by decide +kernel
private theorem cm_ug_r6 : buildCMid 134 134 64 540 (nmin (406 + 1) 134) 0 = cML_ug_r6 := by decide +kernel
private theorem rl_ug_r6 : buildRInf 7 4615 200 1 = rIL_ug_r6 := by decide +kernel
private theorem ug_r6_0 : pluckerChunk 406 134 134 64 540 7 67 cML_ug_r6 rIL_ug_r6 4615 26 648 0 0 = (670628, 6586236) := by decide +kernel
private theorem ug_r6_1 : pluckerChunk 406 134 134 64 540 7 67 cML_ug_r6 rIL_ug_r6 4615 26 622 670628 6586236 = (4794696, 57532371) := by decide +kernel
private theorem ug_r6_2 : pluckerChunk 406 134 134 64 540 7 67 cML_ug_r6 rIL_ug_r6 4615 26 596 4794696 57532371 = (15239289, 216405093) := by decide +kernel
private theorem ug_r6_3 : pluckerChunk 406 134 134 64 540 7 67 cML_ug_r6 rIL_ug_r6 4615 26 570 15239289 216405093 = (34452597, 565756821) := by decide +kernel
private theorem ug_r6_4 : pluckerChunk 406 134 134 64 540 7 67 cML_ug_r6 rIL_ug_r6 4615 26 544 34452597 565756821 = (64463916, 1203054830) := by decide +kernel
private theorem ug_r6_5 : pluckerChunk 406 134 134 64 540 7 67 cML_ug_r6 rIL_ug_r6 4615 26 518 64463916 1203054830 = (101843976, 2230574131) := by decide +kernel
private theorem ug_r6_6 : pluckerChunk 406 134 134 64 540 7 67 cML_ug_r6 rIL_ug_r6 4615 26 492 101843976 2230574131 = (137619934, 3735568407) := by decide +kernel
private theorem ug_r6_7 : pluckerChunk 406 134 134 64 540 7 67 cML_ug_r6 rIL_ug_r6 4615 26 466 137619934 3735568407 = (171047980, 5782953755) := by decide +kernel
private theorem ug_r6_8 : pluckerChunk 406 134 134 64 540 7 67 cML_ug_r6 rIL_ug_r6 4615 26 440 171047980 5782953755 = (201673921, 8364678304) := by decide +kernel
private theorem ug_r6_9 : pluckerChunk 406 134 134 64 540 7 67 cML_ug_r6 rIL_ug_r6 4615 26 414 201673921 8364678304 = (229250401, 11385796587) := by decide +kernel
private theorem ug_r6_10 : pluckerChunk 406 134 134 64 540 7 67 cML_ug_r6 rIL_ug_r6 4615 26 388 229250401 11385796587 = (253708952, 14698834484) := by decide +kernel
private theorem ug_r6_11 : pluckerChunk 406 134 134 64 540 7 67 cML_ug_r6 rIL_ug_r6 4615 26 362 253708952 14698834484 = (275047763, 18141892193) := by decide +kernel
private theorem ug_r6_12 : pluckerChunk 406 134 134 64 540 7 67 cML_ug_r6 rIL_ug_r6 4615 26 336 275047763 18141892193 = (293266834, 21552743234) := by decide +kernel
private theorem ug_r6_13 : pluckerChunk 406 134 134 64 540 7 67 cML_ug_r6 rIL_ug_r6 4615 26 310 293266834 21552743234 = (308366165, 24769161127) := by decide +kernel
private theorem ug_r6_14 : pluckerChunk 406 134 134 64 540 7 67 cML_ug_r6 rIL_ug_r6 4615 26 284 308366165 24769161127 = (320345756, 27628919392) := by decide +kernel
private theorem ug_r6_15 : pluckerChunk 406 134 134 64 540 7 67 cML_ug_r6 rIL_ug_r6 4615 26 258 320345756 27628919392 = (329210497, 29971155733) := by decide +kernel
private theorem ug_r6_16 : pluckerChunk 406 134 134 64 540 7 67 cML_ug_r6 rIL_ug_r6 4615 26 232 329210497 29971155733 = (335093348, 31674225416) := by decide +kernel
private theorem ug_r6_17 : pluckerChunk 406 134 134 64 540 7 67 cML_ug_r6 rIL_ug_r6 4615 26 206 335093348 31674225416 = (338387119, 32711537797) := by decide +kernel
private theorem ug_r6_18 : pluckerChunk 406 134 134 64 540 7 67 cML_ug_r6 rIL_ug_r6 4615 26 180 338387119 32711537797 = (339715758, 33165166545) := by decide +kernel
private theorem ug_r6_19 : pluckerChunk 406 134 134 64 540 7 67 cML_ug_r6 rIL_ug_r6 4615 26 154 339715758 33165166545 = (339931701, 33244874901) := by decide +kernel
private theorem ug_r6_20 : pluckerChunk 406 134 134 64 540 7 67 cML_ug_r6 rIL_ug_r6 4615 26 128 339931701 33244874901 = (339931708, 33244877734) := by decide +kernel
private theorem ug_r6_21 : pluckerChunk 406 134 134 64 540 7 67 cML_ug_r6 rIL_ug_r6 4615 26 102 339931708 33244877734 = (339931708, 33244877734) := by decide +kernel
private theorem ug_r6_22 : pluckerChunk 406 134 134 64 540 7 67 cML_ug_r6 rIL_ug_r6 4615 26 76 339931708 33244877734 = (339931708, 33244877734) := by decide +kernel
private theorem ug_r6_23 : pluckerChunk 406 134 134 64 540 7 67 cML_ug_r6 rIL_ug_r6 4615 26 50 339931708 33244877734 = (339931708, 33244877734) := by decide +kernel
private theorem ug_r6_24 : pluckerChunk 406 134 134 64 540 7 67 cML_ug_r6 rIL_ug_r6 4615 26 24 339931708 33244877734 = (339931708, 33244877734) := by decide +kernel
private theorem ug_r6_25 : pluckerChunk 406 134 134 64 540 7 67 cML_ug_r6 rIL_ug_r6 4615 24 0 339931708 33244877734 = (339931708, 33244877734) := by decide +kernel
private theorem ug_r6 : pluckerUGFast 406 134 134 64 540 7 = (339931708, 33244877734) := by
  apply pluckerUGFast_of_chunk cMF_ug_r6 root_ug_r6 cm_ug_r6 rl_ug_r6
  rw [show 134 + 540 = 26 + 648 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_0]
  rw [show 648 = 26 + 622 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_1]
  rw [show 622 = 26 + 596 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_2]
  rw [show 596 = 26 + 570 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_3]
  rw [show 570 = 26 + 544 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_4]
  rw [show 544 = 26 + 518 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_5]
  rw [show 518 = 26 + 492 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_6]
  rw [show 492 = 26 + 466 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_7]
  rw [show 466 = 26 + 440 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_8]
  rw [show 440 = 26 + 414 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_9]
  rw [show 414 = 26 + 388 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_10]
  rw [show 388 = 26 + 362 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_11]
  rw [show 362 = 26 + 336 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_12]
  rw [show 336 = 26 + 310 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_13]
  rw [show 310 = 26 + 284 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_14]
  rw [show 284 = 26 + 258 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_15]
  rw [show 258 = 26 + 232 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_16]
  rw [show 232 = 26 + 206 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_17]
  rw [show 206 = 26 + 180 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_18]
  rw [show 180 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_19]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_20]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_21]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_22]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_23]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_24]
  exact ug_r6_25
private theorem r6 : rowCheck 3281 3349 1 ⟨299,406,134,134,64,7,17419⟩ = true :=
  rowCheck_of_vals stats_r6 rank_r6 ug_r6 (by decide +kernel)

private theorem stats_r7 : triStatsFast 420 137 137 66 = (1700460, 413393484, 151043058) := by decide +kernel
private theorem rank_r7_0 : triRankChunk 309 137 137 66 70 351 0 = 1236829 := by decide +kernel
private theorem rank_r7_1 : triRankChunk 309 137 137 66 70 281 1236829 = 9627550 := by decide +kernel
private theorem rank_r7_2 : triRankChunk 309 137 137 66 70 211 9627550 = 33061080 := by decide +kernel
private theorem rank_r7_3 : triRankChunk 309 137 137 66 70 141 33061080 = 78178579 := by decide +kernel
private theorem rank_r7_4 : triRankChunk 309 137 137 66 70 71 78178579 = 135783236 := by decide +kernel
private theorem rank_r7_5 : triRankChunk 309 137 137 66 70 1 135783236 = 151731406 := by decide +kernel
private theorem rank_r7_6 : triRankChunk 309 137 137 66 1 0 151731406 = 151731715 := by decide +kernel
private theorem rank_r7 : triRankFastB 309 420 137 137 66 = 151731715 := by
  apply triRankFastB_of_chunk
  rw [show 420 + 1 = 70 + 351 by decide, triRankChunk_add, Nat.zero_add, rank_r7_0]
  rw [show 351 = 70 + 281 by decide, triRankChunk_add, Nat.zero_add, rank_r7_1]
  rw [show 281 = 70 + 211 by decide, triRankChunk_add, Nat.zero_add, rank_r7_2]
  rw [show 211 = 70 + 141 by decide, triRankChunk_add, Nat.zero_add, rank_r7_3]
  rw [show 141 = 70 + 71 by decide, triRankChunk_add, Nat.zero_add, rank_r7_4]
  rw [show 71 = 70 + 1 by decide, triRankChunk_add, Nat.zero_add, rank_r7_5]
  exact rank_r7_6
private def cML_ug_r7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2345, 2412, 2479, 2546, 2613, 2679, 2744, 2808, 2871, 2933, 2994, 3054, 3113, 3171, 3228, 3284, 3339, 3393, 3446, 3498, 3549, 3599, 3648, 3696, 3743, 3789, 3834, 3878, 3921, 3963, 4004, 4044, 4083, 4121, 4158, 4194, 4229, 4263, 4296, 4328, 4359, 4389, 4418, 4446, 4473, 4499, 4524, 4548, 4571, 4593, 4614, 4634, 4653, 4671, 4688, 4704, 4719, 4733, 4746, 4758, 4769, 4779, 4788, 4796, 4803, 4809, 4814, 4818, 4821, 4823]
private def rIL_ug_r7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198, 3256, 3314, 3373, 3432, 3492, 3552, 3613, 3674, 3736, 3798, 3861, 3924, 3988, 4052, 4117, 4182, 4248, 4314, 4381, 4448, 4516, 4584, 4653, 4722, 4792]
private theorem cMF_ug_r7 : cFastB 137 137 66 557 137 137 = 4824 := by decide +kernel
private theorem root_ug_r7 : Nat.sqrt 4824 = 69 := by decide +kernel
private theorem cm_ug_r7 : buildCMid 137 137 66 557 (nmin (420 + 1) 137) 0 = cML_ug_r7 := by decide +kernel
private theorem rl_ug_r7 : buildRInf 8 4824 200 1 = rIL_ug_r7 := by decide +kernel
private theorem ug_r7_0 : pluckerChunk 420 137 137 66 557 8 69 cML_ug_r7 rIL_ug_r7 4824 26 668 0 0 = (693105, 7499925) := by decide +kernel
private theorem ug_r7_1 : pluckerChunk 420 137 137 66 557 8 69 cML_ug_r7 rIL_ug_r7 4824 26 642 693105 7499925 = (4960485, 64477293) := by decide +kernel
private theorem ug_r7_2 : pluckerChunk 420 137 137 66 557 8 69 cML_ug_r7 rIL_ug_r7 4824 26 616 4960485 64477293 = (15783469, 239879245) := by decide +kernel
private theorem ug_r7_3 : pluckerChunk 420 137 137 66 557 8 69 cML_ug_r7 rIL_ug_r7 4824 26 590 15783469 239879245 = (35724491, 622209877) := by decide +kernel
private theorem ug_r7_4 : pluckerChunk 420 137 137 66 557 8 69 cML_ug_r7 rIL_ug_r7 4824 26 564 35724491 622209877 = (66927091, 1315459353) := by decide +kernel
private theorem ug_r7_5 : pluckerChunk 420 137 137 66 557 8 69 cML_ug_r7 rIL_ug_r7 4824 26 538 66927091 1315459353 = (107187239, 2430248093) := by decide +kernel
private theorem ug_r7_6 : pluckerChunk 420 137 137 66 557 8 69 cML_ug_r7 rIL_ug_r7 4824 26 512 107187239 2430248093 = (146189181, 4060937392) := by decide +kernel
private theorem ug_r7_7 : pluckerChunk 420 137 137 66 557 8 69 cML_ug_r7 rIL_ug_r7 4824 26 486 146189181 4060937392 = (182776521, 6281358123) := by decide +kernel
private theorem ug_r7_8 : pluckerChunk 420 137 137 66 557 8 69 cML_ug_r7 rIL_ug_r7 4824 26 460 182776521 6281358123 = (216470679, 9093257838) := by decide +kernel
private theorem ug_r7_9 : pluckerChunk 420 137 137 66 557 8 69 cML_ug_r7 rIL_ug_r7 4824 26 434 216470679 9093257838 = (246997487, 12406616949) := by decide +kernel
private theorem ug_r7_10 : pluckerChunk 420 137 137 66 557 8 69 cML_ug_r7 rIL_ug_r7 4824 26 408 246997487 12406616949 = (274267301, 16072502419) := by decide +kernel
private theorem ug_r7_11 : pluckerChunk 420 137 137 66 557 8 69 cML_ug_r7 rIL_ug_r7 4824 26 382 274267301 16072502419 = (298276091, 19922120633) := by decide +kernel
private theorem ug_r7_12 : pluckerChunk 420 137 137 66 557 8 69 cML_ug_r7 rIL_ug_r7 4824 26 356 298276091 19922120633 = (319023857, 23785898343) := by decide +kernel
private theorem ug_r7_13 : pluckerChunk 420 137 137 66 557 8 69 cML_ug_r7 rIL_ug_r7 4824 26 330 319023857 23785898343 = (336510599, 27494262301) := by decide +kernel
private theorem ug_r7_14 : pluckerChunk 420 137 137 66 557 8 69 cML_ug_r7 rIL_ug_r7 4824 26 304 336510599 27494262301 = (350736317, 30877639259) := by decide +kernel
private theorem ug_r7_15 : pluckerChunk 420 137 137 66 557 8 69 cML_ug_r7 rIL_ug_r7 4824 26 278 350736317 30877639259 = (361701027, 33766460417) := by decide +kernel
private theorem ug_r7_16 : pluckerChunk 420 137 137 66 557 8 69 cML_ug_r7 rIL_ug_r7 4824 26 252 361701027 33766460417 = (369446451, 36003801956) := by decide +kernel
private theorem ug_r7_17 : pluckerChunk 420 137 137 66 557 8 69 cML_ug_r7 rIL_ug_r7 4824 26 226 369446451 36003801956 = (374250107, 37513006224) := by decide +kernel
private theorem ug_r7_18 : pluckerChunk 420 137 137 66 557 8 69 cML_ug_r7 rIL_ug_r7 4824 26 200 374250107 37513006224 = (376639260, 38325404176) := by decide +kernel
private theorem ug_r7_19 : pluckerChunk 420 137 137 66 557 8 69 cML_ug_r7 rIL_ug_r7 4824 26 174 376639260 38325404176 = (377369678, 38593836196) := by decide +kernel
private theorem ug_r7_20 : pluckerChunk 420 137 137 66 557 8 69 cML_ug_r7 rIL_ug_r7 4824 26 148 377369678 38593836196 = (377411682, 38610456691) := by decide +kernel
private theorem ug_r7_21 : pluckerChunk 420 137 137 66 557 8 69 cML_ug_r7 rIL_ug_r7 4824 26 122 377411682 38610456691 = (377411682, 38610456691) := by decide +kernel
private theorem ug_r7_22 : pluckerChunk 420 137 137 66 557 8 69 cML_ug_r7 rIL_ug_r7 4824 26 96 377411682 38610456691 = (377411682, 38610456691) := by decide +kernel
private theorem ug_r7_23 : pluckerChunk 420 137 137 66 557 8 69 cML_ug_r7 rIL_ug_r7 4824 26 70 377411682 38610456691 = (377411682, 38610456691) := by decide +kernel
private theorem ug_r7_24 : pluckerChunk 420 137 137 66 557 8 69 cML_ug_r7 rIL_ug_r7 4824 26 44 377411682 38610456691 = (377411682, 38610456691) := by decide +kernel
private theorem ug_r7_25 : pluckerChunk 420 137 137 66 557 8 69 cML_ug_r7 rIL_ug_r7 4824 26 18 377411682 38610456691 = (377411682, 38610456691) := by decide +kernel
private theorem ug_r7_26 : pluckerChunk 420 137 137 66 557 8 69 cML_ug_r7 rIL_ug_r7 4824 18 0 377411682 38610456691 = (377411682, 38610456691) := by decide +kernel
private theorem ug_r7 : pluckerUGFast 420 137 137 66 557 8 = (377411682, 38610456691) := by
  apply pluckerUGFast_of_chunk cMF_ug_r7 root_ug_r7 cm_ug_r7 rl_ug_r7
  rw [show 137 + 557 = 26 + 668 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_0]
  rw [show 668 = 26 + 642 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_1]
  rw [show 642 = 26 + 616 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_2]
  rw [show 616 = 26 + 590 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_3]
  rw [show 590 = 26 + 564 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_4]
  rw [show 564 = 26 + 538 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_5]
  rw [show 538 = 26 + 512 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_6]
  rw [show 512 = 26 + 486 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_7]
  rw [show 486 = 26 + 460 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_8]
  rw [show 460 = 26 + 434 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_9]
  rw [show 434 = 26 + 408 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_10]
  rw [show 408 = 26 + 382 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_11]
  rw [show 382 = 26 + 356 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_12]
  rw [show 356 = 26 + 330 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_13]
  rw [show 330 = 26 + 304 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_14]
  rw [show 304 = 26 + 278 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_15]
  rw [show 278 = 26 + 252 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_16]
  rw [show 252 = 26 + 226 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_17]
  rw [show 226 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_18]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_19]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_20]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_21]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_22]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_23]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_24]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_25]
  exact ug_r7_26
private theorem r7 : rowCheck 3281 3349 1 ⟨309,420,137,137,66,8,212984⟩ = true :=
  rowCheck_of_vals stats_r7 rank_r7 ug_r7 (by decide +kernel)

private theorem stats_r8 : triStatsFast 444 146 145 69 = (2030821, 522457910, 192043276) := by decide +kernel
private theorem rank_r8_0 : triRankChunk 327 146 145 69 70 375 0 = 1393417 := by decide +kernel
private theorem rank_r8_1 : triRankChunk 327 146 145 69 70 305 1393417 = 10479145 := by decide +kernel
private theorem rank_r8_2 : triRankChunk 327 146 145 69 70 235 10479145 = 35656180 := by decide +kernel
private theorem rank_r8_3 : triRankChunk 327 146 145 69 70 165 35656180 = 84509254 := by decide +kernel
private theorem rank_r8_4 : triRankChunk 327 146 145 69 70 95 84509254 = 154848479 := by decide +kernel
private theorem rank_r8_5 : triRankChunk 327 146 145 69 70 25 154848479 = 190834286 := by decide +kernel
private theorem rank_r8_6 : triRankChunk 327 146 145 69 25 0 190834286 = 191738111 := by decide +kernel
private theorem rank_r8 : triRankFastB 327 444 146 145 69 = 191738111 := by
  apply triRankFastB_of_chunk
  rw [show 444 + 1 = 70 + 375 by decide, triRankChunk_add, Nat.zero_add, rank_r8_0]
  rw [show 375 = 70 + 305 by decide, triRankChunk_add, Nat.zero_add, rank_r8_1]
  rw [show 305 = 70 + 235 by decide, triRankChunk_add, Nat.zero_add, rank_r8_2]
  rw [show 235 = 70 + 165 by decide, triRankChunk_add, Nat.zero_add, rank_r8_3]
  rw [show 165 = 70 + 95 by decide, triRankChunk_add, Nat.zero_add, rank_r8_4]
  rw [show 95 = 70 + 25 by decide, triRankChunk_add, Nat.zero_add, rank_r8_5]
  exact rank_r8_6
private def cML_ug_r8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2485, 2555, 2625, 2695, 2765, 2835, 2905, 2975, 3045, 3114, 3182, 3249, 3315, 3380, 3444, 3507, 3569, 3630, 3690, 3749, 3807, 3864, 3920, 3975, 4029, 4082, 4134, 4185, 4235, 4284, 4332, 4379, 4425, 4470, 4514, 4557, 4599, 4640, 4680, 4719, 4757, 4794, 4830, 4865, 4899, 4932, 4964, 4995, 5025, 5054, 5082, 5109, 5135, 5160, 5184, 5207, 5229, 5250, 5270, 5289, 5307, 5324, 5340, 5355, 5369, 5382, 5394, 5405, 5415, 5424, 5432, 5439, 5445, 5450, 5454, 5457]
private def rIL_ug_r8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354, 4421, 4489, 4557, 4626, 4695, 4765, 4835, 4906, 4977, 5049, 5121, 5194, 5267, 5341, 5415]
private theorem cMF_ug_r8 : cFastB 146 145 69 590 145 146 = 5459 := by decide +kernel
private theorem root_ug_r8 : Nat.sqrt 5459 = 73 := by decide +kernel
private theorem cm_ug_r8 : buildCMid 146 145 69 590 (nmin (444 + 1) 145) 0 = cML_ug_r8 := by decide +kernel
private theorem rl_ug_r8 : buildRInf 9 5459 200 1 = rIL_ug_r8 := by decide +kernel
private theorem ug_r8_0 : pluckerChunk 444 146 145 69 590 9 73 cML_ug_r8 rIL_ug_r8 5459 26 710 0 0 = (732872, 8662828) := by decide +kernel
private theorem ug_r8_1 : pluckerChunk 444 146 145 69 590 9 73 cML_ug_r8 rIL_ug_r8 5459 26 684 732872 8662828 = (5253804, 73535343) := by decide +kernel
private theorem ug_r8_2 : pluckerChunk 444 146 145 69 590 9 73 cML_ug_r8 rIL_ug_r8 5459 26 658 5253804 73535343 = (16746249, 271194867) := by decide +kernel
private theorem ug_r8_3 : pluckerChunk 444 146 145 69 590 9 73 cML_ug_r8 rIL_ug_r8 5459 26 632 16746249 271194867 = (37974765, 699108531) := by decide +kernel
private theorem ug_r8_4 : pluckerChunk 444 146 145 69 590 9 73 cML_ug_r8 rIL_ug_r8 5459 26 606 37974765 699108531 = (71285016, 1471562366) := by decide +kernel
private theorem ug_r8_5 : pluckerChunk 444 146 145 69 590 9 73 cML_ug_r8 rIL_ug_r8 5459 26 580 71285016 1471562366 = (117397778, 2714198546) := by decide +kernel
private theorem ug_r8_6 : pluckerChunk 444 146 145 69 590 9 73 cML_ug_r8 rIL_ug_r8 5459 26 554 117397778 2714198546 = (164799766, 4538477582) := by decide +kernel
private theorem ug_r8_7 : pluckerChunk 444 146 145 69 590 9 73 cML_ug_r8 rIL_ug_r8 5459 26 528 164799766 4538477582 = (209713477, 7038402083) := by decide +kernel
private theorem ug_r8_8 : pluckerChunk 444 146 145 69 590 9 73 cML_ug_r8 rIL_ug_r8 5459 26 502 209713477 7038402083 = (251568069, 10255788091) := by decide +kernel
private theorem ug_r8_9 : pluckerChunk 444 146 145 69 590 9 73 cML_ug_r8 rIL_ug_r8 5459 26 476 251568069 10255788091 = (289966869, 14133378579) := by decide +kernel
private theorem ug_r8_10 : pluckerChunk 444 146 145 69 590 9 73 cML_ug_r8 rIL_ug_r8 5459 26 450 289966869 14133378579 = (324712579, 18532650126) := by decide +kernel
private theorem ug_r8_11 : pluckerChunk 444 146 145 69 590 9 73 cML_ug_r8 rIL_ug_r8 5459 26 424 324712579 18532650126 = (355768110, 23269901996) := by decide +kernel
private theorem ug_r8_12 : pluckerChunk 444 146 145 69 590 9 73 cML_ug_r8 rIL_ug_r8 5459 26 398 355768110 23269901996 = (383133357, 28153259098) := by decide +kernel
private theorem ug_r8_13 : pluckerChunk 444 146 145 69 590 9 73 cML_ug_r8 rIL_ug_r8 5459 26 372 383133357 28153259098 = (406808320, 32990826664) := by decide +kernel
private theorem ug_r8_14 : pluckerChunk 444 146 145 69 590 9 73 cML_ug_r8 rIL_ug_r8 5459 26 346 406808320 32990826664 = (426792999, 37590709926) := by decide +kernel
private theorem ug_r8_15 : pluckerChunk 444 146 145 69 590 9 73 cML_ug_r8 rIL_ug_r8 5459 26 320 426792999 37590709926 = (443087394, 41761014116) := by decide +kernel
private theorem ug_r8_16 : pluckerChunk 444 146 145 69 590 9 73 cML_ug_r8 rIL_ug_r8 5459 26 294 443087394 41761014116 = (455691655, 45309888866) := by decide +kernel
private theorem ug_r8_17 : pluckerChunk 444 146 145 69 590 9 73 cML_ug_r8 rIL_ug_r8 5459 26 268 455691655 45309888866 = (464666802, 48065034544) := by decide +kernel
private theorem ug_r8_18 : pluckerChunk 444 146 145 69 590 9 73 cML_ug_r8 rIL_ug_r8 5459 26 242 464666802 48065034544 = (470336310, 49949385855) := by decide +kernel
private theorem ug_r8_19 : pluckerChunk 444 146 145 69 590 9 73 cML_ug_r8 rIL_ug_r8 5459 26 216 470336310 49949385855 = (473271398, 51001115413) := by decide +kernel
private theorem ug_r8_20 : pluckerChunk 444 146 145 69 590 9 73 cML_ug_r8 rIL_ug_r8 5459 26 190 473271398 51001115413 = (474271774, 51387205147) := by decide +kernel
private theorem ug_r8_21 : pluckerChunk 444 146 145 69 590 9 73 cML_ug_r8 rIL_ug_r8 5459 26 164 474271774 51387205147 = (474362334, 51424725654) := by decide +kernel
private theorem ug_r8_22 : pluckerChunk 444 146 145 69 590 9 73 cML_ug_r8 rIL_ug_r8 5459 26 138 474362334 51424725654 = (474362334, 51424725654) := by decide +kernel
private theorem ug_r8_23 : pluckerChunk 444 146 145 69 590 9 73 cML_ug_r8 rIL_ug_r8 5459 26 112 474362334 51424725654 = (474362334, 51424725654) := by decide +kernel
private theorem ug_r8_24 : pluckerChunk 444 146 145 69 590 9 73 cML_ug_r8 rIL_ug_r8 5459 26 86 474362334 51424725654 = (474362334, 51424725654) := by decide +kernel
private theorem ug_r8_25 : pluckerChunk 444 146 145 69 590 9 73 cML_ug_r8 rIL_ug_r8 5459 26 60 474362334 51424725654 = (474362334, 51424725654) := by decide +kernel
private theorem ug_r8_26 : pluckerChunk 444 146 145 69 590 9 73 cML_ug_r8 rIL_ug_r8 5459 26 34 474362334 51424725654 = (474362334, 51424725654) := by decide +kernel
private theorem ug_r8_27 : pluckerChunk 444 146 145 69 590 9 73 cML_ug_r8 rIL_ug_r8 5459 26 8 474362334 51424725654 = (474362334, 51424725654) := by decide +kernel
private theorem ug_r8_28 : pluckerChunk 444 146 145 69 590 9 73 cML_ug_r8 rIL_ug_r8 5459 8 0 474362334 51424725654 = (474362334, 51424725654) := by decide +kernel
private theorem ug_r8 : pluckerUGFast 444 146 145 69 590 9 = (474362334, 51424725654) := by
  apply pluckerUGFast_of_chunk cMF_ug_r8 root_ug_r8 cm_ug_r8 rl_ug_r8
  rw [show 146 + 590 = 26 + 710 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_0]
  rw [show 710 = 26 + 684 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_1]
  rw [show 684 = 26 + 658 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_2]
  rw [show 658 = 26 + 632 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_3]
  rw [show 632 = 26 + 606 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_4]
  rw [show 606 = 26 + 580 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_5]
  rw [show 580 = 26 + 554 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_6]
  rw [show 554 = 26 + 528 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_7]
  rw [show 528 = 26 + 502 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_8]
  rw [show 502 = 26 + 476 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_9]
  rw [show 476 = 26 + 450 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_10]
  rw [show 450 = 26 + 424 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_11]
  rw [show 424 = 26 + 398 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_12]
  rw [show 398 = 26 + 372 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_13]
  rw [show 372 = 26 + 346 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_14]
  rw [show 346 = 26 + 320 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_15]
  rw [show 320 = 26 + 294 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_16]
  rw [show 294 = 26 + 268 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_17]
  rw [show 268 = 26 + 242 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_18]
  rw [show 242 = 26 + 216 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_19]
  rw [show 216 = 26 + 190 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_20]
  rw [show 190 = 26 + 164 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_21]
  rw [show 164 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_22]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_23]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_24]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_25]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_26]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_27]
  exact ug_r8_28
private theorem r8 : rowCheck 3281 3349 1 ⟨327,444,146,145,69,9,587017⟩ = true :=
  rowCheck_of_vals stats_r8 rank_r8 ug_r8 (by decide +kernel)

private theorem stats_r9 : triStatsFast 454 148 146 70 = (2136106, 561261911, 204804565) := by decide +kernel
private theorem rank_r9_0 : triRankChunk 334 148 146 70 70 385 0 = 1338682 := by decide +kernel
private theorem rank_r9_1 : triRankChunk 334 148 146 70 70 315 1338682 = 10296908 := by decide +kernel
private theorem rank_r9_2 : triRankChunk 334 148 146 70 70 245 10296908 = 35378941 := by decide +kernel
private theorem rank_r9_3 : triRankChunk 334 148 146 70 70 175 35378941 = 84420976 := by decide +kernel
private theorem rank_r9_4 : triRankChunk 334 148 146 70 70 105 84420976 = 157672609 := by decide +kernel
private theorem rank_r9_5 : triRankChunk 334 148 146 70 70 35 157672609 = 203612664 := by decide +kernel
private theorem rank_r9_6 : triRankChunk 334 148 146 70 35 0 203612664 = 206009709 := by decide +kernel
private theorem rank_r9 : triRankFastB 334 454 148 146 70 = 206009709 := by
  apply triRankFastB_of_chunk
  rw [show 454 + 1 = 70 + 385 by decide, triRankChunk_add, Nat.zero_add, rank_r9_0]
  rw [show 385 = 70 + 315 by decide, triRankChunk_add, Nat.zero_add, rank_r9_1]
  rw [show 315 = 70 + 245 by decide, triRankChunk_add, Nat.zero_add, rank_r9_2]
  rw [show 245 = 70 + 175 by decide, triRankChunk_add, Nat.zero_add, rank_r9_3]
  rw [show 175 = 70 + 105 by decide, triRankChunk_add, Nat.zero_add, rank_r9_4]
  rw [show 105 = 70 + 35 by decide, triRankChunk_add, Nat.zero_add, rank_r9_5]
  exact rank_r9_6
private def cML_ug_r9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2415, 2485, 2556, 2627, 2698, 2769, 2840, 2911, 2982, 3053, 3124, 3194, 3263, 3331, 3398, 3464, 3529, 3593, 3656, 3718, 3779, 3839, 3898, 3956, 4013, 4069, 4124, 4178, 4231, 4283, 4334, 4384, 4433, 4481, 4528, 4574, 4619, 4663, 4706, 4748, 4789, 4829, 4868, 4906, 4943, 4979, 5014, 5048, 5081, 5113, 5144, 5174, 5203, 5231, 5258, 5284, 5309, 5333, 5356, 5378, 5399, 5419, 5438, 5456, 5473, 5489, 5504, 5518, 5531, 5543, 5554, 5564, 5573, 5581, 5588, 5594, 5599, 5603]
private def rIL_ug_r9 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570, 1610, 1651, 1692, 1734, 1776, 1819, 1862, 1906, 1950, 1995, 2040, 2086, 2132, 2179, 2226, 2274, 2322, 2371, 2420, 2470, 2520, 2571, 2622, 2674, 2726, 2779, 2832, 2886, 2940, 2995, 3050, 3106, 3162, 3219, 3276, 3334, 3392, 3451, 3510, 3570, 3630, 3691, 3752, 3814, 3876, 3939, 4002, 4066, 4130, 4195, 4260, 4326, 4392, 4459, 4526, 4594, 4662, 4731, 4800, 4870, 4940, 5011, 5082, 5154, 5226, 5299, 5372, 5446, 5520, 5595]
private theorem cMF_ug_r9 : cFastB 148 146 70 602 146 148 = 5606 := by decide +kernel
private theorem root_ug_r9 : Nat.sqrt 5606 = 74 := by decide +kernel
private theorem cm_ug_r9 : buildCMid 148 146 70 602 (nmin (454 + 1) 146) 0 = cML_ug_r9 := by decide +kernel
private theorem rl_ug_r9 : buildRInf 4 5606 200 1 = rIL_ug_r9 := by decide +kernel
private theorem ug_r9_0 : pluckerChunk 454 148 146 70 602 4 74 cML_ug_r9 rIL_ug_r9 5606 26 724 0 0 = (758807, 5175183) := by decide +kernel
private theorem ug_r9_1 : pluckerChunk 454 148 146 70 602 4 74 cML_ug_r9 rIL_ug_r9 5606 26 698 758807 5175183 = (5445099, 48982173) := by decide +kernel
private theorem ug_r9_2 : pluckerChunk 454 148 146 70 602 4 74 cML_ug_r9 rIL_ug_r9 5606 26 672 5445099 48982173 = (17374149, 194453787) := by decide +kernel
private theorem ug_r9_3 : pluckerChunk 454 148 146 70 602 4 74 cML_ug_r9 rIL_ug_r9 5606 26 646 17374149 194453787 = (39442335, 528749571) := by decide +kernel
private theorem ug_r9_4 : pluckerChunk 454 148 146 70 602 4 74 cML_ug_r9 rIL_ug_r9 5606 26 620 39442335 528749571 = (74127141, 1159084871) := by decide +kernel
private theorem ug_r9_5 : pluckerChunk 454 148 146 70 602 4 74 cML_ug_r9 rIL_ug_r9 5606 26 594 74127141 1159084871 = (122688744, 2208076498) := by decide +kernel
private theorem ug_r9_6 : pluckerChunk 454 148 146 70 602 4 74 cML_ug_r9 rIL_ug_r9 5606 26 568 122688744 2208076498 = (173774737, 3795397651) := by decide +kernel
private theorem ug_r9_7 : pluckerChunk 454 148 146 70 602 4 74 cML_ug_r9 rIL_ug_r9 5606 26 542 173774737 3795397651 = (222678411, 6031533843) := by decide +kernel
private theorem ug_r9_8 : pluckerChunk 454 148 146 70 602 4 74 cML_ug_r9 rIL_ug_r9 5606 26 516 222678411 6031533843 = (268798632, 9002795469) := by decide +kernel
private theorem ug_r9_9 : pluckerChunk 454 148 146 70 602 4 74 cML_ug_r9 rIL_ug_r9 5606 26 490 268798632 9002795469 = (311595594, 12721823686) := by decide +kernel
private theorem ug_r9_10 : pluckerChunk 454 148 146 70 602 4 74 cML_ug_r9 rIL_ug_r9 5606 26 464 311595594 12721823686 = (350735102, 17097799817) := by decide +kernel
private theorem ug_r9_11 : pluckerChunk 454 148 146 70 602 4 74 cML_ug_r9 rIL_ug_r9 5606 26 438 350735102 17097799817 = (386094972, 21964861965) := by decide +kernel
private theorem ug_r9_12 : pluckerChunk 454 148 146 70 602 4 74 cML_ug_r9 rIL_ug_r9 5606 26 412 386094972 21964861965 = (417665186, 27128098641) := by decide +kernel
private theorem ug_r9_13 : pluckerChunk 454 148 146 70 602 4 74 cML_ug_r9 rIL_ug_r9 5606 26 386 417665186 27128098641 = (445445744, 32390447733) := by decide +kernel
private theorem ug_r9_14 : pluckerChunk 454 148 146 70 602 4 74 cML_ug_r9 rIL_ug_r9 5606 26 360 445445744 32390447733 = (469436646, 37554847129) := by decide +kernel
private theorem ug_r9_15 : pluckerChunk 454 148 146 70 602 4 74 cML_ug_r9 rIL_ug_r9 5606 26 334 469436646 37554847129 = (489637892, 42424234717) := by decide +kernel
private theorem ug_r9_16 : pluckerChunk 454 148 146 70 602 4 74 cML_ug_r9 rIL_ug_r9 5606 26 308 489637892 42424234717 = (506049482, 46801548385) := by decide +kernel
private theorem ug_r9_17 : pluckerChunk 454 148 146 70 602 4 74 cML_ug_r9 rIL_ug_r9 5606 26 282 506049482 46801548385 = (518676612, 50491321193) := by decide +kernel
private theorem ug_r9_18 : pluckerChunk 454 148 146 70 602 4 74 cML_ug_r9 rIL_ug_r9 5606 26 256 518676612 50491321193 = (527636680, 53335867688) := by decide +kernel
private theorem ug_r9_19 : pluckerChunk 454 148 146 70 602 4 74 cML_ug_r9 rIL_ug_r9 5606 26 230 527636680 53335867688 = (533280461, 55270332122) := by decide +kernel
private theorem ug_r9_20 : pluckerChunk 454 148 146 70 602 4 74 cML_ug_r9 rIL_ug_r9 5606 26 204 533280461 55270332122 = (536187963, 56342334106) := by decide +kernel
private theorem ug_r9_21 : pluckerChunk 454 148 146 70 602 4 74 cML_ug_r9 rIL_ug_r9 5606 26 178 536187963 56342334106 = (537167682, 56730664178) := by decide +kernel
private theorem ug_r9_22 : pluckerChunk 454 148 146 70 602 4 74 cML_ug_r9 rIL_ug_r9 5606 26 152 537167682 56730664178 = (537252587, 56766731127) := by decide +kernel
private theorem ug_r9_23 : pluckerChunk 454 148 146 70 602 4 74 cML_ug_r9 rIL_ug_r9 5606 26 126 537252587 56766731127 = (537252587, 56766731127) := by decide +kernel
private theorem ug_r9_24 : pluckerChunk 454 148 146 70 602 4 74 cML_ug_r9 rIL_ug_r9 5606 26 100 537252587 56766731127 = (537252587, 56766731127) := by decide +kernel
private theorem ug_r9_25 : pluckerChunk 454 148 146 70 602 4 74 cML_ug_r9 rIL_ug_r9 5606 26 74 537252587 56766731127 = (537252587, 56766731127) := by decide +kernel
private theorem ug_r9_26 : pluckerChunk 454 148 146 70 602 4 74 cML_ug_r9 rIL_ug_r9 5606 26 48 537252587 56766731127 = (537252587, 56766731127) := by decide +kernel
private theorem ug_r9_27 : pluckerChunk 454 148 146 70 602 4 74 cML_ug_r9 rIL_ug_r9 5606 26 22 537252587 56766731127 = (537252587, 56766731127) := by decide +kernel
private theorem ug_r9_28 : pluckerChunk 454 148 146 70 602 4 74 cML_ug_r9 rIL_ug_r9 5606 22 0 537252587 56766731127 = (537252587, 56766731127) := by decide +kernel
private theorem ug_r9 : pluckerUGFast 454 148 146 70 602 4 = (537252587, 56766731127) := by
  apply pluckerUGFast_of_chunk cMF_ug_r9 root_ug_r9 cm_ug_r9 rl_ug_r9
  rw [show 148 + 602 = 26 + 724 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_0]
  rw [show 724 = 26 + 698 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_1]
  rw [show 698 = 26 + 672 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_2]
  rw [show 672 = 26 + 646 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_3]
  rw [show 646 = 26 + 620 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_4]
  rw [show 620 = 26 + 594 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_5]
  rw [show 594 = 26 + 568 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_6]
  rw [show 568 = 26 + 542 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_7]
  rw [show 542 = 26 + 516 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_8]
  rw [show 516 = 26 + 490 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_9]
  rw [show 490 = 26 + 464 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_10]
  rw [show 464 = 26 + 438 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_11]
  rw [show 438 = 26 + 412 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_12]
  rw [show 412 = 26 + 386 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_13]
  rw [show 386 = 26 + 360 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_14]
  rw [show 360 = 26 + 334 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_15]
  rw [show 334 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_16]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_17]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_18]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_19]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_20]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_21]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_22]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_23]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_24]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_25]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_26]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_27]
  exact ug_r9_28
private theorem r9 : rowCheck 3281 3349 1 ⟨334,454,148,146,70,4,1994⟩ = true :=
  rowCheck_of_vals stats_r9 rank_r9 ug_r9 (by decide +kernel)

private theorem stats_r10 : triStatsFast 74 24 24 11 = (10584, 452746, 162470) := by decide +kernel
private theorem rank_r10_0 : triRankChunk 54 24 24 11 70 5 0 = 164027 := by decide +kernel
private theorem rank_r10_1 : triRankChunk 54 24 24 11 5 0 164027 = 165812 := by decide +kernel
private theorem rank_r10 : triRankFastB 54 74 24 24 11 = 165812 := by
  apply triRankFastB_of_chunk
  rw [show 74 + 1 = 70 + 5 by decide, triRankChunk_add, Nat.zero_add, rank_r10_0]
  exact rank_r10_1
private def cML_ug_r10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 113, 123, 132, 140, 147, 153, 158, 162, 165, 167]
private def rIL_ug_r10 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166]
private theorem cMF_ug_r10 : cFastB 24 24 11 98 24 24 = 168 := by decide +kernel
private theorem root_ug_r10 : Nat.sqrt 168 = 12 := by decide +kernel
private theorem cm_ug_r10 : buildCMid 24 24 11 98 (nmin (74 + 1) 24) 0 = cML_ug_r10 := by decide +kernel
private theorem rl_ug_r10 : buildRInf 1 168 200 1 = rIL_ug_r10 := by decide +kernel
private theorem ug_r10_0 : pluckerChunk 74 24 24 11 98 1 12 cML_ug_r10 rIL_ug_r10 168 26 96 0 0 = (106120, 412674) := by decide +kernel
private theorem ug_r10_1 : pluckerChunk 74 24 24 11 98 1 12 cML_ug_r10 rIL_ug_r10 168 26 70 106120 412674 = (315457, 3376867) := by decide +kernel
private theorem ug_r10_2 : pluckerChunk 74 24 24 11 98 1 12 cML_ug_r10 rIL_ug_r10 168 26 44 315457 3376867 = (414733, 7116220) := by decide +kernel
private theorem ug_r10_3 : pluckerChunk 74 24 24 11 98 1 12 cML_ug_r10 rIL_ug_r10 168 26 18 414733 7116220 = (425512, 7738805) := by decide +kernel
private theorem ug_r10_4 : pluckerChunk 74 24 24 11 98 1 12 cML_ug_r10 rIL_ug_r10 168 18 0 425512 7738805 = (425512, 7738805) := by decide +kernel
private theorem ug_r10 : pluckerUGFast 74 24 24 11 98 1 = (425512, 7738805) := by
  apply pluckerUGFast_of_chunk cMF_ug_r10 root_ug_r10 cm_ug_r10 rl_ug_r10
  rw [show 24 + 98 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_0]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_1]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_2]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_3]
  exact ug_r10_4
private theorem r10 : rowCheck 3281 3349 2 ⟨54,74,24,24,11,1,61⟩ = true :=
  rowCheck_of_vals stats_r10 rank_r10 ug_r10 (by decide +kernel)

private theorem stats_w16_stage0 : triStatsFast 203 65 65 30 = (191394, 22431786, 8030860) := by decide +kernel
private theorem rank_w16_stage0_0 : triRankChunk 149 65 65 30 70 134 0 = 559098 := by decide +kernel
private theorem rank_w16_stage0_1 : triRankChunk 149 65 65 30 70 64 559098 = 4599680 := by decide +kernel
private theorem rank_w16_stage0_2 : triRankChunk 149 65 65 30 64 0 4599680 = 8263965 := by decide +kernel
private theorem rank_w16_stage0 : triRankFastB 149 203 65 65 30 = 8263965 := by
  apply triRankFastB_of_chunk
  rw [show 203 + 1 = 70 + 134 by decide, triRankChunk_add, Nat.zero_add, rank_w16_stage0_0]
  rw [show 134 = 70 + 64 by decide, triRankChunk_add, Nat.zero_add, rank_w16_stage0_1]
  exact rank_w16_stage0_2
private def cML_ug_w16_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 681, 710, 738, 765, 791, 816, 840, 863, 885, 906, 926, 945, 963, 980, 996, 1011, 1025, 1038, 1050, 1061, 1071, 1080, 1088, 1095, 1101, 1106, 1110, 1113, 1115]
private def rIL_ug_w16_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083]
private theorem cMF_ug_w16_stage0 : cFastB 65 65 30 268 65 65 = 1116 := by decide +kernel
private theorem root_ug_w16_stage0 : Nat.sqrt 1116 = 33 := by decide +kernel
private theorem cm_ug_w16_stage0 : buildCMid 65 65 30 268 (nmin (203 + 1) 65) 0 = cML_ug_w16_stage0 := by decide +kernel
private theorem rl_ug_w16_stage0 : buildRInf 59 1116 200 1 = rIL_ug_w16_stage0 := by decide +kernel
private theorem ug_w16_stage0_0 : pluckerChunk 203 65 65 30 268 59 33 cML_ug_w16_stage0 rIL_ug_w16_stage0 1116 26 307 0 0 = (229733, 14205512) := by decide +kernel
private theorem ug_w16_stage0_1 : pluckerChunk 203 65 65 30 268 59 33 cML_ug_w16_stage0 rIL_ug_w16_stage0 1116 26 281 229733 14205512 = (1542681, 98826288) := by decide +kernel
private theorem ug_w16_stage0_2 : pluckerChunk 203 65 65 30 268 59 33 cML_ug_w16_stage0 rIL_ug_w16_stage0 1116 26 255 1542681 98826288 = (4242113, 288603466) := by decide +kernel
private theorem ug_w16_stage0_3 : pluckerChunk 203 65 65 30 268 59 33 cML_ug_w16_stage0 rIL_ug_w16_stage0 1116 26 229 4242113 288603466 = (6526083, 500412622) := by decide +kernel
private theorem ug_w16_stage0_4 : pluckerChunk 203 65 65 30 268 59 33 cML_ug_w16_stage0 rIL_ug_w16_stage0 1116 26 203 6526083 500412622 = (8055637, 681991058) := by decide +kernel
private theorem ug_w16_stage0_5 : pluckerChunk 203 65 65 30 268 59 33 cML_ug_w16_stage0 rIL_ug_w16_stage0 1116 26 177 8055637 681991058 = (8832071, 794287371) := by decide +kernel
private theorem ug_w16_stage0_6 : pluckerChunk 203 65 65 30 268 59 33 cML_ug_w16_stage0 rIL_ug_w16_stage0 1116 26 151 8832071 794287371 = (8981818, 819709154) := by decide +kernel
private theorem ug_w16_stage0_7 : pluckerChunk 203 65 65 30 268 59 33 cML_ug_w16_stage0 rIL_ug_w16_stage0 1116 26 125 8981818 819709154 = (8981818, 819709154) := by decide +kernel
private theorem ug_w16_stage0_8 : pluckerChunk 203 65 65 30 268 59 33 cML_ug_w16_stage0 rIL_ug_w16_stage0 1116 26 99 8981818 819709154 = (8981818, 819709154) := by decide +kernel
private theorem ug_w16_stage0_9 : pluckerChunk 203 65 65 30 268 59 33 cML_ug_w16_stage0 rIL_ug_w16_stage0 1116 26 73 8981818 819709154 = (8981818, 819709154) := by decide +kernel
private theorem ug_w16_stage0_10 : pluckerChunk 203 65 65 30 268 59 33 cML_ug_w16_stage0 rIL_ug_w16_stage0 1116 26 47 8981818 819709154 = (8981818, 819709154) := by decide +kernel
private theorem ug_w16_stage0_11 : pluckerChunk 203 65 65 30 268 59 33 cML_ug_w16_stage0 rIL_ug_w16_stage0 1116 26 21 8981818 819709154 = (8981818, 819709154) := by decide +kernel
private theorem ug_w16_stage0_12 : pluckerChunk 203 65 65 30 268 59 33 cML_ug_w16_stage0 rIL_ug_w16_stage0 1116 21 0 8981818 819709154 = (8981818, 819709154) := by decide +kernel
private theorem ug_w16_stage0 : pluckerUGFast 203 65 65 30 268 59 = (8981818, 819709154) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_stage0 root_ug_w16_stage0 cm_ug_w16_stage0 rl_ug_w16_stage0
  rw [show 65 + 268 = 26 + 307 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage0_0]
  rw [show 307 = 26 + 281 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage0_1]
  rw [show 281 = 26 + 255 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage0_2]
  rw [show 255 = 26 + 229 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage0_3]
  rw [show 229 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage0_4]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage0_5]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage0_6]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage0_7]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage0_8]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage0_9]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage0_10]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage0_11]
  exact ug_w16_stage0_12
private def cML_other_w16_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 527, 558, 589, 620, 651, 681, 710, 738, 765, 791, 816, 840, 863, 885, 906, 926, 945, 963, 980, 996, 1011, 1025, 1038, 1050, 1061, 1071, 1080, 1088, 1095, 1101, 1106, 1110, 1113, 1115]
private def rIL_other_w16_stage0 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092]
private theorem cMF_other_w16_stage0 : cFastB 65 65 30 268 65 65 = 1116 := by decide +kernel
private theorem root_other_w16_stage0 : Nat.sqrt 1116 = 33 := by decide +kernel
private theorem cm_other_w16_stage0 : buildCMid 65 65 30 268 (nmin (203 + 1) 65) 0 = cML_other_w16_stage0 := by decide +kernel
private theorem rl_other_w16_stage0 : buildRInf 4 1116 200 1 = rIL_other_w16_stage0 := by decide +kernel
private theorem other_w16_stage0_0 : pluckerChunk 203 65 65 30 268 4 33 cML_other_w16_stage0 rIL_other_w16_stage0 1116 26 307 0 0 = (324828, 2218152) := by decide +kernel
private theorem other_w16_stage0_1 : pluckerChunk 203 65 65 30 268 4 33 cML_other_w16_stage0 rIL_other_w16_stage0 1116 26 281 324828 2218152 = (2244096, 20270283) := by decide +kernel
private theorem other_w16_stage0_2 : pluckerChunk 203 65 65 30 268 4 33 cML_other_w16_stage0 rIL_other_w16_stage0 1116 26 255 2244096 20270283 = (6431861, 77182213) := by decide +kernel
private theorem other_w16_stage0_3 : pluckerChunk 203 65 65 30 268 4 33 cML_other_w16_stage0 rIL_other_w16_stage0 1116 26 229 6431861 77182213 = (10577485, 195014291) := by decide +kernel
private theorem other_w16_stage0_4 : pluckerChunk 203 65 65 30 268 4 33 cML_other_w16_stage0 rIL_other_w16_stage0 1116 26 203 10577485 195014291 = (14033128, 374046055) := by decide +kernel
private theorem other_w16_stage0_5 : pluckerChunk 203 65 65 30 268 4 33 cML_other_w16_stage0 rIL_other_w16_stage0 1116 26 177 14033128 374046055 = (16736166, 583680233) := by decide +kernel
private theorem other_w16_stage0_6 : pluckerChunk 203 65 65 30 268 4 33 cML_other_w16_stage0 rIL_other_w16_stage0 1116 26 151 16736166 583680233 = (18684788, 784875227) := by decide +kernel
private theorem other_w16_stage0_7 : pluckerChunk 203 65 65 30 268 4 33 cML_other_w16_stage0 rIL_other_w16_stage0 1116 26 125 18684788 784875227 = (19879389, 938457869) := by decide +kernel
private theorem other_w16_stage0_8 : pluckerChunk 203 65 65 30 268 4 33 cML_other_w16_stage0 rIL_other_w16_stage0 1116 26 99 19879389 938457869 = (20376613, 1014562123) := by decide +kernel
private theorem other_w16_stage0_9 : pluckerChunk 203 65 65 30 268 4 33 cML_other_w16_stage0 rIL_other_w16_stage0 1116 26 73 20376613 1014562123 = (20445189, 1026642310) := by decide +kernel
private theorem other_w16_stage0_10 : pluckerChunk 203 65 65 30 268 4 33 cML_other_w16_stage0 rIL_other_w16_stage0 1116 26 47 20445189 1026642310 = (20445189, 1026642310) := by decide +kernel
private theorem other_w16_stage0_11 : pluckerChunk 203 65 65 30 268 4 33 cML_other_w16_stage0 rIL_other_w16_stage0 1116 26 21 20445189 1026642310 = (20445189, 1026642310) := by decide +kernel
private theorem other_w16_stage0_12 : pluckerChunk 203 65 65 30 268 4 33 cML_other_w16_stage0 rIL_other_w16_stage0 1116 21 0 20445189 1026642310 = (20445189, 1026642310) := by decide +kernel
private theorem other_w16_stage0 : pluckerUGFast 203 65 65 30 268 4 = (20445189, 1026642310) := by
  apply pluckerUGFast_of_chunk cMF_other_w16_stage0 root_other_w16_stage0 cm_other_w16_stage0 rl_other_w16_stage0
  rw [show 65 + 268 = 26 + 307 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage0_0]
  rw [show 307 = 26 + 281 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage0_1]
  rw [show 281 = 26 + 255 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage0_2]
  rw [show 255 = 26 + 229 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage0_3]
  rw [show 229 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage0_4]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage0_5]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage0_6]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage0_7]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage0_8]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage0_9]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage0_10]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage0_11]
  exact other_w16_stage0_12
theorem w16_stage0 : skewCheck 3281 3349 25000 4 ⟨149,203,65,65,30,59,119⟩ = true :=
  skewCheck_of_vals stats_w16_stage0 rank_w16_stage0 other_w16_stage0 ug_w16_stage0 (by decide +kernel)

private theorem stats_w16_stage1 : triStatsFast 183 58 58 27 = (138880, 14653856, 5201182) := by decide +kernel
private theorem rank_w16_stage1_0 : triRankChunk 134 58 58 27 70 114 0 = 489974 := by decide +kernel
private theorem rank_w16_stage1_1 : triRankChunk 134 58 58 27 70 44 489974 = 3955849 := by decide +kernel
private theorem rank_w16_stage1_2 : triRankChunk 134 58 58 27 44 0 3955849 = 5388973 := by decide +kernel
private theorem rank_w16_stage1 : triRankFastB 134 183 58 58 27 = 5388973 := by
  apply triRankFastB_of_chunk
  rw [show 183 + 1 = 70 + 114 by decide, triRankChunk_add, Nat.zero_add, rank_w16_stage1_0]
  rw [show 114 = 70 + 44 by decide, triRankChunk_add, Nat.zero_add, rank_w16_stage1_1]
  exact rank_w16_stage1_2
private def cML_ug_w16_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_ug_w16_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867]
private theorem cMF_ug_w16_stage1 : cFastB 58 58 27 241 58 58 = 896 := by decide +kernel
private theorem root_ug_w16_stage1 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem cm_ug_w16_stage1 : buildCMid 58 58 27 241 (nmin (183 + 1) 58) 0 = cML_ug_w16_stage1 := by decide +kernel
private theorem rl_ug_w16_stage1 : buildRInf 39 896 200 1 = rIL_ug_w16_stage1 := by decide +kernel
private theorem ug_w16_stage1_0 : pluckerChunk 183 58 58 27 241 39 29 cML_ug_w16_stage1 rIL_ug_w16_stage1 896 26 273 0 0 = (229733, 9610852) := by decide +kernel
private theorem ug_w16_stage1_1 : pluckerChunk 183 58 58 27 241 39 29 cML_ug_w16_stage1 rIL_ug_w16_stage1 896 26 247 229733 9610852 = (1542681, 67972668) := by decide +kernel
private theorem ug_w16_stage1_2 : pluckerChunk 183 58 58 27 241 39 29 cML_ug_w16_stage1 rIL_ug_w16_stage1 896 26 221 1542681 67972668 = (3849000, 191902450) := by decide +kernel
private theorem ug_w16_stage1_3 : pluckerChunk 183 58 58 27 241 39 29 cML_ug_w16_stage1 rIL_ug_w16_stage1 896 26 195 3849000 191902450 = (5620432, 331438808) := by decide +kernel
private theorem ug_w16_stage1_4 : pluckerChunk 183 58 58 27 241 39 29 cML_ug_w16_stage1 rIL_ug_w16_stage1 896 26 169 5620432 331438808 = (6786168, 453458654) := by decide +kernel
private theorem ug_w16_stage1_5 : pluckerChunk 183 58 58 27 241 39 29 cML_ug_w16_stage1 rIL_ug_w16_stage1 896 26 143 6786168 453458654 = (7347504, 526631442) := by decide +kernel
private theorem ug_w16_stage1_6 : pluckerChunk 183 58 58 27 241 39 29 cML_ug_w16_stage1 rIL_ug_w16_stage1 896 26 117 7347504 526631442 = (7430521, 539462876) := by decide +kernel
private theorem ug_w16_stage1_7 : pluckerChunk 183 58 58 27 241 39 29 cML_ug_w16_stage1 rIL_ug_w16_stage1 896 26 91 7430521 539462876 = (7430521, 539462876) := by decide +kernel
private theorem ug_w16_stage1_8 : pluckerChunk 183 58 58 27 241 39 29 cML_ug_w16_stage1 rIL_ug_w16_stage1 896 26 65 7430521 539462876 = (7430521, 539462876) := by decide +kernel
private theorem ug_w16_stage1_9 : pluckerChunk 183 58 58 27 241 39 29 cML_ug_w16_stage1 rIL_ug_w16_stage1 896 26 39 7430521 539462876 = (7430521, 539462876) := by decide +kernel
private theorem ug_w16_stage1_10 : pluckerChunk 183 58 58 27 241 39 29 cML_ug_w16_stage1 rIL_ug_w16_stage1 896 26 13 7430521 539462876 = (7430521, 539462876) := by decide +kernel
private theorem ug_w16_stage1_11 : pluckerChunk 183 58 58 27 241 39 29 cML_ug_w16_stage1 rIL_ug_w16_stage1 896 13 0 7430521 539462876 = (7430521, 539462876) := by decide +kernel
private theorem ug_w16_stage1 : pluckerUGFast 183 58 58 27 241 39 = (7430521, 539462876) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_stage1 root_ug_w16_stage1 cm_ug_w16_stage1 rl_ug_w16_stage1
  rw [show 58 + 241 = 26 + 273 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage1_0]
  rw [show 273 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage1_1]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage1_2]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage1_3]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage1_4]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage1_5]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage1_6]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage1_7]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage1_8]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage1_9]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage1_10]
  exact ug_w16_stage1_11
private def cML_other_w16_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_other_w16_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884]
private theorem cMF_other_w16_stage1 : cFastB 58 58 27 241 58 58 = 896 := by decide +kernel
private theorem root_other_w16_stage1 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem cm_other_w16_stage1 : buildCMid 58 58 27 241 (nmin (183 + 1) 58) 0 = cML_other_w16_stage1 := by decide +kernel
private theorem rl_other_w16_stage1 : buildRInf 8 896 200 1 = rIL_other_w16_stage1 := by decide +kernel
private theorem other_w16_stage1_0 : pluckerChunk 183 58 58 27 241 8 29 cML_other_w16_stage1 rIL_other_w16_stage1 896 26 273 0 0 = (283332, 3068736) := by decide +kernel
private theorem other_w16_stage1_1 : pluckerChunk 183 58 58 27 241 8 29 cML_other_w16_stage1 rIL_other_w16_stage1 896 26 247 283332 3068736 = (1938024, 25277019) := by decide +kernel
private theorem other_w16_stage1_2 : pluckerChunk 183 58 58 27 241 8 29 cML_other_w16_stage1 rIL_other_w16_stage1 896 26 221 1938024 25277019 = (4999760, 88203402) := by decide +kernel
private theorem other_w16_stage1_3 : pluckerChunk 183 58 58 27 241 8 29 cML_other_w16_stage1 rIL_other_w16_stage1 896 26 195 4999760 88203402 = (7620447, 198512953) := by decide +kernel
private theorem other_w16_stage1_4 : pluckerChunk 183 58 58 27 241 8 29 cML_other_w16_stage1 rIL_other_w16_stage1 896 26 169 7620447 198512953 = (9638879, 335297341) := by decide +kernel
private theorem other_w16_stage1_5 : pluckerChunk 183 58 58 27 241 8 29 cML_other_w16_stage1 rIL_other_w16_stage1 896 26 143 9638879 335297341 = (11051615, 467409217) := by decide +kernel
private theorem other_w16_stage1_6 : pluckerChunk 183 58 58 27 241 8 29 cML_other_w16_stage1 rIL_other_w16_stage1 896 26 117 11051615 467409217 = (11858805, 563372087) := by decide +kernel
private theorem other_w16_stage1_7 : pluckerChunk 183 58 58 27 241 8 29 cML_other_w16_stage1 rIL_other_w16_stage1 896 26 91 11858805 563372087 = (12119169, 600661618) := by decide +kernel
private theorem other_w16_stage1_8 : pluckerChunk 183 58 58 27 241 8 29 cML_other_w16_stage1 rIL_other_w16_stage1 896 26 65 12119169 600661618 = (12131125, 602648083) := by decide +kernel
private theorem other_w16_stage1_9 : pluckerChunk 183 58 58 27 241 8 29 cML_other_w16_stage1 rIL_other_w16_stage1 896 26 39 12131125 602648083 = (12131125, 602648083) := by decide +kernel
private theorem other_w16_stage1_10 : pluckerChunk 183 58 58 27 241 8 29 cML_other_w16_stage1 rIL_other_w16_stage1 896 26 13 12131125 602648083 = (12131125, 602648083) := by decide +kernel
private theorem other_w16_stage1_11 : pluckerChunk 183 58 58 27 241 8 29 cML_other_w16_stage1 rIL_other_w16_stage1 896 13 0 12131125 602648083 = (12131125, 602648083) := by decide +kernel
private theorem other_w16_stage1 : pluckerUGFast 183 58 58 27 241 8 = (12131125, 602648083) := by
  apply pluckerUGFast_of_chunk cMF_other_w16_stage1 root_other_w16_stage1 cm_other_w16_stage1 rl_other_w16_stage1
  rw [show 58 + 241 = 26 + 273 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage1_0]
  rw [show 273 = 26 + 247 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage1_1]
  rw [show 247 = 26 + 221 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage1_2]
  rw [show 221 = 26 + 195 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage1_3]
  rw [show 195 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage1_4]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage1_5]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage1_6]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage1_7]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage1_8]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage1_9]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage1_10]
  exact other_w16_stage1_11
theorem w16_stage1 : skewCheck 3281 3349 25000 8 ⟨134,183,58,58,27,39,119⟩ = true :=
  skewCheck_of_vals stats_w16_stage1 rank_w16_stage1 other_w16_stage1 ug_w16_stage1 (by decide +kernel)

private theorem stats_w16_stage2 : triStatsFast 179 57 57 27 = (131502, 13580294, 4843426) := by decide +kernel
private theorem rank_w16_stage2_0 : triRankChunk 132 57 57 27 70 110 0 = 509164 := by decide +kernel
private theorem rank_w16_stage2_1 : triRankChunk 132 57 57 27 70 40 509164 = 3942073 := by decide +kernel
private theorem rank_w16_stage2_2 : triRankChunk 132 57 57 27 40 0 3942073 = 5071115 := by decide +kernel
private theorem rank_w16_stage2 : triRankFastB 132 179 57 57 27 = 5071115 := by
  apply triRankFastB_of_chunk
  rw [show 179 + 1 = 70 + 110 by decide, triRankChunk_add, Nat.zero_add, rank_w16_stage2_0]
  rw [show 110 = 70 + 40 by decide, triRankChunk_add, Nat.zero_add, rank_w16_stage2_1]
  exact rank_w16_stage2_2
private def cML_ug_w16_stage2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 517, 543, 568, 592, 615, 637, 658, 678, 697, 715, 732, 748, 763, 777, 790, 802, 813, 823, 832, 840, 847, 853, 858, 862, 865, 867]
private def rIL_ug_w16_stage2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 720, 765, 811, 857]
private theorem cMF_ug_w16_stage2 : cFastB 57 57 27 236 57 57 = 868 := by decide +kernel
private theorem root_ug_w16_stage2 : Nat.sqrt 868 = 29 := by decide +kernel
private theorem cm_ug_w16_stage2 : buildCMid 57 57 27 236 (nmin (179 + 1) 57) 0 = cML_ug_w16_stage2 := by decide +kernel
private theorem rl_ug_w16_stage2 : buildRInf 29 868 200 1 = rIL_ug_w16_stage2 := by decide +kernel
private theorem ug_w16_stage2_0 : pluckerChunk 179 57 57 27 236 29 29 cML_ug_w16_stage2 rIL_ug_w16_stage2 868 26 267 0 0 = (240107, 7643558) := by decide +kernel
private theorem ug_w16_stage2_1 : pluckerChunk 179 57 57 27 236 29 29 cML_ug_w16_stage2 rIL_ug_w16_stage2 868 26 241 240107 7643558 = (1619199, 55145148) := by decide +kernel
private theorem ug_w16_stage2_2 : pluckerChunk 179 57 57 27 236 29 29 cML_ug_w16_stage2 rIL_ug_w16_stage2 868 26 215 1619199 55145148 = (3996783, 160516713) := by decide +kernel
private theorem ug_w16_stage2_3 : pluckerChunk 179 57 57 27 236 29 29 cML_ug_w16_stage2 rIL_ug_w16_stage2 868 26 189 3996783 160516713 = (5840443, 288851751) := by decide +kernel
private theorem ug_w16_stage2_4 : pluckerChunk 179 57 57 27 236 29 29 cML_ug_w16_stage2 rIL_ug_w16_stage2 868 26 163 5840443 288851751 = (7097335, 408905789) := by decide +kernel
private theorem ug_w16_stage2_5 : pluckerChunk 179 57 57 27 236 29 29 cML_ug_w16_stage2 rIL_ug_w16_stage2 868 26 137 7097335 408905789 = (7767540, 490174823) := by decide +kernel
private theorem ug_w16_stage2_6 : pluckerChunk 179 57 57 27 236 29 29 cML_ug_w16_stage2 rIL_ug_w16_stage2 868 26 111 7767540 490174823 = (7916350, 511881769) := by decide +kernel
private theorem ug_w16_stage2_7 : pluckerChunk 179 57 57 27 236 29 29 cML_ug_w16_stage2 rIL_ug_w16_stage2 868 26 85 7916350 511881769 = (7916429, 511895599) := by decide +kernel
private theorem ug_w16_stage2_8 : pluckerChunk 179 57 57 27 236 29 29 cML_ug_w16_stage2 rIL_ug_w16_stage2 868 26 59 7916429 511895599 = (7916429, 511895599) := by decide +kernel
private theorem ug_w16_stage2_9 : pluckerChunk 179 57 57 27 236 29 29 cML_ug_w16_stage2 rIL_ug_w16_stage2 868 26 33 7916429 511895599 = (7916429, 511895599) := by decide +kernel
private theorem ug_w16_stage2_10 : pluckerChunk 179 57 57 27 236 29 29 cML_ug_w16_stage2 rIL_ug_w16_stage2 868 26 7 7916429 511895599 = (7916429, 511895599) := by decide +kernel
private theorem ug_w16_stage2_11 : pluckerChunk 179 57 57 27 236 29 29 cML_ug_w16_stage2 rIL_ug_w16_stage2 868 7 0 7916429 511895599 = (7916429, 511895599) := by decide +kernel
private theorem ug_w16_stage2 : pluckerUGFast 179 57 57 27 236 29 = (7916429, 511895599) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_stage2 root_ug_w16_stage2 cm_ug_w16_stage2 rl_ug_w16_stage2
  rw [show 57 + 236 = 26 + 267 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage2_0]
  rw [show 267 = 26 + 241 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage2_1]
  rw [show 241 = 26 + 215 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage2_2]
  rw [show 215 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage2_3]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage2_4]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage2_5]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage2_6]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage2_7]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage2_8]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage2_9]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage2_10]
  exact ug_w16_stage2_11
private def cML_other_w16_stage2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 517, 543, 568, 592, 615, 637, 658, 678, 697, 715, 732, 748, 763, 777, 790, 802, 813, 823, 832, 840, 847, 853, 858, 862, 865, 867]
private def rIL_other_w16_stage2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855]
private theorem cMF_other_w16_stage2 : cFastB 57 57 27 236 57 57 = 868 := by decide +kernel
private theorem root_other_w16_stage2 : Nat.sqrt 868 = 29 := by decide +kernel
private theorem cm_other_w16_stage2 : buildCMid 57 57 27 236 (nmin (179 + 1) 57) 0 = cML_other_w16_stage2 := by decide +kernel
private theorem rl_other_w16_stage2 : buildRInf 12 868 200 1 = rIL_other_w16_stage2 := by decide +kernel
private theorem other_w16_stage2_0 : pluckerChunk 179 57 57 27 236 12 29 cML_other_w16_stage2 rIL_other_w16_stage2 868 26 267 0 0 = (269500, 3997160) := by decide +kernel
private theorem other_w16_stage2_1 : pluckerChunk 179 57 57 27 236 12 29 cML_other_w16_stage2 rIL_other_w16_stage2 868 26 241 269500 3997160 = (1836000, 31297803) := by decide +kernel
private theorem other_w16_stage2_2 : pluckerChunk 179 57 57 27 236 12 29 cML_other_w16_stage2 rIL_other_w16_stage2 868 26 215 1836000 31297803 = (4623071, 103408906) := by decide +kernel
private theorem other_w16_stage2_3 : pluckerChunk 179 57 57 27 236 12 29 cML_other_w16_stage2 rIL_other_w16_stage2 868 26 189 4623071 103408906 = (6915540, 217019220) := by decide +kernel
private theorem other_w16_stage2_4 : pluckerChunk 179 57 57 27 236 12 29 cML_other_w16_stage2 rIL_other_w16_stage2 868 26 163 6915540 217019220 = (8621426, 345679934) := by decide +kernel
private theorem other_w16_stage2_5 : pluckerChunk 179 57 57 27 236 12 29 cML_other_w16_stage2 rIL_other_w16_stage2 868 26 137 8621426 345679934 = (9740544, 458895400) := by decide +kernel
private theorem other_w16_stage2_6 : pluckerChunk 179 57 57 27 236 12 29 cML_other_w16_stage2 rIL_other_w16_stage2 868 26 111 9740544 458895400 = (10276057, 526579316) := by decide +kernel
private theorem other_w16_stage2_7 : pluckerChunk 179 57 57 27 236 12 29 cML_other_w16_stage2 rIL_other_w16_stage2 868 26 85 10276057 526579316 = (10367681, 540325906) := by decide +kernel
private theorem other_w16_stage2_8 : pluckerChunk 179 57 57 27 236 12 29 cML_other_w16_stage2 rIL_other_w16_stage2 868 26 59 10367681 540325906 = (10367681, 540325906) := by decide +kernel
private theorem other_w16_stage2_9 : pluckerChunk 179 57 57 27 236 12 29 cML_other_w16_stage2 rIL_other_w16_stage2 868 26 33 10367681 540325906 = (10367681, 540325906) := by decide +kernel
private theorem other_w16_stage2_10 : pluckerChunk 179 57 57 27 236 12 29 cML_other_w16_stage2 rIL_other_w16_stage2 868 26 7 10367681 540325906 = (10367681, 540325906) := by decide +kernel
private theorem other_w16_stage2_11 : pluckerChunk 179 57 57 27 236 12 29 cML_other_w16_stage2 rIL_other_w16_stage2 868 7 0 10367681 540325906 = (10367681, 540325906) := by decide +kernel
private theorem other_w16_stage2 : pluckerUGFast 179 57 57 27 236 12 = (10367681, 540325906) := by
  apply pluckerUGFast_of_chunk cMF_other_w16_stage2 root_other_w16_stage2 cm_other_w16_stage2 rl_other_w16_stage2
  rw [show 57 + 236 = 26 + 267 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage2_0]
  rw [show 267 = 26 + 241 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage2_1]
  rw [show 241 = 26 + 215 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage2_2]
  rw [show 215 = 26 + 189 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage2_3]
  rw [show 189 = 26 + 163 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage2_4]
  rw [show 163 = 26 + 137 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage2_5]
  rw [show 137 = 26 + 111 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage2_6]
  rw [show 111 = 26 + 85 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage2_7]
  rw [show 85 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage2_8]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage2_9]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage2_10]
  exact other_w16_stage2_11
theorem w16_stage2 : skewCheck 3281 3349 25000 12 ⟨132,179,57,57,27,29,119⟩ = true :=
  skewCheck_of_vals stats_w16_stage2 rank_w16_stage2 other_w16_stage2 ug_w16_stage2 (by decide +kernel)

private theorem stats_w16_stage3 : triStatsFast 168 52 52 26 = (104247, 10067733, 3508713) := by decide +kernel
private theorem rank_w16_stage3_0 : triRankChunk 123 52 52 26 70 99 0 = 429324 := by decide +kernel
private theorem rank_w16_stage3_1 : triRankChunk 123 52 52 26 70 29 429324 = 3272499 := by decide +kernel
private theorem rank_w16_stage3_2 : triRankChunk 123 52 52 26 29 0 3272499 = 3730227 := by decide +kernel
private theorem rank_w16_stage3 : triRankFastB 123 168 52 52 26 = 3730227 := by
  apply triRankFastB_of_chunk
  rw [show 168 + 1 = 70 + 99 by decide, triRankChunk_add, Nat.zero_add, rank_w16_stage3_0]
  rw [show 99 = 70 + 29 by decide, triRankChunk_add, Nat.zero_add, rank_w16_stage3_1]
  exact rank_w16_stage3_2
private def cML_ug_w16_stage3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 404, 429, 453, 476, 498, 519, 539, 558, 576, 593, 609, 624, 638, 651, 663, 674, 684, 693, 701, 708, 714, 719, 723, 726, 728]
private def rIL_ug_w16_stage3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693]
private theorem cMF_ug_w16_stage3 : cFastB 52 52 26 220 52 52 = 729 := by decide +kernel
private theorem root_ug_w16_stage3 : Nat.sqrt 729 = 27 := by decide +kernel
private theorem cm_ug_w16_stage3 : buildCMid 52 52 26 220 (nmin (168 + 1) 52) 0 = cML_ug_w16_stage3 := by decide +kernel
private theorem rl_ug_w16_stage3 : buildRInf 23 729 200 1 = rIL_ug_w16_stage3 := by decide +kernel
private theorem ug_w16_stage3_0 : pluckerChunk 168 52 52 26 220 23 27 cML_ug_w16_stage3 rIL_ug_w16_stage3 729 26 246 0 0 = (231462, 5979756) := by decide +kernel
private theorem ug_w16_stage3_1 : pluckerChunk 168 52 52 26 220 23 27 cML_ug_w16_stage3 rIL_ug_w16_stage3 729 26 220 231462 5979756 = (1555434, 43646469) := by decide +kernel
private theorem ug_w16_stage3_2 : pluckerChunk 168 52 52 26 220 23 27 cML_ug_w16_stage3 rIL_ug_w16_stage3 729 26 194 1555434 43646469 = (3468002, 123696543) := by decide +kernel
private theorem ug_w16_stage3_3 : pluckerChunk 168 52 52 26 220 23 27 cML_ug_w16_stage3 rIL_ug_w16_stage3 729 26 168 3468002 123696543 = (4887537, 219925429) := by decide +kernel
private theorem ug_w16_stage3_4 : pluckerChunk 168 52 52 26 220 23 27 cML_ug_w16_stage3 rIL_ug_w16_stage3 729 26 142 4887537 219925429 = (5814268, 306686259) := by decide +kernel
private theorem ug_w16_stage3_5 : pluckerChunk 168 52 52 26 220 23 27 cML_ug_w16_stage3 rIL_ug_w16_stage3 729 26 116 5814268 306686259 = (6249110, 358462686) := by decide +kernel
private theorem ug_w16_stage3_6 : pluckerChunk 168 52 52 26 220 23 27 cML_ug_w16_stage3 rIL_ug_w16_stage3 729 26 90 6249110 358462686 = (6304239, 366321559) := by decide +kernel
private theorem ug_w16_stage3_7 : pluckerChunk 168 52 52 26 220 23 27 cML_ug_w16_stage3 rIL_ug_w16_stage3 729 26 64 6304239 366321559 = (6304239, 366321559) := by decide +kernel
private theorem ug_w16_stage3_8 : pluckerChunk 168 52 52 26 220 23 27 cML_ug_w16_stage3 rIL_ug_w16_stage3 729 26 38 6304239 366321559 = (6304239, 366321559) := by decide +kernel
private theorem ug_w16_stage3_9 : pluckerChunk 168 52 52 26 220 23 27 cML_ug_w16_stage3 rIL_ug_w16_stage3 729 26 12 6304239 366321559 = (6304239, 366321559) := by decide +kernel
private theorem ug_w16_stage3_10 : pluckerChunk 168 52 52 26 220 23 27 cML_ug_w16_stage3 rIL_ug_w16_stage3 729 12 0 6304239 366321559 = (6304239, 366321559) := by decide +kernel
private theorem ug_w16_stage3 : pluckerUGFast 168 52 52 26 220 23 = (6304239, 366321559) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_stage3 root_ug_w16_stage3 cm_ug_w16_stage3 rl_ug_w16_stage3
  rw [show 52 + 220 = 26 + 246 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage3_0]
  rw [show 246 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage3_1]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage3_2]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage3_3]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage3_4]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage3_5]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage3_6]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage3_7]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage3_8]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage3_9]
  exact ug_w16_stage3_10
private def cML_other_w16_stage3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 404, 429, 453, 476, 498, 519, 539, 558, 576, 593, 609, 624, 638, 651, 663, 674, 684, 693, 701, 708, 714, 719, 723, 726, 728]
private def rIL_other_w16_stage3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555, 585, 615, 646, 677, 709]
private theorem cMF_other_w16_stage3 : cFastB 52 52 26 220 52 52 = 729 := by decide +kernel
private theorem root_other_w16_stage3 : Nat.sqrt 729 = 27 := by decide +kernel
private theorem cm_other_w16_stage3 : buildCMid 52 52 26 220 (nmin (168 + 1) 52) 0 = cML_other_w16_stage3 := by decide +kernel
private theorem rl_other_w16_stage3 : buildRInf 14 729 200 1 = rIL_other_w16_stage3 := by decide +kernel
private theorem other_w16_stage3_0 : pluckerChunk 168 52 52 26 220 14 27 cML_other_w16_stage3 rIL_other_w16_stage3 729 26 246 0 0 = (247023, 4158237) := by decide +kernel
private theorem other_w16_stage3_1 : pluckerChunk 168 52 52 26 220 14 27 cML_other_w16_stage3 rIL_other_w16_stage3 729 26 220 247023 4158237 = (1670211, 31824843) := by decide +kernel
private theorem other_w16_stage3_2 : pluckerChunk 168 52 52 26 220 14 27 cML_other_w16_stage3 rIL_other_w16_stage3 729 26 194 1670211 31824843 = (3773309, 98721966) := by decide +kernel
private theorem other_w16_stage3_3 : pluckerChunk 168 52 52 26 220 14 27 cML_other_w16_stage3 rIL_other_w16_stage3 729 26 168 3773309 98721966 = (5389456, 191395170) := by decide +kernel
private theorem other_w16_stage3_4 : pluckerChunk 168 52 52 26 220 14 27 cML_other_w16_stage3 rIL_other_w16_stage3 729 26 142 5389456 191395170 = (6512799, 284824142) := by decide +kernel
private theorem other_w16_stage3_5 : pluckerChunk 168 52 52 26 220 14 27 cML_other_w16_stage3 rIL_other_w16_stage3 729 26 116 6512799 284824142 = (7143339, 353383071) := by decide +kernel
private theorem other_w16_stage3_6 : pluckerChunk 168 52 52 26 220 14 27 cML_other_w16_stage3 rIL_other_w16_stage3 729 26 90 7143339 353383071 = (7318124, 376637328) := by decide +kernel
private theorem other_w16_stage3_7 : pluckerChunk 168 52 52 26 220 14 27 cML_other_w16_stage3 rIL_other_w16_stage3 729 26 64 7318124 376637328 = (7320430, 376999961) := by decide +kernel
private theorem other_w16_stage3_8 : pluckerChunk 168 52 52 26 220 14 27 cML_other_w16_stage3 rIL_other_w16_stage3 729 26 38 7320430 376999961 = (7320430, 376999961) := by decide +kernel
private theorem other_w16_stage3_9 : pluckerChunk 168 52 52 26 220 14 27 cML_other_w16_stage3 rIL_other_w16_stage3 729 26 12 7320430 376999961 = (7320430, 376999961) := by decide +kernel
private theorem other_w16_stage3_10 : pluckerChunk 168 52 52 26 220 14 27 cML_other_w16_stage3 rIL_other_w16_stage3 729 12 0 7320430 376999961 = (7320430, 376999961) := by decide +kernel
private theorem other_w16_stage3 : pluckerUGFast 168 52 52 26 220 14 = (7320430, 376999961) := by
  apply pluckerUGFast_of_chunk cMF_other_w16_stage3 root_other_w16_stage3 cm_other_w16_stage3 rl_other_w16_stage3
  rw [show 52 + 220 = 26 + 246 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage3_0]
  rw [show 246 = 26 + 220 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage3_1]
  rw [show 220 = 26 + 194 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage3_2]
  rw [show 194 = 26 + 168 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage3_3]
  rw [show 168 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage3_4]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage3_5]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage3_6]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage3_7]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage3_8]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage3_9]
  exact other_w16_stage3_10
theorem w16_stage3 : skewCheck 3281 3349 25000 14 ⟨123,168,52,52,26,23,119⟩ = true :=
  skewCheck_of_vals stats_w16_stage3 rank_w16_stage3 other_w16_stage3 ug_w16_stage3 (by decide +kernel)

private theorem stats_w16_stage4 : triStatsFast 161 50 50 23 = (92064, 8523928, 2969188) := by decide +kernel
private theorem rank_w16_stage4_0 : triRankChunk 118 50 50 23 70 92 0 = 418888 := by decide +kernel
private theorem rank_w16_stage4_1 : triRankChunk 118 50 50 23 70 22 418888 = 2957212 := by decide +kernel
private theorem rank_w16_stage4_2 : triRankChunk 118 50 50 23 22 0 2957212 = 3164166 := by decide +kernel
private theorem rank_w16_stage4 : triRankFastB 118 161 50 50 23 = 3164166 := by
  apply triRankFastB_of_chunk
  rw [show 161 + 1 = 70 + 92 by decide, triRankChunk_add, Nat.zero_add, rank_w16_stage4_0]
  rw [show 92 = 70 + 22 by decide, triRankChunk_add, Nat.zero_add, rank_w16_stage4_1]
  exact rank_w16_stage4_2
private def cML_ug_w16_stage4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 419, 441, 462, 482, 501, 519, 536, 552, 567, 581, 594, 606, 617, 627, 636, 644, 651, 657, 662, 666, 669, 671]
private def rIL_ug_w16_stage4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655]
private theorem cMF_ug_w16_stage4 : cFastB 50 50 23 211 50 50 = 672 := by decide +kernel
private theorem root_ug_w16_stage4 : Nat.sqrt 672 = 25 := by decide +kernel
private theorem cm_ug_w16_stage4 : buildCMid 50 50 23 211 (nmin (161 + 1) 50) 0 = cML_ug_w16_stage4 := by decide +kernel
private theorem rl_ug_w16_stage4 : buildRInf 19 672 200 1 = rIL_ug_w16_stage4 := by decide +kernel
private theorem ug_w16_stage4_0 : pluckerChunk 161 50 50 23 211 19 25 cML_ug_w16_stage4 rIL_ug_w16_stage4 672 26 235 0 0 = (226275, 4940760) := by decide +kernel
private theorem ug_w16_stage4_1 : pluckerChunk 161 50 50 23 211 19 25 cML_ug_w16_stage4 rIL_ug_w16_stage4 672 26 209 226275 4940760 = (1512668, 36473177) := by decide +kernel
private theorem ug_w16_stage4_2 : pluckerChunk 161 50 50 23 211 19 25 cML_ug_w16_stage4 rIL_ug_w16_stage4 672 26 183 1512668 36473177 = (3212357, 103511911) := by decide +kernel
private theorem ug_w16_stage4_3 : pluckerChunk 161 50 50 23 211 19 25 cML_ug_w16_stage4 rIL_ug_w16_stage4 672 26 157 3212357 103511911 = (4458017, 184879717) := by decide +kernel
private theorem ug_w16_stage4_4 : pluckerChunk 161 50 50 23 211 19 25 cML_ug_w16_stage4 rIL_ug_w16_stage4 672 26 131 4458017 184879717 = (5249405, 256975507) := by decide +kernel
private theorem ug_w16_stage4_5 : pluckerChunk 161 50 50 23 211 19 25 cML_ug_w16_stage4 rIL_ug_w16_stage4 672 26 105 5249405 256975507 = (5588922, 296464983) := by decide +kernel
private theorem ug_w16_stage4_6 : pluckerChunk 161 50 50 23 211 19 25 cML_ug_w16_stage4 rIL_ug_w16_stage4 672 26 79 5588922 296464983 = (5618332, 300567537) := by decide +kernel
private theorem ug_w16_stage4_7 : pluckerChunk 161 50 50 23 211 19 25 cML_ug_w16_stage4 rIL_ug_w16_stage4 672 26 53 5618332 300567537 = (5618332, 300567537) := by decide +kernel
private theorem ug_w16_stage4_8 : pluckerChunk 161 50 50 23 211 19 25 cML_ug_w16_stage4 rIL_ug_w16_stage4 672 26 27 5618332 300567537 = (5618332, 300567537) := by decide +kernel
private theorem ug_w16_stage4_9 : pluckerChunk 161 50 50 23 211 19 25 cML_ug_w16_stage4 rIL_ug_w16_stage4 672 26 1 5618332 300567537 = (5618332, 300567537) := by decide +kernel
private theorem ug_w16_stage4_10 : pluckerChunk 161 50 50 23 211 19 25 cML_ug_w16_stage4 rIL_ug_w16_stage4 672 1 0 5618332 300567537 = (5618332, 300567537) := by decide +kernel
private theorem ug_w16_stage4 : pluckerUGFast 161 50 50 23 211 19 = (5618332, 300567537) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_stage4 root_ug_w16_stage4 cm_ug_w16_stage4 rl_ug_w16_stage4
  rw [show 50 + 211 = 26 + 235 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage4_0]
  rw [show 235 = 26 + 209 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage4_1]
  rw [show 209 = 26 + 183 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage4_2]
  rw [show 183 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage4_3]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage4_4]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage4_5]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage4_6]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage4_7]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage4_8]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage4_9]
  exact ug_w16_stage4_10
private def cML_other_w16_stage4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 419, 441, 462, 482, 501, 519, 536, 552, 567, 581, 594, 606, 617, 627, 636, 644, 651, 657, 662, 666, 669, 671]
private def rIL_other_w16_stage4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648]
private theorem cMF_other_w16_stage4 : cFastB 50 50 23 211 50 50 = 672 := by decide +kernel
private theorem root_other_w16_stage4 : Nat.sqrt 672 = 25 := by decide +kernel
private theorem cm_other_w16_stage4 : buildCMid 50 50 23 211 (nmin (161 + 1) 50) 0 = cML_other_w16_stage4 := by decide +kernel
private theorem rl_other_w16_stage4 : buildRInf 16 672 200 1 = rIL_other_w16_stage4 := by decide +kernel
private theorem other_w16_stage4_0 : pluckerChunk 161 50 50 23 211 16 25 cML_other_w16_stage4 rIL_other_w16_stage4 672 26 235 0 0 = (231462, 4359522) := by decide +kernel
private theorem other_w16_stage4_1 : pluckerChunk 161 50 50 23 211 16 25 cML_other_w16_stage4 rIL_other_w16_stage4 672 26 209 231462 4359522 = (1550858, 32733135) := by decide +kernel
private theorem other_w16_stage4_2 : pluckerChunk 161 50 50 23 211 16 25 cML_other_w16_stage4 rIL_other_w16_stage4 672 26 183 1550858 32733135 = (3309674, 96143825) := by decide +kernel
private theorem other_w16_stage4_3 : pluckerChunk 161 50 50 23 211 16 25 cML_other_w16_stage4 rIL_other_w16_stage4 672 26 157 3309674 96143825 = (4615498, 176914905) := by decide +kernel
private theorem other_w16_stage4_4 : pluckerChunk 161 50 50 23 211 16 25 cML_other_w16_stage4 rIL_other_w16_stage4 672 26 131 4615498 176914905 = (5467050, 251542497) := by decide +kernel
private theorem other_w16_stage4_5 : pluckerChunk 161 50 50 23 211 16 25 cML_other_w16_stage4 rIL_other_w16_stage4 672 26 105 5467050 251542497 = (5865245, 296511365) := by decide +kernel
private theorem other_w16_stage4_6 : pluckerChunk 161 50 50 23 211 16 25 cML_other_w16_stage4 rIL_other_w16_stage4 672 26 79 5865245 296511365 = (5916734, 303519174) := by decide +kernel
private theorem other_w16_stage4_7 : pluckerChunk 161 50 50 23 211 16 25 cML_other_w16_stage4 rIL_other_w16_stage4 672 26 53 5916734 303519174 = (5916734, 303519174) := by decide +kernel
private theorem other_w16_stage4_8 : pluckerChunk 161 50 50 23 211 16 25 cML_other_w16_stage4 rIL_other_w16_stage4 672 26 27 5916734 303519174 = (5916734, 303519174) := by decide +kernel
private theorem other_w16_stage4_9 : pluckerChunk 161 50 50 23 211 16 25 cML_other_w16_stage4 rIL_other_w16_stage4 672 26 1 5916734 303519174 = (5916734, 303519174) := by decide +kernel
private theorem other_w16_stage4_10 : pluckerChunk 161 50 50 23 211 16 25 cML_other_w16_stage4 rIL_other_w16_stage4 672 1 0 5916734 303519174 = (5916734, 303519174) := by decide +kernel
private theorem other_w16_stage4 : pluckerUGFast 161 50 50 23 211 16 = (5916734, 303519174) := by
  apply pluckerUGFast_of_chunk cMF_other_w16_stage4 root_other_w16_stage4 cm_other_w16_stage4 rl_other_w16_stage4
  rw [show 50 + 211 = 26 + 235 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage4_0]
  rw [show 235 = 26 + 209 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage4_1]
  rw [show 209 = 26 + 183 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage4_2]
  rw [show 183 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage4_3]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage4_4]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage4_5]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage4_6]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage4_7]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage4_8]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage4_9]
  exact other_w16_stage4_10
theorem w16_stage4 : skewCheck 3281 3349 25000 16 ⟨118,161,50,50,23,19,119⟩ = true :=
  skewCheck_of_vals stats_w16_stage4 rank_w16_stage4 other_w16_stage4 ug_w16_stage4 (by decide +kernel)

private theorem stats_w16_stage5 : triStatsFast 148 46 46 20 = (71442, 6080697, 2108358) := by decide +kernel
private theorem rank_w16_stage5_0 : triRankChunk 109 46 46 20 70 79 0 = 398100 := by decide +kernel
private theorem rank_w16_stage5_1 : triRankChunk 109 46 46 20 70 9 398100 = 2267466 := by decide +kernel
private theorem rank_w16_stage5_2 : triRankChunk 109 46 46 20 9 0 2267466 = 2284461 := by decide +kernel
private theorem rank_w16_stage5 : triRankFastB 109 148 46 46 20 = 2284461 := by
  apply triRankFastB_of_chunk
  rw [show 148 + 1 = 70 + 79 by decide, triRankChunk_add, Nat.zero_add, rank_w16_stage5_0]
  rw [show 79 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, rank_w16_stage5_1]
  exact rank_w16_stage5_2
private def cML_ug_w16_stage5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 377, 396, 414, 431, 447, 462, 476, 489, 501, 512, 522, 531, 539, 546, 552, 557, 561, 564, 566]
private def rIL_ug_w16_stage5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553]
private theorem cMF_ug_w16_stage5 : cFastB 46 46 20 194 46 46 = 567 := by decide +kernel
private theorem root_ug_w16_stage5 : Nat.sqrt 567 = 23 := by decide +kernel
private theorem cm_ug_w16_stage5 : buildCMid 46 46 20 194 (nmin (148 + 1) 46) 0 = cML_ug_w16_stage5 := by decide +kernel
private theorem rl_ug_w16_stage5 : buildRInf 16 567 200 1 = rIL_ug_w16_stage5 := by decide +kernel
private theorem ug_w16_stage5_0 : pluckerChunk 148 46 46 20 194 16 23 cML_ug_w16_stage5 rIL_ug_w16_stage5 567 26 214 0 0 = (208985, 3936645) := by decide +kernel
private theorem ug_w16_stage5_1 : pluckerChunk 148 46 46 20 194 16 23 cML_ug_w16_stage5 rIL_ug_w16_stage5 567 26 188 208985 3936645 = (1341080, 28980610) := by decide +kernel
private theorem ug_w16_stage5_2 : pluckerChunk 148 46 46 20 194 16 23 cML_ug_w16_stage5 rIL_ug_w16_stage5 567 26 162 1341080 28980610 = (2606128, 79348326) := by decide +kernel
private theorem ug_w16_stage5_3 : pluckerChunk 148 46 46 20 194 16 23 cML_ug_w16_stage5 rIL_ug_w16_stage5 567 26 136 2606128 79348326 = (3487983, 137235623) := by decide +kernel
private theorem ug_w16_stage5_4 : pluckerChunk 148 46 46 20 194 16 23 cML_ug_w16_stage5 rIL_ug_w16_stage5 567 26 110 3487983 137235623 = (3986546, 182718995) := by decide +kernel
private theorem ug_w16_stage5_5 : pluckerChunk 148 46 46 20 194 16 23 cML_ug_w16_stage5 rIL_ug_w16_stage5 567 26 84 3986546 182718995 = (4122427, 198386923) := by decide +kernel
private theorem ug_w16_stage5_6 : pluckerChunk 148 46 46 20 194 16 23 cML_ug_w16_stage5 rIL_ug_w16_stage5 567 26 58 4122427 198386923 = (4123246, 198501612) := by decide +kernel
private theorem ug_w16_stage5_7 : pluckerChunk 148 46 46 20 194 16 23 cML_ug_w16_stage5 rIL_ug_w16_stage5 567 26 32 4123246 198501612 = (4123246, 198501612) := by decide +kernel
private theorem ug_w16_stage5_8 : pluckerChunk 148 46 46 20 194 16 23 cML_ug_w16_stage5 rIL_ug_w16_stage5 567 26 6 4123246 198501612 = (4123246, 198501612) := by decide +kernel
private theorem ug_w16_stage5_9 : pluckerChunk 148 46 46 20 194 16 23 cML_ug_w16_stage5 rIL_ug_w16_stage5 567 6 0 4123246 198501612 = (4123246, 198501612) := by decide +kernel
private theorem ug_w16_stage5 : pluckerUGFast 148 46 46 20 194 16 = (4123246, 198501612) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_stage5 root_ug_w16_stage5 cm_ug_w16_stage5 rl_ug_w16_stage5
  rw [show 46 + 194 = 26 + 214 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage5_0]
  rw [show 214 = 26 + 188 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage5_1]
  rw [show 188 = 26 + 162 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage5_2]
  rw [show 162 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage5_3]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage5_4]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage5_5]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage5_6]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage5_7]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage5_8]
  exact ug_w16_stage5_9
private def cML_other_w16_stage5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 377, 396, 414, 431, 447, 462, 476, 489, 501, 512, 522, 531, 539, 546, 552, 557, 561, 564, 566]
private def rIL_other_w16_stage5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553]
private theorem cMF_other_w16_stage5 : cFastB 46 46 20 194 46 46 = 567 := by decide +kernel
private theorem root_other_w16_stage5 : Nat.sqrt 567 = 23 := by decide +kernel
private theorem cm_other_w16_stage5 : buildCMid 46 46 20 194 (nmin (148 + 1) 46) 0 = cML_other_w16_stage5 := by decide +kernel
private theorem rl_other_w16_stage5 : buildRInf 16 567 200 1 = rIL_other_w16_stage5 := by decide +kernel
private theorem other_w16_stage5_0 : pluckerChunk 148 46 46 20 194 16 23 cML_other_w16_stage5 rIL_other_w16_stage5 567 26 214 0 0 = (208985, 3936645) := by decide +kernel
private theorem other_w16_stage5_1 : pluckerChunk 148 46 46 20 194 16 23 cML_other_w16_stage5 rIL_other_w16_stage5 567 26 188 208985 3936645 = (1341080, 28980610) := by decide +kernel
private theorem other_w16_stage5_2 : pluckerChunk 148 46 46 20 194 16 23 cML_other_w16_stage5 rIL_other_w16_stage5 567 26 162 1341080 28980610 = (2606128, 79348326) := by decide +kernel
private theorem other_w16_stage5_3 : pluckerChunk 148 46 46 20 194 16 23 cML_other_w16_stage5 rIL_other_w16_stage5 567 26 136 2606128 79348326 = (3487983, 137235623) := by decide +kernel
private theorem other_w16_stage5_4 : pluckerChunk 148 46 46 20 194 16 23 cML_other_w16_stage5 rIL_other_w16_stage5 567 26 110 3487983 137235623 = (3986546, 182718995) := by decide +kernel
private theorem other_w16_stage5_5 : pluckerChunk 148 46 46 20 194 16 23 cML_other_w16_stage5 rIL_other_w16_stage5 567 26 84 3986546 182718995 = (4122427, 198386923) := by decide +kernel
private theorem other_w16_stage5_6 : pluckerChunk 148 46 46 20 194 16 23 cML_other_w16_stage5 rIL_other_w16_stage5 567 26 58 4122427 198386923 = (4123246, 198501612) := by decide +kernel
private theorem other_w16_stage5_7 : pluckerChunk 148 46 46 20 194 16 23 cML_other_w16_stage5 rIL_other_w16_stage5 567 26 32 4123246 198501612 = (4123246, 198501612) := by decide +kernel
private theorem other_w16_stage5_8 : pluckerChunk 148 46 46 20 194 16 23 cML_other_w16_stage5 rIL_other_w16_stage5 567 26 6 4123246 198501612 = (4123246, 198501612) := by decide +kernel
private theorem other_w16_stage5_9 : pluckerChunk 148 46 46 20 194 16 23 cML_other_w16_stage5 rIL_other_w16_stage5 567 6 0 4123246 198501612 = (4123246, 198501612) := by decide +kernel
private theorem other_w16_stage5 : pluckerUGFast 148 46 46 20 194 16 = (4123246, 198501612) := by
  apply pluckerUGFast_of_chunk cMF_other_w16_stage5 root_other_w16_stage5 cm_other_w16_stage5 rl_other_w16_stage5
  rw [show 46 + 194 = 26 + 214 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage5_0]
  rw [show 214 = 26 + 188 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage5_1]
  rw [show 188 = 26 + 162 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage5_2]
  rw [show 162 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage5_3]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage5_4]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage5_5]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage5_6]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage5_7]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage5_8]
  exact other_w16_stage5_9
theorem w16_stage5 : skewCheck 3281 3349 25000 16 ⟨109,148,46,46,20,16,118⟩ = true :=
  skewCheck_of_vals stats_w16_stage5 rank_w16_stage5 other_w16_stage5 ug_w16_stage5 (by decide +kernel)

private theorem stats_w16_stage6 : triStatsFast 157 47 47 17 = (75051, 6743523, 2211642) := by decide +kernel
private theorem rank_w16_stage6_0 : triRankChunk 115 47 47 17 70 88 0 = 348615 := by decide +kernel
private theorem rank_w16_stage6_1 : triRankChunk 115 47 47 17 70 18 348615 = 2415267 := by decide +kernel
private theorem rank_w16_stage6_2 : triRankChunk 115 47 47 17 18 0 2415267 = 2531832 := by decide +kernel
private theorem rank_w16_stage6 : triRankFastB 115 157 47 47 17 = 2531832 := by
  apply triRankFastB_of_chunk
  rw [show 157 + 1 = 70 + 88 by decide, triRankChunk_add, Nat.zero_add, rank_w16_stage6_0]
  rw [show 88 = 70 + 18 by decide, triRankChunk_add, Nat.zero_add, rank_w16_stage6_1]
  exact rank_w16_stage6_2
private def cML_ug_w16_stage6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 387, 405, 422, 438, 453, 467, 480, 492, 503, 513, 522, 530, 537, 543, 548, 552, 555, 557]
private def rIL_ug_w16_stage6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555]
private theorem cMF_ug_w16_stage6 : cFastB 47 47 17 204 47 47 = 558 := by decide +kernel
private theorem root_ug_w16_stage6 : Nat.sqrt 558 = 23 := by decide +kernel
private theorem cm_ug_w16_stage6 : buildCMid 47 47 17 204 (nmin (157 + 1) 47) 0 = cML_ug_w16_stage6 := by decide +kernel
private theorem rl_ug_w16_stage6 : buildRInf 14 558 200 1 = rIL_ug_w16_stage6 := by decide +kernel
private theorem ug_w16_stage6_0 : pluckerChunk 157 47 47 17 204 14 23 cML_ug_w16_stage6 rIL_ug_w16_stage6 558 26 225 0 0 = (228004, 3838456) := by decide +kernel
private theorem ug_w16_stage6_1 : pluckerChunk 157 47 47 17 204 14 23 cML_ug_w16_stage6 rIL_ug_w16_stage6 558 26 199 228004 3838456 = (1453320, 28563188) := by decide +kernel
private theorem ug_w16_stage6_2 : pluckerChunk 157 47 47 17 204 14 23 cML_ug_w16_stage6 rIL_ug_w16_stage6 558 26 173 1453320 28563188 = (2860153, 80957400) := by decide +kernel
private theorem ug_w16_stage6_3 : pluckerChunk 157 47 47 17 204 14 23 cML_ug_w16_stage6 rIL_ug_w16_stage6 558 26 147 2860153 80957400 = (3890273, 145946779) := by decide +kernel
private theorem ug_w16_stage6_4 : pluckerChunk 157 47 47 17 204 14 23 cML_ug_w16_stage6 rIL_ug_w16_stage6 558 26 121 3890273 145946779 = (4543185, 203960514) := by decide +kernel
private theorem ug_w16_stage6_5 : pluckerChunk 157 47 47 17 204 14 23 cML_ug_w16_stage6 rIL_ug_w16_stage6 558 26 95 4543185 203960514 = (4820674, 235593619) := by decide +kernel
private theorem ug_w16_stage6_6 : pluckerChunk 157 47 47 17 204 14 23 cML_ug_w16_stage6 rIL_ug_w16_stage6 558 26 69 4820674 235593619 = (4843453, 238713667) := by decide +kernel
private theorem ug_w16_stage6_7 : pluckerChunk 157 47 47 17 204 14 23 cML_ug_w16_stage6 rIL_ug_w16_stage6 558 26 43 4843453 238713667 = (4843453, 238713667) := by decide +kernel
private theorem ug_w16_stage6_8 : pluckerChunk 157 47 47 17 204 14 23 cML_ug_w16_stage6 rIL_ug_w16_stage6 558 26 17 4843453 238713667 = (4843453, 238713667) := by decide +kernel
private theorem ug_w16_stage6_9 : pluckerChunk 157 47 47 17 204 14 23 cML_ug_w16_stage6 rIL_ug_w16_stage6 558 17 0 4843453 238713667 = (4843453, 238713667) := by decide +kernel
private theorem ug_w16_stage6 : pluckerUGFast 157 47 47 17 204 14 = (4843453, 238713667) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_stage6 root_ug_w16_stage6 cm_ug_w16_stage6 rl_ug_w16_stage6
  rw [show 47 + 204 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage6_0]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage6_1]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage6_2]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage6_3]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage6_4]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage6_5]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage6_6]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage6_7]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage6_8]
  exact ug_w16_stage6_9
private def cML_other_w16_stage6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 387, 405, 422, 438, 453, 467, 480, 492, 503, 513, 522, 530, 537, 543, 548, 552, 555, 557]
private def rIL_other_w16_stage6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533]
private theorem cMF_other_w16_stage6 : cFastB 47 47 17 204 47 47 = 558 := by decide +kernel
private theorem root_other_w16_stage6 : Nat.sqrt 558 = 23 := by decide +kernel
private theorem cm_other_w16_stage6 : buildCMid 47 47 17 204 (nmin (157 + 1) 47) 0 = cML_other_w16_stage6 := by decide +kernel
private theorem rl_other_w16_stage6 : buildRInf 17 558 200 1 = rIL_other_w16_stage6 := by decide +kernel
private theorem other_w16_stage6_0 : pluckerChunk 157 47 47 17 204 17 23 cML_other_w16_stage6 rIL_other_w16_stage6 558 26 225 0 0 = (222817, 4419694) := by decide +kernel
private theorem other_w16_stage6_1 : pluckerChunk 157 47 47 17 204 17 23 cML_other_w16_stage6 rIL_other_w16_stage6 558 26 199 222817 4419694 = (1416603, 32129302) := by decide +kernel
private theorem other_w16_stage6_2 : pluckerChunk 157 47 47 17 204 17 23 cML_other_w16_stage6 rIL_other_w16_stage6 558 26 173 1416603 32129302 = (2773321, 87358163) := by decide +kernel
private theorem other_w16_stage6_3 : pluckerChunk 157 47 47 17 204 17 23 cML_other_w16_stage6 rIL_other_w16_stage6 558 26 147 2773321 87358163 = (3752897, 152592332) := by decide +kernel
private theorem other_w16_stage6_4 : pluckerChunk 157 47 47 17 204 17 23 cML_other_w16_stage6 rIL_other_w16_stage6 558 26 121 3752897 152592332 = (4355265, 208222569) := by decide +kernel
private theorem other_w16_stage6_5 : pluckerChunk 157 47 47 17 204 17 23 cML_other_w16_stage6 rIL_other_w16_stage6 558 26 95 4355265 208222569 = (4584521, 235129091) := by decide +kernel
private theorem other_w16_stage6_6 : pluckerChunk 157 47 47 17 204 17 23 cML_other_w16_stage6 rIL_other_w16_stage6 558 26 69 4584521 235129091 = (4595042, 236609472) := by decide +kernel
private theorem other_w16_stage6_7 : pluckerChunk 157 47 47 17 204 17 23 cML_other_w16_stage6 rIL_other_w16_stage6 558 26 43 4595042 236609472 = (4595042, 236609472) := by decide +kernel
private theorem other_w16_stage6_8 : pluckerChunk 157 47 47 17 204 17 23 cML_other_w16_stage6 rIL_other_w16_stage6 558 26 17 4595042 236609472 = (4595042, 236609472) := by decide +kernel
private theorem other_w16_stage6_9 : pluckerChunk 157 47 47 17 204 17 23 cML_other_w16_stage6 rIL_other_w16_stage6 558 17 0 4595042 236609472 = (4595042, 236609472) := by decide +kernel
private theorem other_w16_stage6 : pluckerUGFast 157 47 47 17 204 17 = (4595042, 236609472) := by
  apply pluckerUGFast_of_chunk cMF_other_w16_stage6 root_other_w16_stage6 cm_other_w16_stage6 rl_other_w16_stage6
  rw [show 47 + 204 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage6_0]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage6_1]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage6_2]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage6_3]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage6_4]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage6_5]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage6_6]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage6_7]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage6_8]
  exact other_w16_stage6_9
theorem w16_stage6 : skewCheck 3281 3349 25000 17 ⟨115,157,47,47,17,14,118⟩ = true :=
  skewCheck_of_vals stats_w16_stage6 rank_w16_stage6 other_w16_stage6 ug_w16_stage6 (by decide +kernel)

private theorem stats_w16_stage7 : triStatsFast 134 40 40 14 = (46575, 3570210, 1160995) := by decide +kernel
private theorem rank_w16_stage7_0 : triRankChunk 98 40 40 14 70 65 0 = 302309 := by decide +kernel
private theorem rank_w16_stage7_1 : triRankChunk 98 40 40 14 65 0 302309 = 1339040 := by decide +kernel
private theorem rank_w16_stage7 : triRankFastB 98 134 40 40 14 = 1339040 := by
  apply triRankFastB_of_chunk
  rw [show 134 + 1 = 70 + 65 by decide, triRankChunk_add, Nat.zero_add, rank_w16_stage7_0]
  exact rank_w16_stage7_1
private def cML_ug_w16_stage7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 285, 300, 314, 327, 339, 350, 360, 369, 377, 384, 390, 395, 399, 402, 404]
private def rIL_ug_w16_stage7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391]
private theorem cMF_ug_w16_stage7 : cFastB 40 40 14 174 40 40 = 405 := by decide +kernel
private theorem root_ug_w16_stage7 : Nat.sqrt 405 = 20 := by decide +kernel
private theorem cm_ug_w16_stage7 : buildCMid 40 40 14 174 (nmin (134 + 1) 40) 0 = cML_ug_w16_stage7 := by decide +kernel
private theorem rl_ug_w16_stage7 : buildRInf 12 405 200 1 = rIL_ug_w16_stage7 := by decide +kernel
private theorem ug_w16_stage7_0 : pluckerChunk 134 40 40 14 174 12 20 cML_ug_w16_stage7 rIL_ug_w16_stage7 405 26 188 0 0 = (191695, 2844575) := by decide +kernel
private theorem ug_w16_stage7_1 : pluckerChunk 134 40 40 14 174 12 20 cML_ug_w16_stage7 rIL_ug_w16_stage7 405 26 162 191695 2844575 = (1054822, 20210868) := by decide +kernel
private theorem ug_w16_stage7_2 : pluckerChunk 134 40 40 14 174 12 20 cML_ug_w16_stage7 rIL_ug_w16_stage7 405 26 136 1054822 20210868 = (1825189, 52069240) := by decide +kernel
private theorem ug_w16_stage7_3 : pluckerChunk 134 40 40 14 174 12 20 cML_ug_w16_stage7 rIL_ug_w16_stage7 405 26 110 1825189 52069240 = (2321776, 85383716) := by decide +kernel
private theorem ug_w16_stage7_4 : pluckerChunk 134 40 40 14 174 12 20 cML_ug_w16_stage7 rIL_ug_w16_stage7 405 26 84 2321776 85383716 = (2544839, 105942125) := by decide +kernel
private theorem ug_w16_stage7_5 : pluckerChunk 134 40 40 14 174 12 20 cML_ug_w16_stage7 rIL_ug_w16_stage7 405 26 58 2544839 105942125 = (2565650, 108323950) := by decide +kernel
private theorem ug_w16_stage7_6 : pluckerChunk 134 40 40 14 174 12 20 cML_ug_w16_stage7 rIL_ug_w16_stage7 405 26 32 2565650 108323950 = (2565650, 108323950) := by decide +kernel
private theorem ug_w16_stage7_7 : pluckerChunk 134 40 40 14 174 12 20 cML_ug_w16_stage7 rIL_ug_w16_stage7 405 26 6 2565650 108323950 = (2565650, 108323950) := by decide +kernel
private theorem ug_w16_stage7_8 : pluckerChunk 134 40 40 14 174 12 20 cML_ug_w16_stage7 rIL_ug_w16_stage7 405 6 0 2565650 108323950 = (2565650, 108323950) := by decide +kernel
private theorem ug_w16_stage7 : pluckerUGFast 134 40 40 14 174 12 = (2565650, 108323950) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_stage7 root_ug_w16_stage7 cm_ug_w16_stage7 rl_ug_w16_stage7
  rw [show 40 + 174 = 26 + 188 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage7_0]
  rw [show 188 = 26 + 162 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage7_1]
  rw [show 162 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage7_2]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage7_3]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage7_4]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage7_5]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage7_6]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage7_7]
  exact ug_w16_stage7_8
private def cML_other_w16_stage7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 285, 300, 314, 327, 339, 350, 360, 369, 377, 384, 390, 395, 399, 402, 404]
private def rIL_other_w16_stage7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387]
private theorem cMF_other_w16_stage7 : cFastB 40 40 14 174 40 40 = 405 := by decide +kernel
private theorem root_other_w16_stage7 : Nat.sqrt 405 = 20 := by decide +kernel
private theorem cm_other_w16_stage7 : buildCMid 40 40 14 174 (nmin (134 + 1) 40) 0 = cML_other_w16_stage7 := by decide +kernel
private theorem rl_other_w16_stage7 : buildRInf 14 405 200 1 = rIL_other_w16_stage7 := by decide +kernel
private theorem other_w16_stage7_0 : pluckerChunk 134 40 40 14 174 14 20 cML_other_w16_stage7 rIL_other_w16_stage7 405 26 188 0 0 = (188237, 3169823) := by decide +kernel
private theorem other_w16_stage7_1 : pluckerChunk 134 40 40 14 174 14 20 cML_other_w16_stage7 rIL_other_w16_stage7 405 26 162 188237 3169823 = (1032470, 21930454) := by decide +kernel
private theorem other_w16_stage7_2 : pluckerChunk 134 40 40 14 174 14 20 cML_other_w16_stage7 rIL_other_w16_stage7 405 26 136 1032470 21930454 = (1778267, 54519478) := by decide +kernel
private theorem other_w16_stage7_3 : pluckerChunk 134 40 40 14 174 14 20 cML_other_w16_stage7 rIL_other_w16_stage7 405 26 110 1778267 54519478 = (2250284, 87286966) := by decide +kernel
private theorem other_w16_stage7_4 : pluckerChunk 134 40 40 14 174 14 20 cML_other_w16_stage7 rIL_other_w16_stage7 405 26 84 2250284 87286966 = (2449146, 106057646) := by decide +kernel
private theorem other_w16_stage7_5 : pluckerChunk 134 40 40 14 174 14 20 cML_other_w16_stage7 rIL_other_w16_stage7 405 26 58 2449146 106057646 = (2462270, 107590015) := by decide +kernel
private theorem other_w16_stage7_6 : pluckerChunk 134 40 40 14 174 14 20 cML_other_w16_stage7 rIL_other_w16_stage7 405 26 32 2462270 107590015 = (2462270, 107590015) := by decide +kernel
private theorem other_w16_stage7_7 : pluckerChunk 134 40 40 14 174 14 20 cML_other_w16_stage7 rIL_other_w16_stage7 405 26 6 2462270 107590015 = (2462270, 107590015) := by decide +kernel
private theorem other_w16_stage7_8 : pluckerChunk 134 40 40 14 174 14 20 cML_other_w16_stage7 rIL_other_w16_stage7 405 6 0 2462270 107590015 = (2462270, 107590015) := by decide +kernel
private theorem other_w16_stage7 : pluckerUGFast 134 40 40 14 174 14 = (2462270, 107590015) := by
  apply pluckerUGFast_of_chunk cMF_other_w16_stage7 root_other_w16_stage7 cm_other_w16_stage7 rl_other_w16_stage7
  rw [show 40 + 174 = 26 + 188 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage7_0]
  rw [show 188 = 26 + 162 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage7_1]
  rw [show 162 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage7_2]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage7_3]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage7_4]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage7_5]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage7_6]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage7_7]
  exact other_w16_stage7_8
theorem w16_stage7 : skewCheck 3281 3349 25000 14 ⟨98,134,40,40,14,12,116⟩ = true :=
  skewCheck_of_vals stats_w16_stage7 rank_w16_stage7 other_w16_stage7 ug_w16_stage7 (by decide +kernel)

private theorem stats_w16_stage8 : triStatsFast 123 36 36 12 = (34450, 2418000, 766766) := by decide +kernel
private theorem rank_w16_stage8_0 : triRankChunk 90 36 36 12 70 54 0 = 266080 := by decide +kernel
private theorem rank_w16_stage8_1 : triRankChunk 90 36 36 12 54 0 266080 = 914455 := by decide +kernel
private theorem rank_w16_stage8 : triRankFastB 90 123 36 36 12 = 914455 := by
  apply triRankFastB_of_chunk
  rw [show 123 + 1 = 70 + 54 by decide, triRankChunk_add, Nat.zero_add, rank_w16_stage8_0]
  exact rank_w16_stage8_1
private def cML_ug_w16_stage8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 247, 259, 270, 280, 289, 297, 304, 310, 315, 319, 322, 324]
private def rIL_ug_w16_stage8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308]
private theorem cMF_ug_w16_stage8 : cFastB 36 36 12 159 36 36 = 325 := by decide +kernel
private theorem root_ug_w16_stage8 : Nat.sqrt 325 = 18 := by decide +kernel
private theorem cm_ug_w16_stage8 : buildCMid 36 36 12 159 (nmin (123 + 1) 36) 0 = cML_ug_w16_stage8 := by decide +kernel
private theorem rl_ug_w16_stage8 : buildRInf 11 325 200 1 = rIL_ug_w16_stage8 := by decide +kernel
private theorem ug_w16_stage8_0 : pluckerChunk 123 36 36 12 159 11 18 cML_ug_w16_stage8 rIL_ug_w16_stage8 325 26 169 0 0 = (174405, 2414040) := by decide +kernel
private theorem ug_w16_stage8_1 : pluckerChunk 123 36 36 12 159 11 18 cML_ug_w16_stage8 rIL_ug_w16_stage8 325 26 143 174405 2414040 = (838079, 16248138) := by decide +kernel
private theorem ug_w16_stage8_2 : pluckerChunk 123 36 36 12 159 11 18 cML_ug_w16_stage8 rIL_ug_w16_stage8 325 26 117 838079 16248138 = (1357000, 39064113) := by decide +kernel
private theorem ug_w16_stage8_3 : pluckerChunk 123 36 36 12 159 11 18 cML_ug_w16_stage8 rIL_ug_w16_stage8 325 26 91 1357000 39064113 = (1656221, 59863580) := by decide +kernel
private theorem ug_w16_stage8_4 : pluckerChunk 123 36 36 12 159 11 18 cML_ug_w16_stage8 rIL_ug_w16_stage8 325 26 65 1656221 59863580 = (1742233, 67881615) := by decide +kernel
private theorem ug_w16_stage8_5 : pluckerChunk 123 36 36 12 159 11 18 cML_ug_w16_stage8 rIL_ug_w16_stage8 325 26 39 1742233 67881615 = (1742622, 67927031) := by decide +kernel
private theorem ug_w16_stage8_6 : pluckerChunk 123 36 36 12 159 11 18 cML_ug_w16_stage8 rIL_ug_w16_stage8 325 26 13 1742622 67927031 = (1742622, 67927031) := by decide +kernel
private theorem ug_w16_stage8_7 : pluckerChunk 123 36 36 12 159 11 18 cML_ug_w16_stage8 rIL_ug_w16_stage8 325 13 0 1742622 67927031 = (1742622, 67927031) := by decide +kernel
private theorem ug_w16_stage8 : pluckerUGFast 123 36 36 12 159 11 = (1742622, 67927031) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_stage8 root_ug_w16_stage8 cm_ug_w16_stage8 rl_ug_w16_stage8
  rw [show 36 + 159 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage8_0]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage8_1]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage8_2]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage8_3]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage8_4]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage8_5]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage8_6]
  exact ug_w16_stage8_7
private def cML_other_w16_stage8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 247, 259, 270, 280, 289, 297, 304, 310, 315, 319, 322, 324]
private def rIL_other_w16_stage8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318]
private theorem cMF_other_w16_stage8 : cFastB 36 36 12 159 36 36 = 325 := by decide +kernel
private theorem root_other_w16_stage8 : Nat.sqrt 325 = 18 := by decide +kernel
private theorem cm_other_w16_stage8 : buildCMid 36 36 12 159 (nmin (123 + 1) 36) 0 = cML_other_w16_stage8 := by decide +kernel
private theorem rl_other_w16_stage8 : buildRInf 12 325 200 1 = rIL_other_w16_stage8 := by decide +kernel
private theorem other_w16_stage8_0 : pluckerChunk 123 36 36 12 159 12 18 cML_other_w16_stage8 rIL_other_w16_stage8 325 26 169 0 0 = (172676, 2562832) := by decide +kernel
private theorem other_w16_stage8_1 : pluckerChunk 123 36 36 12 159 12 18 cML_other_w16_stage8 rIL_other_w16_stage8 325 26 143 172676 2562832 = (827967, 16927115) := by decide +kernel
private theorem other_w16_stage8_2 : pluckerChunk 123 36 36 12 159 12 18 cML_other_w16_stage8 rIL_other_w16_stage8 325 26 117 827967 16927115 = (1337008, 39903952) := by decide +kernel
private theorem other_w16_stage8_3 : pluckerChunk 123 36 36 12 159 12 18 cML_other_w16_stage8 rIL_other_w16_stage8 325 26 91 1337008 39903952 = (1626349, 60350521) := by decide +kernel
private theorem other_w16_stage8_4 : pluckerChunk 123 36 36 12 159 12 18 cML_other_w16_stage8 rIL_other_w16_stage8 325 26 65 1626349 60350521 = (1704065, 67670420) := by decide +kernel
private theorem other_w16_stage8_5 : pluckerChunk 123 36 36 12 159 12 18 cML_other_w16_stage8 rIL_other_w16_stage8 325 26 39 1704065 67670420 = (1704199, 67686307) := by decide +kernel
private theorem other_w16_stage8_6 : pluckerChunk 123 36 36 12 159 12 18 cML_other_w16_stage8 rIL_other_w16_stage8 325 26 13 1704199 67686307 = (1704199, 67686307) := by decide +kernel
private theorem other_w16_stage8_7 : pluckerChunk 123 36 36 12 159 12 18 cML_other_w16_stage8 rIL_other_w16_stage8 325 13 0 1704199 67686307 = (1704199, 67686307) := by decide +kernel
private theorem other_w16_stage8 : pluckerUGFast 123 36 36 12 159 12 = (1704199, 67686307) := by
  apply pluckerUGFast_of_chunk cMF_other_w16_stage8 root_other_w16_stage8 cm_other_w16_stage8 rl_other_w16_stage8
  rw [show 36 + 159 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage8_0]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage8_1]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage8_2]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage8_3]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage8_4]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage8_5]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage8_6]
  exact other_w16_stage8_7
theorem w16_stage8 : skewCheck 3281 3349 25000 12 ⟨90,123,36,36,12,11,119⟩ = true :=
  skewCheck_of_vals stats_w16_stage8 rank_w16_stage8 other_w16_stage8 ug_w16_stage8 (by decide +kernel)

private theorem stats_w16_stage9 : triStatsFast 115 34 34 14 = (31185, 2049495, 675570) := by decide +kernel
private theorem rank_w16_stage9_0 : triRankChunk 84 34 34 14 70 46 0 = 275831 := by decide +kernel
private theorem rank_w16_stage9_1 : triRankChunk 84 34 34 14 46 0 275831 = 768701 := by decide +kernel
private theorem rank_w16_stage9 : triRankFastB 84 115 34 34 14 = 768701 := by
  apply triRankFastB_of_chunk
  rw [show 115 + 1 = 70 + 46 by decide, triRankChunk_add, Nat.zero_add, rank_w16_stage9_0]
  exact rank_w16_stage9_1
private def cML_ug_w16_stage9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 224, 237, 249, 260, 270, 279, 287, 294, 300, 305, 309, 312, 314]
private def rIL_ug_w16_stage9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297]
private theorem cMF_ug_w16_stage9 : cFastB 34 34 14 149 34 34 = 315 := by decide +kernel
private theorem root_ug_w16_stage9 : Nat.sqrt 315 = 17 := by decide +kernel
private theorem cm_ug_w16_stage9 : buildCMid 34 34 14 149 (nmin (115 + 1) 34) 0 = cML_ug_w16_stage9 := by decide +kernel
private theorem rl_ug_w16_stage9 : buildRInf 10 315 200 1 = rIL_ug_w16_stage9 := by decide +kernel
private theorem ug_w16_stage9_0 : pluckerChunk 115 34 34 14 149 10 17 cML_ug_w16_stage9 rIL_ug_w16_stage9 315 26 157 0 0 = (162302, 2084550) := by decide +kernel
private theorem ug_w16_stage9_1 : pluckerChunk 115 34 34 14 149 10 17 cML_ug_w16_stage9 rIL_ug_w16_stage9 315 26 131 162302 2084550 = (766856, 14308460) := by decide +kernel
private theorem ug_w16_stage9_2 : pluckerChunk 115 34 34 14 149 10 17 cML_ug_w16_stage9 rIL_ug_w16_stage9 315 26 105 766856 14308460 = (1212093, 33823410) := by decide +kernel
private theorem ug_w16_stage9_3 : pluckerChunk 115 34 34 14 149 10 17 cML_ug_w16_stage9 rIL_ug_w16_stage9 315 26 79 1212093 33823410 = (1444390, 49873183) := by decide +kernel
private theorem ug_w16_stage9_4 : pluckerChunk 115 34 34 14 149 10 17 cML_ug_w16_stage9 rIL_ug_w16_stage9 315 26 53 1444390 49873183 = (1486307, 53698402) := by decide +kernel
private theorem ug_w16_stage9_5 : pluckerChunk 115 34 34 14 149 10 17 cML_ug_w16_stage9 rIL_ug_w16_stage9 315 26 27 1486307 53698402 = (1486307, 53698402) := by decide +kernel
private theorem ug_w16_stage9_6 : pluckerChunk 115 34 34 14 149 10 17 cML_ug_w16_stage9 rIL_ug_w16_stage9 315 26 1 1486307 53698402 = (1486307, 53698402) := by decide +kernel
private theorem ug_w16_stage9_7 : pluckerChunk 115 34 34 14 149 10 17 cML_ug_w16_stage9 rIL_ug_w16_stage9 315 1 0 1486307 53698402 = (1486307, 53698402) := by decide +kernel
private theorem ug_w16_stage9 : pluckerUGFast 115 34 34 14 149 10 = (1486307, 53698402) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_stage9 root_ug_w16_stage9 cm_ug_w16_stage9 rl_ug_w16_stage9
  rw [show 34 + 149 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage9_0]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage9_1]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage9_2]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage9_3]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage9_4]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage9_5]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage9_6]
  exact ug_w16_stage9_7
private def cML_other_w16_stage9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 224, 237, 249, 260, 270, 279, 287, 294, 300, 305, 309, 312, 314]
private def rIL_other_w16_stage9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310]
private theorem cMF_other_w16_stage9 : cFastB 34 34 14 149 34 34 = 315 := by decide +kernel
private theorem root_other_w16_stage9 : Nat.sqrt 315 = 17 := by decide +kernel
private theorem cm_other_w16_stage9 : buildCMid 34 34 14 149 (nmin (115 + 1) 34) 0 = cML_other_w16_stage9 := by decide +kernel
private theorem rl_other_w16_stage9 : buildRInf 14 315 200 1 = rIL_other_w16_stage9 := by decide +kernel
private theorem other_w16_stage9_0 : pluckerChunk 115 34 34 14 149 14 17 cML_other_w16_stage9 rIL_other_w16_stage9 315 26 157 0 0 = (155386, 2617474) := by decide +kernel
private theorem other_w16_stage9_1 : pluckerChunk 115 34 34 14 149 14 17 cML_other_w16_stage9 rIL_other_w16_stage9 315 26 131 155386 2617474 = (726781, 16626574) := by decide +kernel
private theorem other_w16_stage9_2 : pluckerChunk 115 34 34 14 149 14 17 cML_other_w16_stage9 rIL_other_w16_stage9 315 26 105 726781 16626574 = (1134526, 36356414) := by decide +kernel
private theorem other_w16_stage9_3 : pluckerChunk 115 34 34 14 149 14 17 cML_other_w16_stage9 rIL_other_w16_stage9 315 26 79 1134526 36356414 = (1329336, 50671808) := by decide +kernel
private theorem other_w16_stage9_4 : pluckerChunk 115 34 34 14 149 14 17 cML_other_w16_stage9 rIL_other_w16_stage9 315 26 53 1329336 50671808 = (1351541, 52783987) := by decide +kernel
private theorem other_w16_stage9_5 : pluckerChunk 115 34 34 14 149 14 17 cML_other_w16_stage9 rIL_other_w16_stage9 315 26 27 1351541 52783987 = (1351541, 52783987) := by decide +kernel
private theorem other_w16_stage9_6 : pluckerChunk 115 34 34 14 149 14 17 cML_other_w16_stage9 rIL_other_w16_stage9 315 26 1 1351541 52783987 = (1351541, 52783987) := by decide +kernel
private theorem other_w16_stage9_7 : pluckerChunk 115 34 34 14 149 14 17 cML_other_w16_stage9 rIL_other_w16_stage9 315 1 0 1351541 52783987 = (1351541, 52783987) := by decide +kernel
private theorem other_w16_stage9 : pluckerUGFast 115 34 34 14 149 14 = (1351541, 52783987) := by
  apply pluckerUGFast_of_chunk cMF_other_w16_stage9 root_other_w16_stage9 cm_other_w16_stage9 rl_other_w16_stage9
  rw [show 34 + 149 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage9_0]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage9_1]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage9_2]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage9_3]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage9_4]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage9_5]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage9_6]
  exact other_w16_stage9_7
theorem w16_stage9 : skewCheck 3281 3349 25000 14 ⟨84,115,34,34,14,10,119⟩ = true :=
  skewCheck_of_vals stats_w16_stage9 rank_w16_stage9 other_w16_stage9 ug_w16_stage9 (by decide +kernel)

private theorem stats_w16_stage10 : triStatsFast 86 25 25 11 = (13410, 657690, 214568) := by decide +kernel
private theorem rank_w16_stage10_0 : triRankChunk 63 25 25 11 70 17 0 = 202853 := by decide +kernel
private theorem rank_w16_stage10_1 : triRankChunk 63 25 25 11 17 0 202853 = 250403 := by decide +kernel
private theorem rank_w16_stage10 : triRankFastB 63 86 25 25 11 = 250403 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, rank_w16_stage10_0]
  exact rank_w16_stage10_1
private def cML_ug_w16_stage10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_ug_w16_stage10 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165]
private theorem cMF_ug_w16_stage10 : cFastB 25 25 11 111 25 25 = 180 := by decide +kernel
private theorem root_ug_w16_stage10 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_ug_w16_stage10 : buildCMid 25 25 11 111 (nmin (86 + 1) 25) 0 = cML_ug_w16_stage10 := by decide +kernel
private theorem rl_ug_w16_stage10 : buildRInf 5 180 200 1 = rIL_ug_w16_stage10 := by decide +kernel
private theorem ug_w16_stage10_0 : pluckerChunk 86 25 25 11 111 5 13 cML_ug_w16_stage10 rIL_ug_w16_stage10 180 26 110 0 0 = (120587, 948365) := by decide +kernel
private theorem ug_w16_stage10_1 : pluckerChunk 86 25 25 11 111 5 13 cML_ug_w16_stage10 rIL_ug_w16_stage10 180 26 84 120587 948365 = (371268, 5969312) := by decide +kernel
private theorem ug_w16_stage10_2 : pluckerChunk 86 25 25 11 111 5 13 cML_ug_w16_stage10 rIL_ug_w16_stage10 180 26 58 371268 5969312 = (501008, 11793182) := by decide +kernel
private theorem ug_w16_stage10_3 : pluckerChunk 86 25 25 11 111 5 13 cML_ug_w16_stage10 rIL_ug_w16_stage10 180 26 32 501008 11793182 = (522528, 13215010) := by decide +kernel
private theorem ug_w16_stage10_4 : pluckerChunk 86 25 25 11 111 5 13 cML_ug_w16_stage10 rIL_ug_w16_stage10 180 26 6 522528 13215010 = (522528, 13215010) := by decide +kernel
private theorem ug_w16_stage10_5 : pluckerChunk 86 25 25 11 111 5 13 cML_ug_w16_stage10 rIL_ug_w16_stage10 180 6 0 522528 13215010 = (522528, 13215010) := by decide +kernel
private theorem ug_w16_stage10 : pluckerUGFast 86 25 25 11 111 5 = (522528, 13215010) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_stage10 root_ug_w16_stage10 cm_ug_w16_stage10 rl_ug_w16_stage10
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage10_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage10_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage10_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage10_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage10_4]
  exact ug_w16_stage10_5
private def cML_other_w16_stage10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_other_w16_stage10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163]
private theorem cMF_other_w16_stage10 : cFastB 25 25 11 111 25 25 = 180 := by decide +kernel
private theorem root_other_w16_stage10 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_other_w16_stage10 : buildCMid 25 25 11 111 (nmin (86 + 1) 25) 0 = cML_other_w16_stage10 := by decide +kernel
private theorem rl_other_w16_stage10 : buildRInf 11 180 200 1 = rIL_other_w16_stage10 := by decide +kernel
private theorem other_w16_stage10_0 : pluckerChunk 86 25 25 11 111 11 13 cML_other_w16_stage10 rIL_other_w16_stage10 180 26 110 0 0 = (110231, 1528721) := by decide +kernel
private theorem other_w16_stage10_1 : pluckerChunk 86 25 25 11 111 11 13 cML_other_w16_stage10 rIL_other_w16_stage10 180 26 84 110231 1528721 = (327284, 7407390) := by decide +kernel
private theorem other_w16_stage10_2 : pluckerChunk 86 25 25 11 111 11 13 cML_other_w16_stage10 rIL_other_w16_stage10 180 26 58 327284 7407390 = (422657, 12344237) := by decide +kernel
private theorem other_w16_stage10_3 : pluckerChunk 86 25 25 11 111 11 13 cML_other_w16_stage10 rIL_other_w16_stage10 180 26 32 422657 12344237 = (428787, 12786498) := by decide +kernel
private theorem other_w16_stage10_4 : pluckerChunk 86 25 25 11 111 11 13 cML_other_w16_stage10 rIL_other_w16_stage10 180 26 6 428787 12786498 = (428787, 12786498) := by decide +kernel
private theorem other_w16_stage10_5 : pluckerChunk 86 25 25 11 111 11 13 cML_other_w16_stage10 rIL_other_w16_stage10 180 6 0 428787 12786498 = (428787, 12786498) := by decide +kernel
private theorem other_w16_stage10 : pluckerUGFast 86 25 25 11 111 11 = (428787, 12786498) := by
  apply pluckerUGFast_of_chunk cMF_other_w16_stage10 root_other_w16_stage10 cm_other_w16_stage10 rl_other_w16_stage10
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage10_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage10_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage10_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage10_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage10_4]
  exact other_w16_stage10_5
theorem w16_stage10 : skewCheck 3281 3349 25000 11 ⟨63,86,25,25,11,5,113⟩ = true :=
  skewCheck_of_vals stats_w16_stage10 rank_w16_stage10 other_w16_stage10 ug_w16_stage10 (by decide +kernel)

private theorem stats_w16_stage11 : triStatsFast 85 24 24 10 = (12210, 589820, 186560) := by decide +kernel
private theorem rank_w16_stage11_0 : triRankChunk 62 24 24 10 70 16 0 = 184605 := by decide +kernel
private theorem rank_w16_stage11_1 : triRankChunk 62 24 24 10 16 0 184605 = 224290 := by decide +kernel
private theorem rank_w16_stage11 : triRankFastB 62 85 24 24 10 = 224290 := by
  apply triRankFastB_of_chunk
  rw [show 85 + 1 = 70 + 16 by decide, triRankChunk_add, Nat.zero_add, rank_w16_stage11_0]
  exact rank_w16_stage11_1
private def cML_ug_w16_stage11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_ug_w16_stage11 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152]
private theorem cMF_ug_w16_stage11 : cFastB 24 24 10 109 24 24 = 165 := by decide +kernel
private theorem root_ug_w16_stage11 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem cm_ug_w16_stage11 : buildCMid 24 24 10 109 (nmin (85 + 1) 24) 0 = cML_ug_w16_stage11 := by decide +kernel
private theorem rl_ug_w16_stage11 : buildRInf 4 165 200 1 = rIL_ug_w16_stage11 := by decide +kernel
private theorem ug_w16_stage11_0 : pluckerChunk 85 24 24 10 109 4 12 cML_ug_w16_stage11 rIL_ug_w16_stage11 165 26 107 0 0 = (119133, 826356) := by decide +kernel
private theorem ug_w16_stage11_1 : pluckerChunk 85 24 24 10 109 4 12 cML_ug_w16_stage11 rIL_ug_w16_stage11 165 26 81 119133 826356 = (348598, 5321144) := by decide +kernel
private theorem ug_w16_stage11_2 : pluckerChunk 85 24 24 10 109 4 12 cML_ug_w16_stage11 rIL_ug_w16_stage11 165 26 55 348598 5321144 = (467249, 10590265) := by decide +kernel
private theorem ug_w16_stage11_3 : pluckerChunk 85 24 24 10 109 4 12 cML_ug_w16_stage11 rIL_ug_w16_stage11 165 26 29 467249 10590265 = (486851, 11874249) := by decide +kernel
private theorem ug_w16_stage11_4 : pluckerChunk 85 24 24 10 109 4 12 cML_ug_w16_stage11 rIL_ug_w16_stage11 165 26 3 486851 11874249 = (486851, 11874249) := by decide +kernel
private theorem ug_w16_stage11_5 : pluckerChunk 85 24 24 10 109 4 12 cML_ug_w16_stage11 rIL_ug_w16_stage11 165 3 0 486851 11874249 = (486851, 11874249) := by decide +kernel
private theorem ug_w16_stage11 : pluckerUGFast 85 24 24 10 109 4 = (486851, 11874249) := by
  apply pluckerUGFast_of_chunk cMF_ug_w16_stage11 root_ug_w16_stage11 cm_ug_w16_stage11 rl_ug_w16_stage11
  rw [show 24 + 109 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage11_0]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage11_1]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage11_2]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage11_3]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, ug_w16_stage11_4]
  exact ug_w16_stage11_5
private def cML_other_w16_stage11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_other_w16_stage11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146]
private theorem cMF_other_w16_stage11 : cFastB 24 24 10 109 24 24 = 165 := by decide +kernel
private theorem root_other_w16_stage11 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem cm_other_w16_stage11 : buildCMid 24 24 10 109 (nmin (85 + 1) 24) 0 = cML_other_w16_stage11 := by decide +kernel
private theorem rl_other_w16_stage11 : buildRInf 12 165 200 1 = rIL_other_w16_stage11 := by decide +kernel
private theorem other_w16_stage11_0 : pluckerChunk 85 24 24 10 109 12 12 cML_other_w16_stage11 rIL_other_w16_stage11 165 26 107 0 0 = (105438, 1578533) := by decide +kernel
private theorem other_w16_stage11_1 : pluckerChunk 85 24 24 10 109 12 12 cML_other_w16_stage11 rIL_other_w16_stage11 165 26 81 105438 1578533 = (293693, 7041370) := by decide +kernel
private theorem other_w16_stage11_2 : pluckerChunk 85 24 24 10 109 12 12 cML_other_w16_stage11 rIL_other_w16_stage11 165 26 55 293693 7041370 = (370445, 11141890) := by decide +kernel
private theorem other_w16_stage11_3 : pluckerChunk 85 24 24 10 109 12 12 cML_other_w16_stage11 rIL_other_w16_stage11 165 26 29 370445 11141890 = (373374, 11357934) := by decide +kernel
private theorem other_w16_stage11_4 : pluckerChunk 85 24 24 10 109 12 12 cML_other_w16_stage11 rIL_other_w16_stage11 165 26 3 373374 11357934 = (373374, 11357934) := by decide +kernel
private theorem other_w16_stage11_5 : pluckerChunk 85 24 24 10 109 12 12 cML_other_w16_stage11 rIL_other_w16_stage11 165 3 0 373374 11357934 = (373374, 11357934) := by decide +kernel
private theorem other_w16_stage11 : pluckerUGFast 85 24 24 10 109 12 = (373374, 11357934) := by
  apply pluckerUGFast_of_chunk cMF_other_w16_stage11 root_other_w16_stage11 cm_other_w16_stage11 rl_other_w16_stage11
  rw [show 24 + 109 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage11_0]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage11_1]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage11_2]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage11_3]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, other_w16_stage11_4]
  exact other_w16_stage11_5
theorem w16_stage11 : skewCheck 3281 3349 25000 12 ⟨62,85,24,24,10,4,119⟩ = true :=
  skewCheck_of_vals stats_w16_stage11 rank_w16_stage11 other_w16_stage11 ug_w16_stage11 (by decide +kernel)

theorem w16_window_dimensions : windowCheck win704016 = true :=
  windowCheck_of_rows (W := win704016) (by decide) (by decide) (by decide) r0 r0 r0 r0 r0 r0 r6 r7 r8 r9 r10 r10

#print axioms w16_window_dimensions

end Koala7000.MiddleBanks
