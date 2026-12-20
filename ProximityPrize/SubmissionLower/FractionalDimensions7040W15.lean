import ProximityPrize.SubmissionLower.FractionalDimensions7040W14
import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 34000

namespace Koala7000.MiddleBanks

def win704015 : WindowCert :=
  { lo := 3201, hi := 3280
    ones := ![
    ⟨195,265,85,85,40,2,255491⟩,
    ⟨195,265,85,85,40,2,255491⟩,
    ⟨195,265,85,85,40,2,255491⟩,
    ⟨195,265,85,85,40,2,255491⟩,
    ⟨195,265,85,85,40,2,255491⟩,
    ⟨195,265,85,85,40,2,255491⟩,
    ⟨288,391,127,127,61,7,408871⟩,
    ⟨324,440,144,143,67,9,264148⟩,
    ⟨329,448,144,144,67,9,50114⟩,
    ⟨324,440,145,144,67,4,1988⟩]
    h0 := ⟨58,79,26,26,11,1,63⟩
    h1 := ⟨58,79,26,26,11,1,63⟩
    mI := 0
    skI := ⟨64,204,65,65,32,182,1⟩
    mT := 0
    skT := ⟨64,202,69,69,32,188,1⟩
    mU := 0
    skU := ⟨64,202,69,69,32,188,1⟩
  }

private theorem stats_r0 : triStatsFast 265 85 85 40 = (421521, 64510630, 23182835) := by decide +kernel
private theorem rank_r0_0 : triRankChunk 195 85 85 40 70 196 0 = 725876 := by decide +kernel
private theorem rank_r0_1 : triRankChunk 195 85 85 40 70 126 725876 = 6038045 := by decide +kernel
private theorem rank_r0_2 : triRankChunk 195 85 85 40 70 56 6038045 = 19242070 := by decide +kernel
private theorem rank_r0_3 : triRankChunk 195 85 85 40 56 0 19242070 = 23857305 := by decide +kernel
private theorem rank_r0 : triRankFastB 195 265 85 85 40 = 23857305 := by
  apply triRankFastB_of_chunk
  rw [show 265 + 1 = 70 + 196 by decide, triRankChunk_add, Nat.zero_add, rank_r0_0]
  rw [show 196 = 70 + 126 by decide, triRankChunk_add, Nat.zero_add, rank_r0_1]
  rw [show 126 = 70 + 56 by decide, triRankChunk_add, Nat.zero_add, rank_r0_2]
  exact rank_r0_3
private def cML_ug_r0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 902, 943, 984, 1025, 1066, 1106, 1145, 1183, 1220, 1256, 1291, 1325, 1358, 1390, 1421, 1451, 1480, 1508, 1535, 1561, 1586, 1610, 1633, 1655, 1676, 1696, 1715, 1733, 1750, 1766, 1781, 1795, 1808, 1820, 1831, 1841, 1850, 1858, 1865, 1871, 1876, 1880, 1883, 1885]
private def rIL_ug_r0 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797, 1840, 1883]
private theorem cMF_ug_r0 : cFastB 85 85 40 350 85 85 = 1886 := by decide +kernel
private theorem root_ug_r0 : Nat.sqrt 1886 = 43 := by decide +kernel
private theorem cm_ug_r0 : buildCMid 85 85 40 350 (nmin (265 + 1) 85) 0 = cML_ug_r0 := by decide +kernel
private theorem rl_ug_r0 : buildRInf 2 1886 200 1 = rIL_ug_r0 := by decide +kernel
private theorem ug_r0_0 : pluckerChunk 265 85 85 40 350 2 43 cML_ug_r0 rIL_ug_r0 1886 26 409 0 0 = (435484, 2101168) := by decide +kernel
private theorem ug_r0_1 : pluckerChunk 265 85 85 40 350 2 43 cML_ug_r0 rIL_ug_r0 1886 26 383 435484 2101168 = (3060288, 21470667) := by decide +kernel
private theorem ug_r0_2 : pluckerChunk 265 85 85 40 350 2 43 cML_ug_r0 rIL_ug_r0 1886 26 357 3060288 21470667 = (9546329, 88217072) := by decide +kernel
private theorem ug_r0_3 : pluckerChunk 265 85 85 40 350 2 43 cML_ug_r0 rIL_ug_r0 1886 26 331 9546329 88217072 = (19550034, 242191180) := by decide +kernel
private theorem ug_r0_4 : pluckerChunk 265 85 85 40 350 2 43 cML_ug_r0 rIL_ug_r0 1886 26 305 19550034 242191180 = (29064421, 522208890) := by decide +kernel
private theorem ug_r0_5 : pluckerChunk 265 85 85 40 350 2 43 cML_ug_r0 rIL_ug_r0 1886 26 279 29064421 522208890 = (37529371, 948815346) := by decide +kernel
private theorem ug_r0_6 : pluckerChunk 265 85 85 40 350 2 43 cML_ug_r0 rIL_ug_r0 1886 26 253 37529371 948815346 = (44752356, 1494180973) := by decide +kernel
private theorem ug_r0_7 : pluckerChunk 265 85 85 40 350 2 43 cML_ug_r0 rIL_ug_r0 1886 26 227 44752356 1494180973 = (50700610, 2097031364) := by decide +kernel
private theorem ug_r0_8 : pluckerChunk 265 85 85 40 350 2 43 cML_ug_r0 rIL_ug_r0 1886 26 201 50700610 2097031364 = (55373928, 2691094431) := by decide +kernel
private theorem ug_r0_9 : pluckerChunk 265 85 85 40 350 2 43 cML_ug_r0 rIL_ug_r0 1886 26 175 55373928 2691094431 = (58772310, 3210073502) := by decide +kernel
private theorem ug_r0_10 : pluckerChunk 265 85 85 40 350 2 43 cML_ug_r0 rIL_ug_r0 1886 26 149 58772310 3210073502 = (60905931, 3589632677) := by decide +kernel
private theorem ug_r0_11 : pluckerChunk 265 85 85 40 350 2 43 cML_ug_r0 rIL_ug_r0 1886 26 123 60905931 3589632677 = (61909986, 3793100753) := by decide +kernel
private theorem ug_r0_12 : pluckerChunk 265 85 85 40 350 2 43 cML_ug_r0 rIL_ug_r0 1886 26 97 61909986 3793100753 = (62144753, 3846498432) := by decide +kernel
private theorem ug_r0_13 : pluckerChunk 265 85 85 40 350 2 43 cML_ug_r0 rIL_ug_r0 1886 26 71 62144753 3846498432 = (62147221, 3847124921) := by decide +kernel
private theorem ug_r0_14 : pluckerChunk 265 85 85 40 350 2 43 cML_ug_r0 rIL_ug_r0 1886 26 45 62147221 3847124921 = (62147221, 3847124921) := by decide +kernel
private theorem ug_r0_15 : pluckerChunk 265 85 85 40 350 2 43 cML_ug_r0 rIL_ug_r0 1886 26 19 62147221 3847124921 = (62147221, 3847124921) := by decide +kernel
private theorem ug_r0_16 : pluckerChunk 265 85 85 40 350 2 43 cML_ug_r0 rIL_ug_r0 1886 19 0 62147221 3847124921 = (62147221, 3847124921) := by decide +kernel
private theorem ug_r0 : pluckerUGFast 265 85 85 40 350 2 = (62147221, 3847124921) := by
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
private theorem r0 : rowCheck 3201 3280 1 ⟨195,265,85,85,40,2,255491⟩ = true :=
  rowCheck_of_vals stats_r0 rank_r0 ug_r0 (by decide +kernel)

private theorem stats_r6 : triStatsFast 391 127 127 61 = (1364589, 308660893, 112342388) := by decide +kernel
private theorem rank_r6_0 : triRankChunk 288 127 127 61 70 322 0 = 1134530 := by decide +kernel
private theorem rank_r6_1 : triRankChunk 288 127 127 61 70 252 1134530 = 8951710 := by decide +kernel
private theorem rank_r6_2 : triRankChunk 288 127 127 61 70 182 8951710 = 30745431 := by decide +kernel
private theorem rank_r6_3 : triRankChunk 288 127 127 61 70 112 30745431 = 71777015 := by decide +kernel
private theorem rank_r6_4 : triRankChunk 288 127 127 61 70 42 71777015 = 110374155 := by decide +kernel
private theorem rank_r6_5 : triRankChunk 288 127 127 61 42 0 110374155 = 113781174 := by decide +kernel
private theorem rank_r6 : triRankFastB 288 391 127 127 61 = 113781174 := by
  apply triRankFastB_of_chunk
  rw [show 391 + 1 = 70 + 322 by decide, triRankChunk_add, Nat.zero_add, rank_r6_0]
  rw [show 322 = 70 + 252 by decide, triRankChunk_add, Nat.zero_add, rank_r6_1]
  rw [show 252 = 70 + 182 by decide, triRankChunk_add, Nat.zero_add, rank_r6_2]
  rw [show 182 = 70 + 112 by decide, triRankChunk_add, Nat.zero_add, rank_r6_3]
  rw [show 112 = 70 + 42 by decide, triRankChunk_add, Nat.zero_add, rank_r6_4]
  exact rank_r6_5
private def cML_ug_r6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2015, 2077, 2139, 2201, 2263, 2324, 2384, 2443, 2501, 2558, 2614, 2669, 2723, 2776, 2828, 2879, 2929, 2978, 3026, 3073, 3119, 3164, 3208, 3251, 3293, 3334, 3374, 3413, 3451, 3488, 3524, 3559, 3593, 3626, 3658, 3689, 3719, 3748, 3776, 3803, 3829, 3854, 3878, 3901, 3923, 3944, 3964, 3983, 4001, 4018, 4034, 4049, 4063, 4076, 4088, 4099, 4109, 4118, 4126, 4133, 4139, 4144, 4148, 4151, 4153]
private def rIL_ug_r6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516, 1556, 1597, 1638, 1680, 1722, 1765, 1808, 1852, 1896, 1941, 1986, 2032, 2078, 2125, 2172, 2220, 2268, 2317, 2366, 2416, 2466, 2517, 2568, 2620, 2672, 2725, 2778, 2832, 2886, 2941, 2996, 3052, 3108, 3165, 3222, 3280, 3338, 3397, 3456, 3516, 3576, 3637, 3698, 3760, 3822, 3885, 3948, 4012, 4076, 4141]
private theorem cMF_ug_r6 : cFastB 127 127 61 518 127 127 = 4154 := by decide +kernel
private theorem root_ug_r6 : Nat.sqrt 4154 = 64 := by decide +kernel
private theorem cm_ug_r6 : buildCMid 127 127 61 518 (nmin (391 + 1) 127) 0 = cML_ug_r6 := by decide +kernel
private theorem rl_ug_r6 : buildRInf 7 4154 200 1 = rIL_ug_r6 := by decide +kernel
private theorem ug_r6_0 : pluckerChunk 391 127 127 61 518 7 64 cML_ug_r6 rIL_ug_r6 4154 26 619 0 0 = (644693, 6331716) := by decide +kernel
private theorem ug_r6_1 : pluckerChunk 391 127 127 61 518 7 64 cML_ug_r6 rIL_ug_r6 4154 26 593 644693 6331716 = (4603401, 55242636) := by decide +kernel
private theorem ug_r6_2 : pluckerChunk 391 127 127 61 518 7 64 cML_ug_r6 rIL_ug_r6 4154 26 567 4603401 55242636 = (14611389, 207531228) := by decide +kernel
private theorem ug_r6_3 : pluckerChunk 391 127 127 61 518 7 64 cML_ug_r6 rIL_ug_r6 4154 26 541 14611389 207531228 = (32985027, 541839246) := by decide +kernel
private theorem ug_r6_4 : pluckerChunk 391 127 127 61 518 7 64 cML_ug_r6 rIL_ug_r6 4154 26 515 32985027 541839246 = (61555918, 1150525720) := by decide +kernel
private theorem ug_r6_5 : pluckerChunk 391 127 127 61 518 7 64 cML_ug_r6 rIL_ug_r6 4154 26 489 61555918 1150525720 = (93817592, 2125056232) := by decide +kernel
private theorem ug_r6_6 : pluckerChunk 391 127 127 61 518 7 64 cML_ug_r6 rIL_ug_r6 4154 26 463 93817592 2125056232 = (124277397, 3542613912) := by decide +kernel
private theorem ug_r6_7 : pluckerChunk 391 127 127 61 518 7 64 cML_ug_r6 rIL_ug_r6 4154 26 437 124277397 3542613912 = (152431939, 5443702292) := by decide +kernel
private theorem ug_r6_8 : pluckerChunk 391 127 127 61 518 7 64 cML_ug_r6 rIL_ug_r6 4154 26 411 152431939 5443702292 = (177937712, 7785515897) := by decide +kernel
private theorem ug_r6_9 : pluckerChunk 391 127 127 61 518 7 64 cML_ug_r6 rIL_ug_r6 4154 26 385 177937712 7785515897 = (200651624, 10455856492) := by decide +kernel
private theorem ug_r6_10 : pluckerChunk 391 127 127 61 518 7 64 cML_ug_r6 rIL_ug_r6 4154 26 359 200651624 10455856492 = (220557432, 13311847643) := by decide +kernel
private theorem ug_r6_11 : pluckerChunk 391 127 127 61 518 7 64 cML_ug_r6 rIL_ug_r6 4154 26 333 220557432 13311847643 = (237655136, 16207467942) := by decide +kernel
private theorem ug_r6_12 : pluckerChunk 391 127 127 61 518 7 64 cML_ug_r6 rIL_ug_r6 4154 26 307 237655136 16207467942 = (251944736, 18996695981) := by decide +kernel
private theorem ug_r6_13 : pluckerChunk 391 127 127 61 518 7 64 cML_ug_r6 rIL_ug_r6 4154 26 281 251944736 18996695981 = (263426232, 21533510352) := by decide +kernel
private theorem ug_r6_14 : pluckerChunk 391 127 127 61 518 7 64 cML_ug_r6 rIL_ug_r6 4154 26 255 263426232 21533510352 = (272099705, 23671910788) := by decide +kernel
private theorem ug_r6_15 : pluckerChunk 391 127 127 61 518 7 64 cML_ug_r6 rIL_ug_r6 4154 26 229 272099705 23671910788 = (278015498, 25280275314) := by decide +kernel
private theorem ug_r6_16 : pluckerChunk 391 127 127 61 518 7 64 cML_ug_r6 rIL_ug_r6 4154 26 203 278015498 25280275314 = (281458652, 26303438690) := by decide +kernel
private theorem ug_r6_17 : pluckerChunk 391 127 127 61 518 7 64 cML_ug_r6 rIL_ug_r6 4154 26 177 281458652 26303438690 = (282956447, 26787452677) := by decide +kernel
private theorem ug_r6_18 : pluckerChunk 391 127 127 61 518 7 64 cML_ug_r6 rIL_ug_r6 4154 26 151 282956447 26787452677 = (283264651, 26895482805) := by decide +kernel
private theorem ug_r6_19 : pluckerChunk 391 127 127 61 518 7 64 cML_ug_r6 rIL_ug_r6 4154 26 125 283264651 26895482805 = (283266135, 26896048290) := by decide +kernel
private theorem ug_r6_20 : pluckerChunk 391 127 127 61 518 7 64 cML_ug_r6 rIL_ug_r6 4154 26 99 283266135 26896048290 = (283266135, 26896048290) := by decide +kernel
private theorem ug_r6_21 : pluckerChunk 391 127 127 61 518 7 64 cML_ug_r6 rIL_ug_r6 4154 26 73 283266135 26896048290 = (283266135, 26896048290) := by decide +kernel
private theorem ug_r6_22 : pluckerChunk 391 127 127 61 518 7 64 cML_ug_r6 rIL_ug_r6 4154 26 47 283266135 26896048290 = (283266135, 26896048290) := by decide +kernel
private theorem ug_r6_23 : pluckerChunk 391 127 127 61 518 7 64 cML_ug_r6 rIL_ug_r6 4154 26 21 283266135 26896048290 = (283266135, 26896048290) := by decide +kernel
private theorem ug_r6_24 : pluckerChunk 391 127 127 61 518 7 64 cML_ug_r6 rIL_ug_r6 4154 21 0 283266135 26896048290 = (283266135, 26896048290) := by decide +kernel
private theorem ug_r6 : pluckerUGFast 391 127 127 61 518 7 = (283266135, 26896048290) := by
  apply pluckerUGFast_of_chunk cMF_ug_r6 root_ug_r6 cm_ug_r6 rl_ug_r6
  rw [show 127 + 518 = 26 + 619 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_0]
  rw [show 619 = 26 + 593 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_1]
  rw [show 593 = 26 + 567 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_2]
  rw [show 567 = 26 + 541 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_3]
  rw [show 541 = 26 + 515 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_4]
  rw [show 515 = 26 + 489 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_5]
  rw [show 489 = 26 + 463 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_6]
  rw [show 463 = 26 + 437 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_7]
  rw [show 437 = 26 + 411 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_8]
  rw [show 411 = 26 + 385 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_9]
  rw [show 385 = 26 + 359 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_10]
  rw [show 359 = 26 + 333 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_11]
  rw [show 333 = 26 + 307 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_12]
  rw [show 307 = 26 + 281 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_13]
  rw [show 281 = 26 + 255 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_14]
  rw [show 255 = 26 + 229 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_15]
  rw [show 229 = 26 + 203 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_16]
  rw [show 203 = 26 + 177 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_17]
  rw [show 177 = 26 + 151 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_18]
  rw [show 151 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_19]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_20]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_21]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_22]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, ug_r6_23]
  exact ug_r6_24
private theorem r6 : rowCheck 3201 3280 1 ⟨288,391,127,127,61,7,408871⟩ = true :=
  rowCheck_of_vals stats_r6 rank_r6 ug_r6 (by decide +kernel)

private theorem stats_r7 : triStatsFast 440 144 143 67 = (1956879, 498584306, 182373862) := by decide +kernel
private theorem rank_r7_0 : triRankChunk 324 144 143 67 70 371 0 = 1338247 := by decide +kernel
private theorem rank_r7_1 : triRankChunk 324 144 143 67 70 301 1338247 = 10188666 := by decide +kernel
private theorem rank_r7_2 : triRankChunk 324 144 143 67 70 231 10188666 = 34828003 := by decide +kernel
private theorem rank_r7_3 : triRankChunk 324 144 143 67 70 161 34828003 = 82633752 := by decide +kernel
private theorem rank_r7_4 : triRankChunk 324 144 143 67 70 91 82633752 = 150558208 := by decide +kernel
private theorem rank_r7_5 : triRankChunk 324 144 143 67 70 21 150558208 = 182637263 := by decide +kernel
private theorem rank_r7_6 : triRankChunk 324 144 143 67 21 0 182637263 = 183184502 := by decide +kernel
private theorem rank_r7 : triRankFastB 324 440 144 143 67 = 183184502 := by
  apply triRankFastB_of_chunk
  rw [show 440 + 1 = 70 + 371 by decide, triRankChunk_add, Nat.zero_add, rank_r7_0]
  rw [show 371 = 70 + 301 by decide, triRankChunk_add, Nat.zero_add, rank_r7_1]
  rw [show 301 = 70 + 231 by decide, triRankChunk_add, Nat.zero_add, rank_r7_2]
  rw [show 231 = 70 + 161 by decide, triRankChunk_add, Nat.zero_add, rank_r7_3]
  rw [show 161 = 70 + 91 by decide, triRankChunk_add, Nat.zero_add, rank_r7_4]
  rw [show 91 = 70 + 21 by decide, triRankChunk_add, Nat.zero_add, rank_r7_5]
  exact rank_r7_6
private def cML_ug_r7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2414, 2482, 2550, 2618, 2686, 2754, 2822, 2890, 2958, 3026, 3093, 3159, 3224, 3288, 3351, 3413, 3474, 3534, 3593, 3651, 3708, 3764, 3819, 3873, 3926, 3978, 4029, 4079, 4128, 4176, 4223, 4269, 4314, 4358, 4401, 4443, 4484, 4524, 4563, 4601, 4638, 4674, 4709, 4743, 4776, 4808, 4839, 4869, 4898, 4926, 4953, 4979, 5004, 5028, 5051, 5073, 5094, 5114, 5133, 5151, 5168, 5184, 5199, 5213, 5226, 5238, 5249, 5259, 5268, 5276, 5283, 5289, 5294, 5298, 5301]
private def rIL_ug_r7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354, 4421, 4489, 4557, 4626, 4695, 4765, 4835, 4906, 4977, 5049, 5121, 5194, 5267]
private theorem cMF_ug_r7 : cFastB 144 143 67 584 143 144 = 5303 := by decide +kernel
private theorem root_ug_r7 : Nat.sqrt 5303 = 72 := by decide +kernel
private theorem cm_ug_r7 : buildCMid 144 143 67 584 (nmin (440 + 1) 143) 0 = cML_ug_r7 := by decide +kernel
private theorem rl_ug_r7 : buildRInf 9 5303 200 1 = rIL_ug_r7 := by decide +kernel
private theorem ug_r7_0 : pluckerChunk 440 144 143 67 584 9 72 cML_ug_r7 rIL_ug_r7 5303 26 702 0 0 = (725956, 8581124) := by decide +kernel
private theorem ug_r7_1 : pluckerChunk 440 144 143 67 584 9 72 cML_ug_r7 rIL_ug_r7 5303 26 676 725956 8581124 = (5202792, 72822723) := by decide +kernel
private theorem ug_r7_2 : pluckerChunk 440 144 143 67 584 9 72 cML_ug_r7 rIL_ug_r7 5303 26 650 5202792 72822723 = (16578809, 268493623) := by decide +kernel
private theorem ug_r7_3 : pluckerChunk 440 144 143 67 584 9 72 cML_ug_r7 rIL_ug_r7 5303 26 624 16578809 268493623 = (37583413, 691947807) := by decide +kernel
private theorem ug_r7_4 : pluckerChunk 440 144 143 67 584 9 72 cML_ug_r7 rIL_ug_r7 5303 26 598 37583413 691947807 = (70527116, 1456053510) := by decide +kernel
private theorem ug_r7_5 : pluckerChunk 440 144 143 67 584 9 72 cML_ug_r7 rIL_ug_r7 5303 26 572 70527116 1456053510 = (115532240, 2684036087) := by decide +kernel
private theorem ug_r7_6 : pluckerChunk 440 144 143 67 584 9 72 cML_ug_r7 rIL_ug_r7 5303 26 546 115532240 2684036087 = (161011757, 4483648443) := by decide +kernel
private theorem ug_r7_7 : pluckerChunk 440 144 143 67 584 9 72 cML_ug_r7 rIL_ug_r7 5303 26 520 161011757 4483648443 = (204007738, 6944079999) := by decide +kernel
private theorem ug_r7_8 : pluckerChunk 440 144 143 67 584 9 72 cML_ug_r7 rIL_ug_r7 5303 26 494 204007738 6944079999 = (243974350, 10096012423) := by decide +kernel
private theorem ug_r7_9 : pluckerChunk 440 144 143 67 584 9 72 cML_ug_r7 rIL_ug_r7 5303 26 468 243974350 10096012423 = (280547799, 13872460611) := by decide +kernel
private theorem ug_r7_10 : pluckerChunk 440 144 143 67 584 9 72 cML_ug_r7 rIL_ug_r7 5303 26 442 280547799 13872460611 = (313559620, 18130893437) := by decide +kernel
private theorem ug_r7_11 : pluckerChunk 440 144 143 67 584 9 72 cML_ug_r7 rIL_ug_r7 5303 26 416 313559620 18130893437 = (342986615, 22689884965) := by decide +kernel
private theorem ug_r7_12 : pluckerChunk 440 144 143 67 584 9 72 cML_ug_r7 rIL_ug_r7 5303 26 390 342986615 22689884965 = (368828782, 27363024501) := by decide +kernel
private theorem ug_r7_13 : pluckerChunk 440 144 143 67 584 9 72 cML_ug_r7 rIL_ug_r7 5303 26 364 368828782 27363024501 = (391086121, 31963900989) := by decide +kernel
private theorem ug_r7_14 : pluckerChunk 440 144 143 67 584 9 72 cML_ug_r7 rIL_ug_r7 5303 26 338 391086121 31963900989 = (409758632, 36306103373) := by decide +kernel
private theorem ug_r7_15 : pluckerChunk 440 144 143 67 584 9 72 cML_ug_r7 rIL_ug_r7 5303 26 312 409758632 36306103373 = (424846315, 40203220597) := by decide +kernel
private theorem ug_r7_16 : pluckerChunk 440 144 143 67 584 9 72 cML_ug_r7 rIL_ug_r7 5303 26 286 424846315 40203220597 = (436350085, 43469115190) := by decide +kernel
private theorem ug_r7_17 : pluckerChunk 440 144 143 67 584 9 72 cML_ug_r7 rIL_ug_r7 5303 26 260 436350085 43469115190 = (444360581, 45946685195) := by decide +kernel
private theorem ug_r7_18 : pluckerChunk 440 144 143 67 584 9 72 cML_ug_r7 rIL_ug_r7 5303 26 234 444360581 45946685195 = (449243901, 47581313982) := by decide +kernel
private theorem ug_r7_19 : pluckerChunk 440 144 143 67 584 9 72 cML_ug_r7 rIL_ug_r7 5303 26 208 449243901 47581313982 = (451606417, 48434027752) := by decide +kernel
private theorem ug_r7_20 : pluckerChunk 440 144 143 67 584 9 72 cML_ug_r7 rIL_ug_r7 5303 26 182 451606417 48434027752 = (452282989, 48697152633) := by decide +kernel
private theorem ug_r7_21 : pluckerChunk 440 144 143 67 584 9 72 cML_ug_r7 rIL_ug_r7 5303 26 156 452282989 48697152633 = (452312417, 48709446550) := by decide +kernel
private theorem ug_r7_22 : pluckerChunk 440 144 143 67 584 9 72 cML_ug_r7 rIL_ug_r7 5303 26 130 452312417 48709446550 = (452312417, 48709446550) := by decide +kernel
private theorem ug_r7_23 : pluckerChunk 440 144 143 67 584 9 72 cML_ug_r7 rIL_ug_r7 5303 26 104 452312417 48709446550 = (452312417, 48709446550) := by decide +kernel
private theorem ug_r7_24 : pluckerChunk 440 144 143 67 584 9 72 cML_ug_r7 rIL_ug_r7 5303 26 78 452312417 48709446550 = (452312417, 48709446550) := by decide +kernel
private theorem ug_r7_25 : pluckerChunk 440 144 143 67 584 9 72 cML_ug_r7 rIL_ug_r7 5303 26 52 452312417 48709446550 = (452312417, 48709446550) := by decide +kernel
private theorem ug_r7_26 : pluckerChunk 440 144 143 67 584 9 72 cML_ug_r7 rIL_ug_r7 5303 26 26 452312417 48709446550 = (452312417, 48709446550) := by decide +kernel
private theorem ug_r7_27 : pluckerChunk 440 144 143 67 584 9 72 cML_ug_r7 rIL_ug_r7 5303 26 0 452312417 48709446550 = (452312417, 48709446550) := by decide +kernel
private theorem ug_r7 : pluckerUGFast 440 144 143 67 584 9 = (452312417, 48709446550) := by
  apply pluckerUGFast_of_chunk cMF_ug_r7 root_ug_r7 cm_ug_r7 rl_ug_r7
  rw [show 144 + 584 = 26 + 702 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_0]
  rw [show 702 = 26 + 676 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_1]
  rw [show 676 = 26 + 650 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_2]
  rw [show 650 = 26 + 624 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_3]
  rw [show 624 = 26 + 598 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_4]
  rw [show 598 = 26 + 572 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_5]
  rw [show 572 = 26 + 546 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_6]
  rw [show 546 = 26 + 520 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_7]
  rw [show 520 = 26 + 494 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_8]
  rw [show 494 = 26 + 468 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_9]
  rw [show 468 = 26 + 442 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_10]
  rw [show 442 = 26 + 416 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_11]
  rw [show 416 = 26 + 390 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_12]
  rw [show 390 = 26 + 364 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_13]
  rw [show 364 = 26 + 338 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_14]
  rw [show 338 = 26 + 312 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_15]
  rw [show 312 = 26 + 286 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_16]
  rw [show 286 = 26 + 260 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_17]
  rw [show 260 = 26 + 234 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_18]
  rw [show 234 = 26 + 208 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_19]
  rw [show 208 = 26 + 182 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_20]
  rw [show 182 = 26 + 156 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_21]
  rw [show 156 = 26 + 130 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_22]
  rw [show 130 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_23]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_24]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_25]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, ug_r7_26]
  exact ug_r7_27
private theorem r7 : rowCheck 3201 3280 1 ⟨324,440,144,143,67,9,264148⟩ = true :=
  rowCheck_of_vals stats_r7 rank_r7 ug_r7 (by decide +kernel)

private theorem stats_r8 : triStatsFast 448 144 144 67 = (1999608, 517532054, 186474054) := by decide +kernel
private theorem rank_r8_0 : triRankChunk 329 144 144 67 70 379 0 = 1189949 := by decide +kernel
private theorem rank_r8_1 : triRankChunk 329 144 144 67 70 309 1189949 = 9552993 := by decide +kernel
private theorem rank_r8_2 : triRankChunk 329 144 144 67 70 239 9552993 = 33351035 := by decide +kernel
private theorem rank_r8_3 : triRankChunk 329 144 144 67 70 169 33351035 = 80078174 := by decide +kernel
private theorem rank_r8_4 : triRankChunk 329 144 144 67 70 99 80078174 = 149112329 := by decide +kernel
private theorem rank_r8_5 : triRankChunk 329 144 144 67 70 29 149112329 = 188587732 := by decide +kernel
private theorem rank_r8_6 : triRankChunk 329 144 144 67 29 0 188587732 = 189972192 := by decide +kernel
private theorem rank_r8 : triRankFastB 329 448 144 144 67 = 189972192 := by
  apply triRankFastB_of_chunk
  rw [show 448 + 1 = 70 + 379 by decide, triRankChunk_add, Nat.zero_add, rank_r8_0]
  rw [show 379 = 70 + 309 by decide, triRankChunk_add, Nat.zero_add, rank_r8_1]
  rw [show 309 = 70 + 239 by decide, triRankChunk_add, Nat.zero_add, rank_r8_2]
  rw [show 239 = 70 + 169 by decide, triRankChunk_add, Nat.zero_add, rank_r8_3]
  rw [show 169 = 70 + 99 by decide, triRankChunk_add, Nat.zero_add, rank_r8_4]
  rw [show 99 = 70 + 29 by decide, triRankChunk_add, Nat.zero_add, rank_r8_5]
  exact rank_r8_6
private def cML_ug_r8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2414, 2482, 2550, 2618, 2686, 2754, 2822, 2890, 2958, 3026, 3093, 3159, 3224, 3288, 3351, 3413, 3474, 3534, 3593, 3651, 3708, 3764, 3819, 3873, 3926, 3978, 4029, 4079, 4128, 4176, 4223, 4269, 4314, 4358, 4401, 4443, 4484, 4524, 4563, 4601, 4638, 4674, 4709, 4743, 4776, 4808, 4839, 4869, 4898, 4926, 4953, 4979, 5004, 5028, 5051, 5073, 5094, 5114, 5133, 5151, 5168, 5184, 5199, 5213, 5226, 5238, 5249, 5259, 5268, 5276, 5283, 5289, 5294, 5298, 5301, 5303]
private def rIL_ug_r8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354, 4421, 4489, 4557, 4626, 4695, 4765, 4835, 4906, 4977, 5049, 5121, 5194, 5267]
private theorem cMF_ug_r8 : cFastB 144 144 67 592 144 144 = 5304 := by decide +kernel
private theorem root_ug_r8 : Nat.sqrt 5304 = 72 := by decide +kernel
private theorem cm_ug_r8 : buildCMid 144 144 67 592 (nmin (448 + 1) 144) 0 = cML_ug_r8 := by decide +kernel
private theorem rl_ug_r8 : buildRInf 9 5304 200 1 = rIL_ug_r8 := by decide +kernel
private theorem ug_r8_0 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 710 0 0 = (739788, 8744532) := by decide +kernel
private theorem ug_r8_1 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 684 739788 8744532 = (5304816, 74247963) := by decide +kernel
private theorem ug_r8_2 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 658 5304816 74247963 = (16913689, 273896111) := by decide +kernel
private theorem ug_r8_3 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 632 16913689 273896111 = (38366117, 706269255) := by decide +kernel
private theorem ug_r8_4 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 606 38366117 706269255 = (72042916, 1487071222) := by decide +kernel
private theorem ug_r8_5 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 580 72042916 1487071222 = (118097772, 2742977154) := by decide +kernel
private theorem ug_r8_6 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 554 118097772 2742977154 = (164688243, 4585804452) := by decide +kernel
private theorem ug_r8_7 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 528 164688243 4585804452 = (208795178, 7109341897) := by decide +kernel
private theorem ug_r8_8 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 502 208795178 7109341897 = (249872744, 10348654219) := by decide +kernel
private theorem ug_r8_9 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 476 249872744 10348654219 = (287557147, 14239686983) := by decide +kernel
private theorem ug_r8_10 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 450 287557147 14239686983 = (321679646, 18641321213) := by decide +kernel
private theorem ug_r8_11 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 424 321679646 18641321213 = (352216646, 23372366597) := by decide +kernel
private theorem ug_r8_12 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 398 352216646 23372366597 = (379168142, 28246377869) := by decide +kernel
private theorem ug_r8_13 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 372 379168142 28246377869 = (402534134, 33076908821) := by decide +kernel
private theorem ug_r8_14 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 346 402534134 33076908821 = (422314622, 37677513245) := by decide +kernel
private theorem ug_r8_15 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 320 422314622 37677513245 = (438509606, 41861744933) := by decide +kernel
private theorem ug_r8_16 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 294 438509606 41861744933 = (451119091, 45443159172) := by decide +kernel
private theorem ug_r8_17 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 268 451119091 45443159172 = (460181282, 48247669177) := by decide +kernel
private theorem ug_r8_18 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 242 460181282 48247669177 = (465975083, 50187742855) := by decide +kernel
private theorem ug_r8_19 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 216 465975083 50187742855 = (469036492, 51292029857) := by decide +kernel
private theorem ug_r8_20 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 190 469036492 51292029857 = (470130065, 51716434783) := by decide +kernel
private theorem ug_r8_21 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 164 470130065 51716434783 = (470247732, 51765418861) := by decide +kernel
private theorem ug_r8_22 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 138 470247732 51765418861 = (470247732, 51765418861) := by decide +kernel
private theorem ug_r8_23 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 112 470247732 51765418861 = (470247732, 51765418861) := by decide +kernel
private theorem ug_r8_24 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 86 470247732 51765418861 = (470247732, 51765418861) := by decide +kernel
private theorem ug_r8_25 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 60 470247732 51765418861 = (470247732, 51765418861) := by decide +kernel
private theorem ug_r8_26 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 34 470247732 51765418861 = (470247732, 51765418861) := by decide +kernel
private theorem ug_r8_27 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 26 8 470247732 51765418861 = (470247732, 51765418861) := by decide +kernel
private theorem ug_r8_28 : pluckerChunk 448 144 144 67 592 9 72 cML_ug_r8 rIL_ug_r8 5304 8 0 470247732 51765418861 = (470247732, 51765418861) := by decide +kernel
private theorem ug_r8 : pluckerUGFast 448 144 144 67 592 9 = (470247732, 51765418861) := by
  apply pluckerUGFast_of_chunk cMF_ug_r8 root_ug_r8 cm_ug_r8 rl_ug_r8
  rw [show 144 + 592 = 26 + 710 by decide, pluckerChunk_add, Nat.zero_add, ug_r8_0]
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
private theorem r8 : rowCheck 3201 3280 1 ⟨329,448,144,144,67,9,50114⟩ = true :=
  rowCheck_of_vals stats_r8 rank_r8 ug_r8 (by decide +kernel)

private theorem stats_r9 : triStatsFast 440 145 144 67 = (1979286, 504749806, 185622580) := by decide +kernel
private theorem rank_r9_0 : triRankChunk 324 145 144 67 70 371 0 = 1390925 := by decide +kernel
private theorem rank_r9_1 : triRankChunk 324 145 144 67 70 301 1390925 = 10423212 := by decide +kernel
private theorem rank_r9_2 : triRankChunk 324 145 144 67 70 231 10423212 = 35429702 := by decide +kernel
private theorem rank_r9_3 : triRankChunk 324 145 144 67 70 161 35429702 = 83855373 := by decide +kernel
private theorem rank_r9_4 : triRankChunk 324 145 144 67 70 91 83855373 = 152405099 := by decide +kernel
private theorem rank_r9_5 : triRankChunk 324 145 144 67 70 21 152405099 = 184505812 := by decide +kernel
private theorem rank_r9_6 : triRankChunk 324 145 144 67 21 0 184505812 = 185053051 := by decide +kernel
private theorem rank_r9 : triRankFastB 324 440 145 144 67 = 185053051 := by
  apply triRankFastB_of_chunk
  rw [show 440 + 1 = 70 + 371 by decide, triRankChunk_add, Nat.zero_add, rank_r9_0]
  rw [show 371 = 70 + 301 by decide, triRankChunk_add, Nat.zero_add, rank_r9_1]
  rw [show 301 = 70 + 231 by decide, triRankChunk_add, Nat.zero_add, rank_r9_2]
  rw [show 231 = 70 + 161 by decide, triRankChunk_add, Nat.zero_add, rank_r9_3]
  rw [show 161 = 70 + 91 by decide, triRankChunk_add, Nat.zero_add, rank_r9_4]
  rw [show 91 = 70 + 21 by decide, triRankChunk_add, Nat.zero_add, rank_r9_5]
  exact rank_r9_6
private def cML_ug_r9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2080, 2145, 2211, 2278, 2346, 2414, 2482, 2550, 2618, 2686, 2754, 2822, 2890, 2958, 3026, 3094, 3161, 3227, 3292, 3356, 3419, 3481, 3542, 3602, 3661, 3719, 3776, 3832, 3887, 3941, 3994, 4046, 4097, 4147, 4196, 4244, 4291, 4337, 4382, 4426, 4469, 4511, 4552, 4592, 4631, 4669, 4706, 4742, 4777, 4811, 4844, 4876, 4907, 4937, 4966, 4994, 5021, 5047, 5072, 5096, 5119, 5141, 5162, 5182, 5201, 5219, 5236, 5252, 5267, 5281, 5294, 5306, 5317, 5327, 5336, 5344, 5351, 5357, 5362, 5366, 5369]
private def rIL_ug_r9 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570, 1610, 1651, 1692, 1734, 1776, 1819, 1862, 1906, 1950, 1995, 2040, 2086, 2132, 2179, 2226, 2274, 2322, 2371, 2420, 2470, 2520, 2571, 2622, 2674, 2726, 2779, 2832, 2886, 2940, 2995, 3050, 3106, 3162, 3219, 3276, 3334, 3392, 3451, 3510, 3570, 3630, 3691, 3752, 3814, 3876, 3939, 4002, 4066, 4130, 4195, 4260, 4326, 4392, 4459, 4526, 4594, 4662, 4731, 4800, 4870, 4940, 5011, 5082, 5154, 5226, 5299]
private theorem cMF_ug_r9 : cFastB 145 144 67 585 144 145 = 5371 := by decide +kernel
private theorem root_ug_r9 : Nat.sqrt 5371 = 73 := by decide +kernel
private theorem cm_ug_r9 : buildCMid 145 144 67 585 (nmin (440 + 1) 144) 0 = cML_ug_r9 := by decide +kernel
private theorem rl_ug_r9 : buildRInf 4 5371 200 1 = rIL_ug_r9 := by decide +kernel
private theorem ug_r9_0 : pluckerChunk 440 145 144 67 585 4 73 cML_ug_r9 rIL_ug_r9 5371 26 704 0 0 = (734601, 5010249) := by decide +kernel
private theorem ug_r9_1 : pluckerChunk 440 145 144 67 585 4 73 cML_ug_r9 rIL_ug_r9 5371 26 678 734601 5010249 = (5266557, 47380713) := by decide +kernel
private theorem ug_r9_2 : pluckerChunk 440 145 144 67 585 4 73 cML_ug_r9 rIL_ug_r9 5371 26 652 5266557 47380713 = (16788109, 187929633) := by decide +kernel
private theorem ug_r9_3 : pluckerChunk 440 145 144 67 585 4 73 cML_ug_r9 rIL_ug_r9 5371 26 626 16788109 187929633 = (38072603, 510535697) := by decide +kernel
private theorem ug_r9_4 : pluckerChunk 440 145 144 67 585 4 73 cML_ug_r9 rIL_ug_r9 5371 26 600 38072603 510535697 = (71474491, 1118067125) := by decide +kernel
private theorem ug_r9_5 : pluckerChunk 440 145 144 67 585 4 73 cML_ug_r9 rIL_ug_r9 5371 26 574 71474491 1118067125 = (117406809, 2127138605) := by decide +kernel
private theorem ug_r9_6 : pluckerChunk 440 145 144 67 585 4 73 cML_ug_r9 rIL_ug_r9 5371 26 548 117406809 2127138605 = (164415482, 3649101732) := by decide +kernel
private theorem ug_r9_7 : pluckerChunk 440 145 144 67 585 4 73 cML_ug_r9 rIL_ug_r9 5371 26 522 164415482 3649101732 = (209242494, 5785455887) := by decide +kernel
private theorem ug_r9_8 : pluckerChunk 440 145 144 67 585 4 73 cML_ug_r9 rIL_ug_r9 5371 26 496 209242494 5785455887 = (251302530, 8606537447) := by decide +kernel
private theorem ug_r9_9 : pluckerChunk 440 145 144 67 585 4 73 cML_ug_r9 rIL_ug_r9 5371 26 470 251302530 8606537447 = (290101914, 12102893407) := by decide +kernel
private theorem ug_r9_10 : pluckerChunk 440 145 144 67 585 4 73 cML_ug_r9 rIL_ug_r9 5371 26 444 290101914 12102893407 = (325358369, 16168630119) := by decide +kernel
private theorem ug_r9_11 : pluckerChunk 440 145 144 67 585 4 73 cML_ug_r9 rIL_ug_r9 5371 26 418 325358369 16168630119 = (356987694, 20634767496) := by decide +kernel
private theorem ug_r9_12 : pluckerChunk 440 145 144 67 585 4 73 cML_ug_r9 rIL_ug_r9 5371 26 392 356987694 20634767496 = (384986223, 25313231741) := by decide +kernel
private theorem ug_r9_13 : pluckerChunk 440 145 144 67 585 4 73 cML_ug_r9 rIL_ug_r9 5371 26 366 384986223 25313231741 = (409353956, 30015221462) := by decide +kernel
private theorem ug_r9_14 : pluckerChunk 440 145 144 67 585 4 73 cML_ug_r9 rIL_ug_r9 5371 26 340 409353956 30015221462 = (430090893, 34551935267) := by decide +kernel
private theorem ug_r9_15 : pluckerChunk 440 145 144 67 585 4 73 cML_ug_r9 rIL_ug_r9 5371 26 314 430090893 34551935267 = (447197034, 38734571764) := by decide +kernel
private theorem ug_r9_16 : pluckerChunk 440 145 144 67 585 4 73 cML_ug_r9 rIL_ug_r9 5371 26 288 447197034 38734571764 = (460672460, 42374352646) := by decide +kernel
private theorem ug_r9_17 : pluckerChunk 440 145 144 67 585 4 73 cML_ug_r9 rIL_ug_r9 5371 26 262 460672460 42374352646 = (470558713, 45295390907) := by decide +kernel
private theorem ug_r9_18 : pluckerChunk 440 145 144 67 585 4 73 cML_ug_r9 rIL_ug_r9 5371 26 236 470558713 45295390907 = (477096907, 47392183518) := by decide +kernel
private theorem ug_r9_19 : pluckerChunk 440 145 144 67 585 4 73 cML_ug_r9 rIL_ug_r9 5371 26 210 477096907 47392183518 = (480761594, 48661198883) := by decide +kernel
private theorem ug_r9_20 : pluckerChunk 440 145 144 67 585 4 73 cML_ug_r9 rIL_ug_r9 5371 26 184 480761594 48661198883 = (482255814, 49218751280) := by decide +kernel
private theorem ug_r9_21 : pluckerChunk 440 145 144 67 585 4 73 cML_ug_r9 rIL_ug_r9 5371 26 158 482255814 49218751280 = (482511095, 49321222270) := by decide +kernel
private theorem ug_r9_22 : pluckerChunk 440 145 144 67 585 4 73 cML_ug_r9 rIL_ug_r9 5371 26 132 482511095 49321222270 = (482511167, 49321253644) := by decide +kernel
private theorem ug_r9_23 : pluckerChunk 440 145 144 67 585 4 73 cML_ug_r9 rIL_ug_r9 5371 26 106 482511167 49321253644 = (482511167, 49321253644) := by decide +kernel
private theorem ug_r9_24 : pluckerChunk 440 145 144 67 585 4 73 cML_ug_r9 rIL_ug_r9 5371 26 80 482511167 49321253644 = (482511167, 49321253644) := by decide +kernel
private theorem ug_r9_25 : pluckerChunk 440 145 144 67 585 4 73 cML_ug_r9 rIL_ug_r9 5371 26 54 482511167 49321253644 = (482511167, 49321253644) := by decide +kernel
private theorem ug_r9_26 : pluckerChunk 440 145 144 67 585 4 73 cML_ug_r9 rIL_ug_r9 5371 26 28 482511167 49321253644 = (482511167, 49321253644) := by decide +kernel
private theorem ug_r9_27 : pluckerChunk 440 145 144 67 585 4 73 cML_ug_r9 rIL_ug_r9 5371 26 2 482511167 49321253644 = (482511167, 49321253644) := by decide +kernel
private theorem ug_r9_28 : pluckerChunk 440 145 144 67 585 4 73 cML_ug_r9 rIL_ug_r9 5371 2 0 482511167 49321253644 = (482511167, 49321253644) := by decide +kernel
private theorem ug_r9 : pluckerUGFast 440 145 144 67 585 4 = (482511167, 49321253644) := by
  apply pluckerUGFast_of_chunk cMF_ug_r9 root_ug_r9 cm_ug_r9 rl_ug_r9
  rw [show 145 + 585 = 26 + 704 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_0]
  rw [show 704 = 26 + 678 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_1]
  rw [show 678 = 26 + 652 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_2]
  rw [show 652 = 26 + 626 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_3]
  rw [show 626 = 26 + 600 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_4]
  rw [show 600 = 26 + 574 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_5]
  rw [show 574 = 26 + 548 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_6]
  rw [show 548 = 26 + 522 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_7]
  rw [show 522 = 26 + 496 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_8]
  rw [show 496 = 26 + 470 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_9]
  rw [show 470 = 26 + 444 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_10]
  rw [show 444 = 26 + 418 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_11]
  rw [show 418 = 26 + 392 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_12]
  rw [show 392 = 26 + 366 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_13]
  rw [show 366 = 26 + 340 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_14]
  rw [show 340 = 26 + 314 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_15]
  rw [show 314 = 26 + 288 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_16]
  rw [show 288 = 26 + 262 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_17]
  rw [show 262 = 26 + 236 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_18]
  rw [show 236 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_19]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_20]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_21]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_22]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_23]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_24]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_25]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_26]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, ug_r9_27]
  exact ug_r9_28
private theorem r9 : rowCheck 3201 3280 1 ⟨324,440,145,144,67,4,1988⟩ = true :=
  rowCheck_of_vals stats_r9 rank_r9 ug_r9 (by decide +kernel)

private theorem stats_r10 : triStatsFast 79 26 26 11 = (12864, 588560, 212454) := by decide +kernel
private theorem rank_r10_0 : triRankChunk 58 26 26 11 70 10 0 = 206204 := by decide +kernel
private theorem rank_r10_1 : triRankChunk 58 26 26 11 10 0 206204 = 217479 := by decide +kernel
private theorem rank_r10 : triRankFastB 58 79 26 26 11 = 217479 := by
  apply triRankFastB_of_chunk
  rw [show 79 + 1 = 70 + 10 by decide, triRankChunk_add, Nat.zero_add, rank_r10_0]
  exact rank_r10_1
private def cML_ug_r10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 137, 147, 156, 164, 171, 177, 182, 186, 189, 191]
private def rIL_ug_r10 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179]
private theorem cMF_ug_r10 : cFastB 26 26 11 105 26 26 = 192 := by decide +kernel
private theorem root_ug_r10 : Nat.sqrt 192 = 13 := by decide +kernel
private theorem cm_ug_r10 : buildCMid 26 26 11 105 (nmin (79 + 1) 26) 0 = cML_ug_r10 := by decide +kernel
private theorem rl_ug_r10 : buildRInf 1 192 200 1 = rIL_ug_r10 := by decide +kernel
private theorem ug_r10_0 : pluckerChunk 79 26 26 11 105 1 13 cML_ug_r10 rIL_ug_r10 192 26 105 0 0 = (115416, 445764) := by decide +kernel
private theorem ug_r10_1 : pluckerChunk 79 26 26 11 105 1 13 cML_ug_r10 rIL_ug_r10 192 26 79 115416 445764 = (382662, 3864551) := by decide +kernel
private theorem ug_r10_2 : pluckerChunk 79 26 26 11 105 1 13 cML_ug_r10 rIL_ug_r10 192 26 53 382662 3864551 = (526858, 9062783) := by decide +kernel
private theorem ug_r10_3 : pluckerChunk 79 26 26 11 105 1 13 cML_ug_r10 rIL_ug_r10 192 26 27 526858 9062783 = (554872, 10672893) := by decide +kernel
private theorem ug_r10_4 : pluckerChunk 79 26 26 11 105 1 13 cML_ug_r10 rIL_ug_r10 192 26 1 554872 10672893 = (554872, 10672893) := by decide +kernel
private theorem ug_r10_5 : pluckerChunk 79 26 26 11 105 1 13 cML_ug_r10 rIL_ug_r10 192 1 0 554872 10672893 = (554872, 10672893) := by decide +kernel
private theorem ug_r10 : pluckerUGFast 79 26 26 11 105 1 = (554872, 10672893) := by
  apply pluckerUGFast_of_chunk cMF_ug_r10 root_ug_r10 cm_ug_r10 rl_ug_r10
  rw [show 26 + 105 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_0]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_1]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_2]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_3]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, ug_r10_4]
  exact ug_r10_5
private theorem r10 : rowCheck 3201 3280 2 ⟨58,79,26,26,11,1,63⟩ = true :=
  rowCheck_of_vals stats_r10 rank_r10 ug_r10 (by decide +kernel)

private theorem stats_w15_stage0 : triStatsFast 204 65 65 32 = (193545, 22781836, 8144972) := by decide +kernel
private theorem rank_w15_stage0_0 : triRankChunk 150 65 65 32 70 135 0 = 562464 := by decide +kernel
private theorem rank_w15_stage0_1 : triRankChunk 150 65 65 32 70 65 562464 = 4624746 := by decide +kernel
private theorem rank_w15_stage0_2 : triRankChunk 150 65 65 32 65 0 4624746 = 8439920 := by decide +kernel
private theorem rank_w15_stage0 : triRankFastB 150 204 65 65 32 = 8439920 := by
  apply triRankFastB_of_chunk
  rw [show 204 + 1 = 70 + 135 by decide, triRankChunk_add, Nat.zero_add, rank_w15_stage0_0]
  rw [show 135 = 70 + 65 by decide, triRankChunk_add, Nat.zero_add, rank_w15_stage0_1]
  exact rank_w15_stage0_2
private def cML_ug_w15_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 626, 657, 687, 716, 744, 771, 797, 822, 846, 869, 891, 912, 932, 951, 969, 986, 1002, 1017, 1031, 1044, 1056, 1067, 1077, 1086, 1094, 1101, 1107, 1112, 1116, 1119, 1121]
private def rIL_ug_w15_stage0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083]
private theorem cMF_ug_w15_stage0 : cFastB 65 65 32 269 65 65 = 1122 := by decide +kernel
private theorem root_ug_w15_stage0 : Nat.sqrt 1122 = 33 := by decide +kernel
private theorem cm_ug_w15_stage0 : buildCMid 65 65 32 269 (nmin (204 + 1) 65) 0 = cML_ug_w15_stage0 := by decide +kernel
private theorem rl_ug_w15_stage0 : buildRInf 59 1122 200 1 = rIL_ug_w15_stage0 := by decide +kernel
private theorem ug_w15_stage0_0 : pluckerChunk 204 65 65 32 269 59 33 cML_ug_w15_stage0 rIL_ug_w15_stage0 1122 26 308 0 0 = (231462, 14312388) := by decide +kernel
private theorem ug_w15_stage0_1 : pluckerChunk 204 65 65 32 269 59 33 cML_ug_w15_stage0 rIL_ug_w15_stage0 1122 26 282 231462 14312388 = (1555434, 99642093) := by decide +kernel
private theorem ug_w15_stage0_2 : pluckerChunk 204 65 65 32 269 59 33 cML_ug_w15_stage0 rIL_ug_w15_stage0 1122 26 256 1555434 99642093 = (4290793, 291833207) := by decide +kernel
private theorem ug_w15_stage0_3 : pluckerChunk 204 65 65 32 269 59 33 cML_ug_w15_stage0 rIL_ug_w15_stage0 1122 26 230 4290793 291833207 = (6618209, 507493496) := by decide +kernel
private theorem ug_w15_stage0_4 : pluckerChunk 204 65 65 32 269 59 33 cML_ug_w15_stage0 rIL_ug_w15_stage0 1122 26 204 6618209 507493496 = (8187153, 693622725) := by decide +kernel
private theorem ug_w15_stage0_5 : pluckerChunk 204 65 65 32 269 59 33 cML_ug_w15_stage0 rIL_ug_w15_stage0 1122 26 178 8187153 693622725 = (8998540, 810904571) := by decide +kernel
private theorem ug_w15_stage0_6 : pluckerChunk 204 65 65 32 269 59 33 cML_ug_w15_stage0 rIL_ug_w15_stage0 1122 26 152 8998540 810904571 = (9166760, 839459880) := by decide +kernel
private theorem ug_w15_stage0_7 : pluckerChunk 204 65 65 32 269 59 33 cML_ug_w15_stage0 rIL_ug_w15_stage0 1122 26 126 9166760 839459880 = (9166799, 839467711) := by decide +kernel
private theorem ug_w15_stage0_8 : pluckerChunk 204 65 65 32 269 59 33 cML_ug_w15_stage0 rIL_ug_w15_stage0 1122 26 100 9166799 839467711 = (9166799, 839467711) := by decide +kernel
private theorem ug_w15_stage0_9 : pluckerChunk 204 65 65 32 269 59 33 cML_ug_w15_stage0 rIL_ug_w15_stage0 1122 26 74 9166799 839467711 = (9166799, 839467711) := by decide +kernel
private theorem ug_w15_stage0_10 : pluckerChunk 204 65 65 32 269 59 33 cML_ug_w15_stage0 rIL_ug_w15_stage0 1122 26 48 9166799 839467711 = (9166799, 839467711) := by decide +kernel
private theorem ug_w15_stage0_11 : pluckerChunk 204 65 65 32 269 59 33 cML_ug_w15_stage0 rIL_ug_w15_stage0 1122 26 22 9166799 839467711 = (9166799, 839467711) := by decide +kernel
private theorem ug_w15_stage0_12 : pluckerChunk 204 65 65 32 269 59 33 cML_ug_w15_stage0 rIL_ug_w15_stage0 1122 22 0 9166799 839467711 = (9166799, 839467711) := by decide +kernel
private theorem ug_w15_stage0 : pluckerUGFast 204 65 65 32 269 59 = (9166799, 839467711) := by
  apply pluckerUGFast_of_chunk cMF_ug_w15_stage0 root_ug_w15_stage0 cm_ug_w15_stage0 rl_ug_w15_stage0
  rw [show 65 + 269 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage0_0]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage0_1]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage0_2]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage0_3]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage0_4]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage0_5]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage0_6]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage0_7]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage0_8]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage0_9]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage0_10]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage0_11]
  exact ug_w15_stage0_12
private def cML_other_w15_stage0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 626, 657, 687, 716, 744, 771, 797, 822, 846, 869, 891, 912, 932, 951, 969, 986, 1002, 1017, 1031, 1044, 1056, 1067, 1077, 1086, 1094, 1101, 1107, 1112, 1116, 1119, 1121]
private def rIL_other_w15_stage0 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092]
private theorem cMF_other_w15_stage0 : cFastB 65 65 32 269 65 65 = 1122 := by decide +kernel
private theorem root_other_w15_stage0 : Nat.sqrt 1122 = 33 := by decide +kernel
private theorem cm_other_w15_stage0 : buildCMid 65 65 32 269 (nmin (204 + 1) 65) 0 = cML_other_w15_stage0 := by decide +kernel
private theorem rl_other_w15_stage0 : buildRInf 4 1122 200 1 = rIL_other_w15_stage0 := by decide +kernel
private theorem other_w15_stage0_0 : pluckerChunk 204 65 65 32 269 4 33 cML_other_w15_stage0 rIL_other_w15_stage0 1122 26 308 0 0 = (326557, 2229933) := by decide +kernel
private theorem other_w15_stage0_1 : pluckerChunk 204 65 65 32 269 4 33 cML_other_w15_stage0 rIL_other_w15_stage0 1122 26 282 326557 2229933 = (2256849, 20384673) := by decide +kernel
private theorem other_w15_stage0_2 : pluckerChunk 204 65 65 32 269 4 33 cML_other_w15_stage0 rIL_other_w15_stage0 1122 26 256 2256849 20384673 = (6485527, 77657667) := by decide +kernel
private theorem other_w15_stage0_3 : pluckerChunk 204 65 65 32 269 4 33 cML_other_w15_stage0 rIL_other_w15_stage0 1122 26 230 6485527 77657667 = (10685966, 196534258) := by decide +kernel
private theorem other_w15_stage0_4 : pluckerChunk 204 65 65 32 269 4 33 cML_other_w15_stage0 rIL_other_w15_stage0 1122 26 204 10685966 196534258 = (14192670, 377800161) := by decide +kernel
private theorem other_w15_stage0_5 : pluckerChunk 204 65 65 32 269 4 33 cML_other_w15_stage0 rIL_other_w15_stage0 1122 26 178 14192670 377800161 = (16942742, 590760246) := by decide +kernel
private theorem other_w15_stage0_6 : pluckerChunk 204 65 65 32 269 4 33 cML_other_w15_stage0 rIL_other_w15_stage0 1122 26 152 16942742 590760246 = (18934342, 796167383) := by decide +kernel
private theorem other_w15_stage0_7 : pluckerChunk 204 65 65 32 269 4 33 cML_other_w15_stage0 rIL_other_w15_stage0 1122 26 126 18934342 796167383 = (20167721, 954616915) := by decide +kernel
private theorem other_w15_stage0_8 : pluckerChunk 204 65 65 32 269 4 33 cML_other_w15_stage0 rIL_other_w15_stage0 1122 26 100 20167721 954616915 = (20694182, 1035152803) := by decide +kernel
private theorem other_w15_stage0_9 : pluckerChunk 204 65 65 32 269 4 33 cML_other_w15_stage0 rIL_other_w15_stage0 1122 26 74 20694182 1035152803 = (20773296, 1049087138) := by decide +kernel
private theorem other_w15_stage0_10 : pluckerChunk 204 65 65 32 269 4 33 cML_other_w15_stage0 rIL_other_w15_stage0 1122 26 48 20773296 1049087138 = (20773296, 1049087138) := by decide +kernel
private theorem other_w15_stage0_11 : pluckerChunk 204 65 65 32 269 4 33 cML_other_w15_stage0 rIL_other_w15_stage0 1122 26 22 20773296 1049087138 = (20773296, 1049087138) := by decide +kernel
private theorem other_w15_stage0_12 : pluckerChunk 204 65 65 32 269 4 33 cML_other_w15_stage0 rIL_other_w15_stage0 1122 22 0 20773296 1049087138 = (20773296, 1049087138) := by decide +kernel
private theorem other_w15_stage0 : pluckerUGFast 204 65 65 32 269 4 = (20773296, 1049087138) := by
  apply pluckerUGFast_of_chunk cMF_other_w15_stage0 root_other_w15_stage0 cm_other_w15_stage0 rl_other_w15_stage0
  rw [show 65 + 269 = 26 + 308 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage0_0]
  rw [show 308 = 26 + 282 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage0_1]
  rw [show 282 = 26 + 256 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage0_2]
  rw [show 256 = 26 + 230 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage0_3]
  rw [show 230 = 26 + 204 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage0_4]
  rw [show 204 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage0_5]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage0_6]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage0_7]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage0_8]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage0_9]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage0_10]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage0_11]
  exact other_w15_stage0_12
theorem w15_stage0 : skewCheck 3201 3280 25000 4 ⟨150,204,65,65,32,59,119⟩ = true :=
  skewCheck_of_vals stats_w15_stage0 rank_w15_stage0 other_w15_stage0 ug_w15_stage0 (by decide +kernel)

private theorem stats_w15_stage1 : triStatsFast 185 58 58 26 = (139887, 14900490, 5226084) := by decide +kernel
private theorem rank_w15_stage1_0 : triRankChunk 136 58 58 26 70 116 0 = 487084 := by decide +kernel
private theorem rank_w15_stage1_1 : triRankChunk 136 58 58 26 70 46 487084 = 3950285 := by decide +kernel
private theorem rank_w15_stage1_2 : triRankChunk 136 58 58 26 46 0 3950285 = 5549016 := by decide +kernel
private theorem rank_w15_stage1 : triRankFastB 136 185 58 58 26 = 5549016 := by
  apply triRankFastB_of_chunk
  rw [show 185 + 1 = 70 + 116 by decide, triRankChunk_add, Nat.zero_add, rank_w15_stage1_0]
  rw [show 116 = 70 + 46 by decide, triRankChunk_add, Nat.zero_add, rank_w15_stage1_1]
  exact rank_w15_stage1_2
private def cML_ug_w15_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 566, 591, 615, 638, 660, 681, 701, 720, 738, 755, 771, 786, 800, 813, 825, 836, 846, 855, 863, 870, 876, 881, 885, 888, 890]
private def rIL_ug_w15_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867]
private theorem cMF_ug_w15_stage1 : cFastB 58 58 26 243 58 58 = 891 := by decide +kernel
private theorem root_ug_w15_stage1 : Nat.sqrt 891 = 29 := by decide +kernel
private theorem cm_ug_w15_stage1 : buildCMid 58 58 26 243 (nmin (185 + 1) 58) 0 = cML_ug_w15_stage1 := by decide +kernel
private theorem rl_ug_w15_stage1 : buildRInf 39 891 200 1 = rIL_ug_w15_stage1 := by decide +kernel
private theorem ug_w15_stage1_0 : pluckerChunk 185 58 58 26 243 39 29 cML_ug_w15_stage1 rIL_ug_w15_stage1 891 26 275 0 0 = (233191, 9755444) := by decide +kernel
private theorem ug_w15_stage1_1 : pluckerChunk 185 58 58 26 243 39 29 cML_ug_w15_stage1 rIL_ug_w15_stage1 891 26 249 233191 9755444 = (1568187, 69094158) := by decide +kernel
private theorem ug_w15_stage1_2 : pluckerChunk 185 58 58 26 243 39 29 cML_ug_w15_stage1 rIL_ug_w15_stage1 891 26 223 1568187 69094158 = (3907359, 194926223) := by decide +kernel
private theorem ug_w15_stage1_3 : pluckerChunk 185 58 58 26 243 39 29 cML_ug_w15_stage1 rIL_ug_w15_stage1 891 26 197 3907359 194926223 = (5713748, 337354717) := by decide +kernel
private theorem ug_w15_stage1_4 : pluckerChunk 185 58 58 26 243 39 29 cML_ug_w15_stage1 rIL_ug_w15_stage1 891 26 171 5713748 337354717 = (6917821, 463491611) := by decide +kernel
private theorem ug_w15_stage1_5 : pluckerChunk 185 58 58 26 243 39 29 cML_ug_w15_stage1 rIL_ug_w15_stage1 891 26 145 6917821 463491611 = (7520203, 542094536) := by decide +kernel
private theorem ug_w15_stage1_6 : pluckerChunk 185 58 58 26 243 39 29 cML_ug_w15_stage1 rIL_ug_w15_stage1 891 26 119 7520203 542094536 = (7623967, 558162856) := by decide +kernel
private theorem ug_w15_stage1_7 : pluckerChunk 185 58 58 26 243 39 29 cML_ug_w15_stage1 rIL_ug_w15_stage1 891 26 93 7623967 558162856 = (7623967, 558162856) := by decide +kernel
private theorem ug_w15_stage1_8 : pluckerChunk 185 58 58 26 243 39 29 cML_ug_w15_stage1 rIL_ug_w15_stage1 891 26 67 7623967 558162856 = (7623967, 558162856) := by decide +kernel
private theorem ug_w15_stage1_9 : pluckerChunk 185 58 58 26 243 39 29 cML_ug_w15_stage1 rIL_ug_w15_stage1 891 26 41 7623967 558162856 = (7623967, 558162856) := by decide +kernel
private theorem ug_w15_stage1_10 : pluckerChunk 185 58 58 26 243 39 29 cML_ug_w15_stage1 rIL_ug_w15_stage1 891 26 15 7623967 558162856 = (7623967, 558162856) := by decide +kernel
private theorem ug_w15_stage1_11 : pluckerChunk 185 58 58 26 243 39 29 cML_ug_w15_stage1 rIL_ug_w15_stage1 891 15 0 7623967 558162856 = (7623967, 558162856) := by decide +kernel
private theorem ug_w15_stage1 : pluckerUGFast 185 58 58 26 243 39 = (7623967, 558162856) := by
  apply pluckerUGFast_of_chunk cMF_ug_w15_stage1 root_ug_w15_stage1 cm_ug_w15_stage1 rl_ug_w15_stage1
  rw [show 58 + 243 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage1_0]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage1_1]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage1_2]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage1_3]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage1_4]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage1_5]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage1_6]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage1_7]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage1_8]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage1_9]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage1_10]
  exact ug_w15_stage1_11
private def cML_other_w15_stage1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 540, 566, 591, 615, 638, 660, 681, 701, 720, 738, 755, 771, 786, 800, 813, 825, 836, 846, 855, 863, 870, 876, 881, 885, 888, 890]
private def rIL_other_w15_stage1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884]
private theorem cMF_other_w15_stage1 : cFastB 58 58 26 243 58 58 = 891 := by decide +kernel
private theorem root_other_w15_stage1 : Nat.sqrt 891 = 29 := by decide +kernel
private theorem cm_other_w15_stage1 : buildCMid 58 58 26 243 (nmin (185 + 1) 58) 0 = cML_other_w15_stage1 := by decide +kernel
private theorem rl_other_w15_stage1 : buildRInf 8 891 200 1 = rIL_other_w15_stage1 := by decide +kernel
private theorem other_w15_stage1_0 : pluckerChunk 185 58 58 26 243 8 29 cML_other_w15_stage1 rIL_other_w15_stage1 891 26 275 0 0 = (286790, 3106130) := by decide +kernel
private theorem other_w15_stage1_1 : pluckerChunk 185 58 58 26 243 8 29 cML_other_w15_stage1 rIL_other_w15_stage1 891 26 249 286790 3106130 = (1963530, 25607823) := by decide +kernel
private theorem other_w15_stage1_2 : pluckerChunk 185 58 58 26 243 8 29 cML_other_w15_stage1 rIL_other_w15_stage1 891 26 223 1963530 25607823 = (5054030, 89360487) := by decide +kernel
private theorem other_w15_stage1_3 : pluckerChunk 185 58 58 26 243 8 29 cML_other_w15_stage1 rIL_other_w15_stage1 891 26 197 5054030 89360487 = (7704190, 201203815) := by decide +kernel
private theorem other_w15_stage1_4 : pluckerChunk 185 58 58 26 243 8 29 cML_other_w15_stage1 rIL_other_w15_stage1 891 26 171 7704190 201203815 = (9755369, 340461219) := by decide +kernel
private theorem other_w15_stage1_5 : pluckerChunk 185 58 58 26 243 8 29 cML_other_w15_stage1 rIL_other_w15_stage1 891 26 145 9755369 340461219 = (11204232, 476156103) := by decide +kernel
private theorem other_w15_stage1_6 : pluckerChunk 185 58 58 26 243 8 29 cML_other_w15_stage1 rIL_other_w15_stage1 891 26 119 11204232 476156103 = (12050818, 576973166) := by decide +kernel
private theorem other_w15_stage1_7 : pluckerChunk 185 58 58 26 243 8 29 cML_other_w15_stage1 rIL_other_w15_stage1 891 26 93 12050818 576973166 = (12342104, 618786188) := by decide +kernel
private theorem other_w15_stage1_8 : pluckerChunk 185 58 58 26 243 8 29 cML_other_w15_stage1 rIL_other_w15_stage1 891 26 67 12342104 618786188 = (12359520, 621683510) := by decide +kernel
private theorem other_w15_stage1_9 : pluckerChunk 185 58 58 26 243 8 29 cML_other_w15_stage1 rIL_other_w15_stage1 891 26 41 12359520 621683510 = (12359520, 621683510) := by decide +kernel
private theorem other_w15_stage1_10 : pluckerChunk 185 58 58 26 243 8 29 cML_other_w15_stage1 rIL_other_w15_stage1 891 26 15 12359520 621683510 = (12359520, 621683510) := by decide +kernel
private theorem other_w15_stage1_11 : pluckerChunk 185 58 58 26 243 8 29 cML_other_w15_stage1 rIL_other_w15_stage1 891 15 0 12359520 621683510 = (12359520, 621683510) := by decide +kernel
private theorem other_w15_stage1 : pluckerUGFast 185 58 58 26 243 8 = (12359520, 621683510) := by
  apply pluckerUGFast_of_chunk cMF_other_w15_stage1 root_other_w15_stage1 cm_other_w15_stage1 rl_other_w15_stage1
  rw [show 58 + 243 = 26 + 275 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage1_0]
  rw [show 275 = 26 + 249 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage1_1]
  rw [show 249 = 26 + 223 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage1_2]
  rw [show 223 = 26 + 197 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage1_3]
  rw [show 197 = 26 + 171 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage1_4]
  rw [show 171 = 26 + 145 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage1_5]
  rw [show 145 = 26 + 119 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage1_6]
  rw [show 119 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage1_7]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage1_8]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage1_9]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage1_10]
  exact other_w15_stage1_11
theorem w15_stage1 : skewCheck 3201 3280 25000 8 ⟨136,185,58,58,26,39,119⟩ = true :=
  skewCheck_of_vals stats_w15_stage1 rank_w15_stage1 other_w15_stage1 ug_w15_stage1 (by decide +kernel)

private theorem stats_w15_stage2 : triStatsFast 180 57 57 26 = (131760, 13672944, 4842378) := by decide +kernel
private theorem rank_w15_stage2_0 : triRankChunk 132 57 57 26 70 111 0 = 484956 := by decide +kernel
private theorem rank_w15_stage2_1 : triRankChunk 132 57 57 26 70 41 484956 = 3858099 := by decide +kernel
private theorem rank_w15_stage2_2 : triRankChunk 132 57 57 26 41 0 3858099 = 5048031 := by decide +kernel
private theorem rank_w15_stage2 : triRankFastB 132 180 57 57 26 = 5048031 := by
  apply triRankFastB_of_chunk
  rw [show 180 + 1 = 70 + 111 by decide, triRankChunk_add, Nat.zero_add, rank_w15_stage2_0]
  rw [show 111 = 70 + 41 by decide, triRankChunk_add, Nat.zero_add, rank_w15_stage2_1]
  exact rank_w15_stage2_2
private def cML_ug_w15_stage2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_ug_w15_stage2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 720, 765, 811, 857]
private theorem cMF_ug_w15_stage2 : cFastB 57 57 26 237 57 57 = 864 := by decide +kernel
private theorem root_ug_w15_stage2 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_ug_w15_stage2 : buildCMid 57 57 26 237 (nmin (180 + 1) 57) 0 = cML_ug_w15_stage2 := by decide +kernel
private theorem rl_ug_w15_stage2 : buildRInf 29 864 200 1 = rIL_ug_w15_stage2 := by decide +kernel
private theorem ug_w15_stage2_0 : pluckerChunk 180 57 57 26 237 29 29 cML_ug_w15_stage2 rIL_ug_w15_stage2 864 26 268 0 0 = (241836, 7698564) := by decide +kernel
private theorem ug_w15_stage2_1 : pluckerChunk 180 57 57 26 237 29 29 cML_ug_w15_stage2 rIL_ug_w15_stage2 864 26 242 241836 7698564 = (1631952, 55578363) := by decide +kernel
private theorem ug_w15_stage2_2 : pluckerChunk 180 57 57 26 237 29 29 cML_ug_w15_stage2 rIL_ug_w15_stage2 864 26 216 1631952 55578363 = (4020948, 161574185) := by decide +kernel
private theorem ug_w15_stage2_3 : pluckerChunk 180 57 57 26 237 29 29 cML_ug_w15_stage2 rIL_ug_w15_stage2 864 26 190 4020948 161574185 = (5877348, 290912901) := by decide +kernel
private theorem ug_w15_stage2_4 : pluckerChunk 180 57 57 26 237 29 29 cML_ug_w15_stage2 rIL_ug_w15_stage2 864 26 164 5877348 290912901 = (7149684, 412528993) := by decide +kernel
private theorem ug_w15_stage2_5 : pluckerChunk 180 57 57 26 237 29 29 cML_ug_w15_stage2 rIL_ug_w15_stage2 864 26 138 7149684 412528993 = (7837995, 496054396) := by decide +kernel
private theorem ug_w15_stage2_6 : pluckerChunk 180 57 57 26 237 29 29 cML_ug_w15_stage2 rIL_ug_w15_stage2 864 26 112 7837995 496054396 = (7999884, 519702184) := by decide +kernel
private theorem ug_w15_stage2_7 : pluckerChunk 180 57 57 26 237 29 29 cML_ug_w15_stage2 rIL_ug_w15_stage2 864 26 86 7999884 519702184 = (8000110, 519741605) := by decide +kernel
private theorem ug_w15_stage2_8 : pluckerChunk 180 57 57 26 237 29 29 cML_ug_w15_stage2 rIL_ug_w15_stage2 864 26 60 8000110 519741605 = (8000110, 519741605) := by decide +kernel
private theorem ug_w15_stage2_9 : pluckerChunk 180 57 57 26 237 29 29 cML_ug_w15_stage2 rIL_ug_w15_stage2 864 26 34 8000110 519741605 = (8000110, 519741605) := by decide +kernel
private theorem ug_w15_stage2_10 : pluckerChunk 180 57 57 26 237 29 29 cML_ug_w15_stage2 rIL_ug_w15_stage2 864 26 8 8000110 519741605 = (8000110, 519741605) := by decide +kernel
private theorem ug_w15_stage2_11 : pluckerChunk 180 57 57 26 237 29 29 cML_ug_w15_stage2 rIL_ug_w15_stage2 864 8 0 8000110 519741605 = (8000110, 519741605) := by decide +kernel
private theorem ug_w15_stage2 : pluckerUGFast 180 57 57 26 237 29 = (8000110, 519741605) := by
  apply pluckerUGFast_of_chunk cMF_ug_w15_stage2 root_ug_w15_stage2 cm_ug_w15_stage2 rl_ug_w15_stage2
  rw [show 57 + 237 = 26 + 268 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage2_0]
  rw [show 268 = 26 + 242 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage2_1]
  rw [show 242 = 26 + 216 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage2_2]
  rw [show 216 = 26 + 190 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage2_3]
  rw [show 190 = 26 + 164 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage2_4]
  rw [show 164 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage2_5]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage2_6]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage2_7]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage2_8]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage2_9]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage2_10]
  exact ug_w15_stage2_11
private def cML_other_w15_stage2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_other_w15_stage2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855]
private theorem cMF_other_w15_stage2 : cFastB 57 57 26 237 57 57 = 864 := by decide +kernel
private theorem root_other_w15_stage2 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem cm_other_w15_stage2 : buildCMid 57 57 26 237 (nmin (180 + 1) 57) 0 = cML_other_w15_stage2 := by decide +kernel
private theorem rl_other_w15_stage2 : buildRInf 12 864 200 1 = rIL_other_w15_stage2 := by decide +kernel
private theorem other_w15_stage2_0 : pluckerChunk 180 57 57 26 237 12 29 cML_other_w15_stage2 rIL_other_w15_stage2 864 26 268 0 0 = (271229, 4022773) := by decide +kernel
private theorem other_w15_stage2_1 : pluckerChunk 180 57 57 26 237 12 29 cML_other_w15_stage2 rIL_other_w15_stage2 864 26 242 271229 4022773 = (1848753, 31514217) := by decide +kernel
private theorem other_w15_stage2_2 : pluckerChunk 180 57 57 26 237 12 29 cML_other_w15_stage2 rIL_other_w15_stage2 864 26 216 1848753 31514217 = (4645347, 104037865) := by decide +kernel
private theorem other_w15_stage2_3 : pluckerChunk 180 57 57 26 237 12 29 cML_other_w15_stage2 rIL_other_w15_stage2 864 26 190 4645347 104037865 = (6948073, 218347053) := by decide +kernel
private theorem other_w15_stage2_4 : pluckerChunk 180 57 57 26 237 12 29 cML_other_w15_stage2 rIL_other_w15_stage2 864 26 164 6948073 218347053 = (8666907, 348136219) := by decide +kernel
private theorem other_w15_stage2_5 : pluckerChunk 180 57 57 26 237 12 29 cML_other_w15_stage2 rIL_other_w15_stage2 864 26 138 8666907 348136219 = (9801677, 463049329) := by decide +kernel
private theorem other_w15_stage2_6 : pluckerChunk 180 57 57 26 237 12 29 cML_other_w15_stage2 rIL_other_w15_stage2 864 26 112 9801677 463049329 = (10354784, 533038092) := by decide +kernel
private theorem other_w15_stage2_7 : pluckerChunk 180 57 57 26 237 12 29 cML_other_w15_stage2 rIL_other_w15_stage2 864 26 86 10354784 533038092 = (10455274, 548142179) := by decide +kernel
private theorem other_w15_stage2_8 : pluckerChunk 180 57 57 26 237 12 29 cML_other_w15_stage2 rIL_other_w15_stage2 864 26 60 10455274 548142179 = (10455283, 548143786) := by decide +kernel
private theorem other_w15_stage2_9 : pluckerChunk 180 57 57 26 237 12 29 cML_other_w15_stage2 rIL_other_w15_stage2 864 26 34 10455283 548143786 = (10455283, 548143786) := by decide +kernel
private theorem other_w15_stage2_10 : pluckerChunk 180 57 57 26 237 12 29 cML_other_w15_stage2 rIL_other_w15_stage2 864 26 8 10455283 548143786 = (10455283, 548143786) := by decide +kernel
private theorem other_w15_stage2_11 : pluckerChunk 180 57 57 26 237 12 29 cML_other_w15_stage2 rIL_other_w15_stage2 864 8 0 10455283 548143786 = (10455283, 548143786) := by decide +kernel
private theorem other_w15_stage2 : pluckerUGFast 180 57 57 26 237 12 = (10455283, 548143786) := by
  apply pluckerUGFast_of_chunk cMF_other_w15_stage2 root_other_w15_stage2 cm_other_w15_stage2 rl_other_w15_stage2
  rw [show 57 + 237 = 26 + 268 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage2_0]
  rw [show 268 = 26 + 242 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage2_1]
  rw [show 242 = 26 + 216 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage2_2]
  rw [show 216 = 26 + 190 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage2_3]
  rw [show 190 = 26 + 164 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage2_4]
  rw [show 164 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage2_5]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage2_6]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage2_7]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage2_8]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage2_9]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage2_10]
  exact other_w15_stage2_11
theorem w15_stage2 : skewCheck 3201 3280 25000 12 ⟨132,180,57,57,26,29,119⟩ = true :=
  skewCheck_of_vals stats_w15_stage2 rank_w15_stage2 other_w15_stage2 ug_w15_stage2 (by decide +kernel)

private theorem stats_w15_stage3 : triStatsFast 174 55 55 26 = (119475, 11982195, 4245705) := by decide +kernel
private theorem rank_w15_stage3_0 : triRankChunk 128 55 55 26 70 105 0 = 479725 := by decide +kernel
private theorem rank_w15_stage3_1 : triRankChunk 128 55 55 26 70 35 479725 = 3678145 := by decide +kernel
private theorem rank_w15_stage3_2 : triRankChunk 128 55 55 26 35 0 3678145 = 4459755 := by decide +kernel
private theorem rank_w15_stage3 : triRankFastB 128 174 55 55 26 = 4459755 := by
  apply triRankFastB_of_chunk
  rw [show 174 + 1 = 70 + 105 by decide, triRankChunk_add, Nat.zero_add, rank_w15_stage3_0]
  rw [show 105 = 70 + 35 by decide, triRankChunk_add, Nat.zero_add, rank_w15_stage3_1]
  exact rank_w15_stage3_2
private def cML_ug_w15_stage3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 485, 510, 534, 557, 579, 600, 620, 639, 657, 674, 690, 705, 719, 732, 744, 755, 765, 774, 782, 789, 795, 800, 804, 807, 809]
private def rIL_ug_w15_stage3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693, 732, 772]
private theorem cMF_ug_w15_stage3 : cFastB 55 55 26 229 55 55 = 810 := by decide +kernel
private theorem root_ug_w15_stage3 : Nat.sqrt 810 = 28 := by decide +kernel
private theorem cm_ug_w15_stage3 : buildCMid 55 55 26 229 (nmin (174 + 1) 55) 0 = cML_ug_w15_stage3 := by decide +kernel
private theorem rl_ug_w15_stage3 : buildRInf 23 810 200 1 = rIL_ug_w15_stage3 := by decide +kernel
private theorem ug_w15_stage3_0 : pluckerChunk 174 55 55 26 229 23 28 cML_ug_w15_stage3 rIL_ug_w15_stage3 810 26 258 0 0 = (241836, 6247548) := by decide +kernel
private theorem ug_w15_stage3_1 : pluckerChunk 174 55 55 26 229 23 28 cML_ug_w15_stage3 rIL_ug_w15_stage3 810 26 232 241836 6247548 = (1631952, 45786651) := by decide +kernel
private theorem ug_w15_stage3_2 : pluckerChunk 174 55 55 26 229 23 28 cML_ug_w15_stage3 rIL_ug_w15_stage3 810 26 206 1631952 45786651 = (3887499, 134919667) := by decide +kernel
private theorem ug_w15_stage3_3 : pluckerChunk 174 55 55 26 229 23 28 cML_ug_w15_stage3 rIL_ug_w15_stage3 810 26 180 3887499 134919667 = (5616473, 247571440) := by decide +kernel
private theorem ug_w15_stage3_4 : pluckerChunk 174 55 55 26 229 23 28 cML_ug_w15_stage3 rIL_ug_w15_stage3 810 26 154 5616473 247571440 = (6797887, 355128201) := by decide +kernel
private theorem ug_w15_stage3_5 : pluckerChunk 174 55 55 26 229 23 28 cML_ug_w15_stage3 rIL_ug_w15_stage3 810 26 128 6797887 355128201 = (7431780, 429120379) := by decide +kernel
private theorem ug_w15_stage3_6 : pluckerChunk 174 55 55 26 229 23 28 cML_ug_w15_stage3 rIL_ug_w15_stage3 810 26 102 7431780 429120379 = (7575629, 449427349) := by decide +kernel
private theorem ug_w15_stage3_7 : pluckerChunk 174 55 55 26 229 23 28 cML_ug_w15_stage3 rIL_ug_w15_stage3 810 26 76 7575629 449427349 = (7575783, 449453385) := by decide +kernel
private theorem ug_w15_stage3_8 : pluckerChunk 174 55 55 26 229 23 28 cML_ug_w15_stage3 rIL_ug_w15_stage3 810 26 50 7575783 449453385 = (7575783, 449453385) := by decide +kernel
private theorem ug_w15_stage3_9 : pluckerChunk 174 55 55 26 229 23 28 cML_ug_w15_stage3 rIL_ug_w15_stage3 810 26 24 7575783 449453385 = (7575783, 449453385) := by decide +kernel
private theorem ug_w15_stage3_10 : pluckerChunk 174 55 55 26 229 23 28 cML_ug_w15_stage3 rIL_ug_w15_stage3 810 24 0 7575783 449453385 = (7575783, 449453385) := by decide +kernel
private theorem ug_w15_stage3 : pluckerUGFast 174 55 55 26 229 23 = (7575783, 449453385) := by
  apply pluckerUGFast_of_chunk cMF_ug_w15_stage3 root_ug_w15_stage3 cm_ug_w15_stage3 rl_ug_w15_stage3
  rw [show 55 + 229 = 26 + 258 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage3_0]
  rw [show 258 = 26 + 232 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage3_1]
  rw [show 232 = 26 + 206 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage3_2]
  rw [show 206 = 26 + 180 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage3_3]
  rw [show 180 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage3_4]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage3_5]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage3_6]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage3_7]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage3_8]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage3_9]
  exact ug_w15_stage3_10
private def cML_other_w15_stage3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 485, 510, 534, 557, 579, 600, 620, 639, 657, 674, 690, 705, 719, 732, 744, 755, 765, 774, 782, 789, 795, 800, 804, 807, 809]
private def rIL_other_w15_stage3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424, 452, 481, 510, 540, 570, 601, 632, 664, 696, 729, 762, 796]
private theorem cMF_other_w15_stage3 : cFastB 55 55 26 229 55 55 = 810 := by decide +kernel
private theorem root_other_w15_stage3 : Nat.sqrt 810 = 28 := by decide +kernel
private theorem cm_other_w15_stage3 : buildCMid 55 55 26 229 (nmin (174 + 1) 55) 0 = cML_other_w15_stage3 := by decide +kernel
private theorem rl_other_w15_stage3 : buildRInf 15 810 200 1 = rIL_other_w15_stage3 := by decide +kernel
private theorem other_w15_stage3_0 : pluckerChunk 174 55 55 26 229 15 28 cML_other_w15_stage3 rIL_other_w15_stage3 810 26 258 0 0 = (255668, 4559260) := by decide +kernel
private theorem other_w15_stage3_1 : pluckerChunk 174 55 55 26 229 15 28 cML_other_w15_stage3 rIL_other_w15_stage3 810 26 232 255668 4559260 = (1733976, 34768419) := by decide +kernel
private theorem other_w15_stage3_2 : pluckerChunk 174 55 55 26 229 15 28 cML_other_w15_stage3 rIL_other_w15_stage3 810 26 206 1733976 34768419 = (4174243, 109671394) := by decide +kernel
private theorem other_w15_stage3_3 : pluckerChunk 174 55 55 26 229 15 28 cML_other_w15_stage3 rIL_other_w15_stage3 810 26 180 4174243 109671394 = (6099283, 217019999) := by decide +kernel
private theorem other_w15_stage3_4 : pluckerChunk 174 55 55 26 229 15 28 cML_other_w15_stage3 rIL_other_w15_stage3 810 26 154 6099283 217019999 = (7476763, 329469024) := by decide +kernel
private theorem other_w15_stage3_5 : pluckerChunk 174 55 55 26 229 15 28 cML_other_w15_stage3 rIL_other_w15_stage3 810 26 128 7476763 329469024 = (8306683, 418545349) := by decide +kernel
private theorem other_w15_stage3_6 : pluckerChunk 174 55 55 26 229 15 28 cML_other_w15_stage3 rIL_other_w15_stage3 810 26 102 8306683 418545349 = (8606407, 458181655) := by decide +kernel
private theorem other_w15_stage3_7 : pluckerChunk 174 55 55 26 229 15 28 cML_other_w15_stage3 rIL_other_w15_stage3 810 26 76 8606407 458181655 = (8622563, 460696780) := by decide +kernel
private theorem other_w15_stage3_8 : pluckerChunk 174 55 55 26 229 15 28 cML_other_w15_stage3 rIL_other_w15_stage3 810 26 50 8622563 460696780 = (8622563, 460696780) := by decide +kernel
private theorem other_w15_stage3_9 : pluckerChunk 174 55 55 26 229 15 28 cML_other_w15_stage3 rIL_other_w15_stage3 810 26 24 8622563 460696780 = (8622563, 460696780) := by decide +kernel
private theorem other_w15_stage3_10 : pluckerChunk 174 55 55 26 229 15 28 cML_other_w15_stage3 rIL_other_w15_stage3 810 24 0 8622563 460696780 = (8622563, 460696780) := by decide +kernel
private theorem other_w15_stage3 : pluckerUGFast 174 55 55 26 229 15 = (8622563, 460696780) := by
  apply pluckerUGFast_of_chunk cMF_other_w15_stage3 root_other_w15_stage3 cm_other_w15_stage3 rl_other_w15_stage3
  rw [show 55 + 229 = 26 + 258 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage3_0]
  rw [show 258 = 26 + 232 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage3_1]
  rw [show 232 = 26 + 206 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage3_2]
  rw [show 206 = 26 + 180 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage3_3]
  rw [show 180 = 26 + 154 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage3_4]
  rw [show 154 = 26 + 128 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage3_5]
  rw [show 128 = 26 + 102 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage3_6]
  rw [show 102 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage3_7]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage3_8]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage3_9]
  exact other_w15_stage3_10
theorem w15_stage3 : skewCheck 3201 3280 25000 15 ⟨128,174,55,55,26,23,119⟩ = true :=
  skewCheck_of_vals stats_w15_stage3 rank_w15_stage3 other_w15_stage3 ug_w15_stage3 (by decide +kernel)

private theorem stats_w15_stage4 : triStatsFast 162 50 50 23 = (92736, 8632792, 2991416) := by decide +kernel
private theorem rank_w15_stage4_0 : triRankChunk 119 50 50 23 70 93 0 = 418888 := by decide +kernel
private theorem rank_w15_stage4_1 : triRankChunk 119 50 50 23 70 23 418888 = 2991584 := by decide +kernel
private theorem rank_w15_stage4_2 : triRankChunk 119 50 50 23 23 0 2991584 = 3227334 := by decide +kernel
private theorem rank_w15_stage4 : triRankFastB 119 162 50 50 23 = 3227334 := by
  apply triRankFastB_of_chunk
  rw [show 162 + 1 = 70 + 93 by decide, triRankChunk_add, Nat.zero_add, rank_w15_stage4_0]
  rw [show 93 = 70 + 23 by decide, triRankChunk_add, Nat.zero_add, rank_w15_stage4_1]
  exact rank_w15_stage4_2
private def cML_ug_w15_stage4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 419, 441, 462, 482, 501, 519, 536, 552, 567, 581, 594, 606, 617, 627, 636, 644, 651, 657, 662, 666, 669, 671]
private def rIL_ug_w15_stage4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655]
private theorem cMF_ug_w15_stage4 : cFastB 50 50 23 212 50 50 = 672 := by decide +kernel
private theorem root_ug_w15_stage4 : Nat.sqrt 672 = 25 := by decide +kernel
private theorem cm_ug_w15_stage4 : buildCMid 50 50 23 212 (nmin (162 + 1) 50) 0 = cML_ug_w15_stage4 := by decide +kernel
private theorem rl_ug_w15_stage4 : buildRInf 19 672 200 1 = rIL_ug_w15_stage4 := by decide +kernel
private theorem ug_w15_stage4_0 : pluckerChunk 162 50 50 23 212 19 25 cML_ug_w15_stage4 rIL_ug_w15_stage4 672 26 236 0 0 = (228004, 4978476) := by decide +kernel
private theorem ug_w15_stage4_1 : pluckerChunk 162 50 50 23 212 19 25 cML_ug_w15_stage4 rIL_ug_w15_stage4 672 26 210 228004 4978476 = (1525384, 36778649) := by decide +kernel
private theorem ug_w15_stage4_2 : pluckerChunk 162 50 50 23 212 19 25 cML_ug_w15_stage4 rIL_ug_w15_stage4 672 26 184 1525384 36778649 = (3242545, 104511358) := by decide +kernel
private theorem ug_w15_stage4_3 : pluckerChunk 162 50 50 23 212 19 25 cML_ug_w15_stage4 rIL_ug_w15_stage4 672 26 158 3242545 104511358 = (4505677, 187027168) := by decide +kernel
private theorem ug_w15_stage4_4 : pluckerChunk 162 50 50 23 212 19 25 cML_ug_w15_stage4 rIL_ug_w15_stage4 672 26 132 4505677 187027168 = (5314537, 260725234) := by decide +kernel
private theorem ug_w15_stage4_5 : pluckerChunk 162 50 50 23 212 19 25 cML_ug_w15_stage4 rIL_ug_w15_stage4 672 26 106 5314537 260725234 = (5670910, 302196727) := by decide +kernel
private theorem ug_w15_stage4_6 : pluckerChunk 162 50 50 23 212 19 25 cML_ug_w15_stage4 rIL_ug_w15_stage4 672 26 80 5670910 302196727 = (5705502, 307024094) := by decide +kernel
private theorem ug_w15_stage4_7 : pluckerChunk 162 50 50 23 212 19 25 cML_ug_w15_stage4 rIL_ug_w15_stage4 672 26 54 5705502 307024094 = (5705502, 307024094) := by decide +kernel
private theorem ug_w15_stage4_8 : pluckerChunk 162 50 50 23 212 19 25 cML_ug_w15_stage4 rIL_ug_w15_stage4 672 26 28 5705502 307024094 = (5705502, 307024094) := by decide +kernel
private theorem ug_w15_stage4_9 : pluckerChunk 162 50 50 23 212 19 25 cML_ug_w15_stage4 rIL_ug_w15_stage4 672 26 2 5705502 307024094 = (5705502, 307024094) := by decide +kernel
private theorem ug_w15_stage4_10 : pluckerChunk 162 50 50 23 212 19 25 cML_ug_w15_stage4 rIL_ug_w15_stage4 672 2 0 5705502 307024094 = (5705502, 307024094) := by decide +kernel
private theorem ug_w15_stage4 : pluckerUGFast 162 50 50 23 212 19 = (5705502, 307024094) := by
  apply pluckerUGFast_of_chunk cMF_ug_w15_stage4 root_ug_w15_stage4 cm_ug_w15_stage4 rl_ug_w15_stage4
  rw [show 50 + 212 = 26 + 236 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage4_0]
  rw [show 236 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage4_1]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage4_2]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage4_3]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage4_4]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage4_5]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage4_6]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage4_7]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage4_8]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage4_9]
  exact ug_w15_stage4_10
private def cML_other_w15_stage4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 419, 441, 462, 482, 501, 519, 536, 552, 567, 581, 594, 606, 617, 627, 636, 644, 651, 657, 662, 666, 669, 671]
private def rIL_other_w15_stage4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584, 616, 648]
private theorem cMF_other_w15_stage4 : cFastB 50 50 23 212 50 50 = 672 := by decide +kernel
private theorem root_other_w15_stage4 : Nat.sqrt 672 = 25 := by decide +kernel
private theorem cm_other_w15_stage4 : buildCMid 50 50 23 212 (nmin (162 + 1) 50) 0 = cML_other_w15_stage4 := by decide +kernel
private theorem rl_other_w15_stage4 : buildRInf 16 672 200 1 = rIL_other_w15_stage4 := by decide +kernel
private theorem other_w15_stage4_0 : pluckerChunk 162 50 50 23 212 16 25 cML_other_w15_stage4 rIL_other_w15_stage4 672 26 236 0 0 = (233191, 4392051) := by decide +kernel
private theorem other_w15_stage4_1 : pluckerChunk 162 50 50 23 212 16 25 cML_other_w15_stage4 rIL_other_w15_stage4 672 26 210 233191 4392051 = (1563574, 33000417) := by decide +kernel
private theorem other_w15_stage4_2 : pluckerChunk 162 50 50 23 212 16 25 cML_other_w15_stage4 rIL_other_w15_stage4 672 26 184 1563574 33000417 = (3339862, 97045955) := by decide +kernel
private theorem other_w15_stage4_3 : pluckerChunk 162 50 50 23 212 16 25 cML_other_w15_stage4 rIL_other_w15_stage4 672 26 158 3339862 97045955 = (4663158, 178904875) := by decide +kernel
private theorem other_w15_stage4_4 : pluckerChunk 162 50 50 23 212 16 25 cML_other_w15_stage4 rIL_other_w15_stage4 672 26 132 4663158 178904875 = (5532182, 255074579) := by decide +kernel
private theorem other_w15_stage4_5 : pluckerChunk 162 50 50 23 212 16 25 cML_other_w15_stage4 rIL_other_w15_stage4 672 26 106 5532182 255074579 = (5947559, 302005611) := by decide +kernel
private theorem other_w15_stage4_6 : pluckerChunk 162 50 50 23 212 16 25 cML_other_w15_stage4 rIL_other_w15_stage4 672 26 80 5947559 302005611 = (6006218, 309996384) := by decide +kernel
private theorem other_w15_stage4_7 : pluckerChunk 162 50 50 23 212 16 25 cML_other_w15_stage4 rIL_other_w15_stage4 672 26 54 6006218 309996384 = (6006218, 309996384) := by decide +kernel
private theorem other_w15_stage4_8 : pluckerChunk 162 50 50 23 212 16 25 cML_other_w15_stage4 rIL_other_w15_stage4 672 26 28 6006218 309996384 = (6006218, 309996384) := by decide +kernel
private theorem other_w15_stage4_9 : pluckerChunk 162 50 50 23 212 16 25 cML_other_w15_stage4 rIL_other_w15_stage4 672 26 2 6006218 309996384 = (6006218, 309996384) := by decide +kernel
private theorem other_w15_stage4_10 : pluckerChunk 162 50 50 23 212 16 25 cML_other_w15_stage4 rIL_other_w15_stage4 672 2 0 6006218 309996384 = (6006218, 309996384) := by decide +kernel
private theorem other_w15_stage4 : pluckerUGFast 162 50 50 23 212 16 = (6006218, 309996384) := by
  apply pluckerUGFast_of_chunk cMF_other_w15_stage4 root_other_w15_stage4 cm_other_w15_stage4 rl_other_w15_stage4
  rw [show 50 + 212 = 26 + 236 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage4_0]
  rw [show 236 = 26 + 210 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage4_1]
  rw [show 210 = 26 + 184 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage4_2]
  rw [show 184 = 26 + 158 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage4_3]
  rw [show 158 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage4_4]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage4_5]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage4_6]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage4_7]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage4_8]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage4_9]
  exact other_w15_stage4_10
theorem w15_stage4 : skewCheck 3201 3280 25000 16 ⟨119,162,50,50,23,19,119⟩ = true :=
  skewCheck_of_vals stats_w15_stage4 rank_w15_stage4 other_w15_stage4 ug_w15_stage4 (by decide +kernel)

private theorem stats_w15_stage5 : triStatsFast 148 46 46 20 = (71442, 6080697, 2108358) := by decide +kernel
private theorem rank_w15_stage5_0 : triRankChunk 109 46 46 20 70 79 0 = 398100 := by decide +kernel
private theorem rank_w15_stage5_1 : triRankChunk 109 46 46 20 70 9 398100 = 2267466 := by decide +kernel
private theorem rank_w15_stage5_2 : triRankChunk 109 46 46 20 9 0 2267466 = 2284461 := by decide +kernel
private theorem rank_w15_stage5 : triRankFastB 109 148 46 46 20 = 2284461 := by
  apply triRankFastB_of_chunk
  rw [show 148 + 1 = 70 + 79 by decide, triRankChunk_add, Nat.zero_add, rank_w15_stage5_0]
  rw [show 79 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, rank_w15_stage5_1]
  exact rank_w15_stage5_2
private def cML_ug_w15_stage5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 377, 396, 414, 431, 447, 462, 476, 489, 501, 512, 522, 531, 539, 546, 552, 557, 561, 564, 566]
private def rIL_ug_w15_stage5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553]
private theorem cMF_ug_w15_stage5 : cFastB 46 46 20 194 46 46 = 567 := by decide +kernel
private theorem root_ug_w15_stage5 : Nat.sqrt 567 = 23 := by decide +kernel
private theorem cm_ug_w15_stage5 : buildCMid 46 46 20 194 (nmin (148 + 1) 46) 0 = cML_ug_w15_stage5 := by decide +kernel
private theorem rl_ug_w15_stage5 : buildRInf 16 567 200 1 = rIL_ug_w15_stage5 := by decide +kernel
private theorem ug_w15_stage5_0 : pluckerChunk 148 46 46 20 194 16 23 cML_ug_w15_stage5 rIL_ug_w15_stage5 567 26 214 0 0 = (208985, 3936645) := by decide +kernel
private theorem ug_w15_stage5_1 : pluckerChunk 148 46 46 20 194 16 23 cML_ug_w15_stage5 rIL_ug_w15_stage5 567 26 188 208985 3936645 = (1341080, 28980610) := by decide +kernel
private theorem ug_w15_stage5_2 : pluckerChunk 148 46 46 20 194 16 23 cML_ug_w15_stage5 rIL_ug_w15_stage5 567 26 162 1341080 28980610 = (2606128, 79348326) := by decide +kernel
private theorem ug_w15_stage5_3 : pluckerChunk 148 46 46 20 194 16 23 cML_ug_w15_stage5 rIL_ug_w15_stage5 567 26 136 2606128 79348326 = (3487983, 137235623) := by decide +kernel
private theorem ug_w15_stage5_4 : pluckerChunk 148 46 46 20 194 16 23 cML_ug_w15_stage5 rIL_ug_w15_stage5 567 26 110 3487983 137235623 = (3986546, 182718995) := by decide +kernel
private theorem ug_w15_stage5_5 : pluckerChunk 148 46 46 20 194 16 23 cML_ug_w15_stage5 rIL_ug_w15_stage5 567 26 84 3986546 182718995 = (4122427, 198386923) := by decide +kernel
private theorem ug_w15_stage5_6 : pluckerChunk 148 46 46 20 194 16 23 cML_ug_w15_stage5 rIL_ug_w15_stage5 567 26 58 4122427 198386923 = (4123246, 198501612) := by decide +kernel
private theorem ug_w15_stage5_7 : pluckerChunk 148 46 46 20 194 16 23 cML_ug_w15_stage5 rIL_ug_w15_stage5 567 26 32 4123246 198501612 = (4123246, 198501612) := by decide +kernel
private theorem ug_w15_stage5_8 : pluckerChunk 148 46 46 20 194 16 23 cML_ug_w15_stage5 rIL_ug_w15_stage5 567 26 6 4123246 198501612 = (4123246, 198501612) := by decide +kernel
private theorem ug_w15_stage5_9 : pluckerChunk 148 46 46 20 194 16 23 cML_ug_w15_stage5 rIL_ug_w15_stage5 567 6 0 4123246 198501612 = (4123246, 198501612) := by decide +kernel
private theorem ug_w15_stage5 : pluckerUGFast 148 46 46 20 194 16 = (4123246, 198501612) := by
  apply pluckerUGFast_of_chunk cMF_ug_w15_stage5 root_ug_w15_stage5 cm_ug_w15_stage5 rl_ug_w15_stage5
  rw [show 46 + 194 = 26 + 214 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage5_0]
  rw [show 214 = 26 + 188 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage5_1]
  rw [show 188 = 26 + 162 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage5_2]
  rw [show 162 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage5_3]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage5_4]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage5_5]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage5_6]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage5_7]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage5_8]
  exact ug_w15_stage5_9
private def cML_other_w15_stage5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 377, 396, 414, 431, 447, 462, 476, 489, 501, 512, 522, 531, 539, 546, 552, 557, 561, 564, 566]
private def rIL_other_w15_stage5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553]
private theorem cMF_other_w15_stage5 : cFastB 46 46 20 194 46 46 = 567 := by decide +kernel
private theorem root_other_w15_stage5 : Nat.sqrt 567 = 23 := by decide +kernel
private theorem cm_other_w15_stage5 : buildCMid 46 46 20 194 (nmin (148 + 1) 46) 0 = cML_other_w15_stage5 := by decide +kernel
private theorem rl_other_w15_stage5 : buildRInf 16 567 200 1 = rIL_other_w15_stage5 := by decide +kernel
private theorem other_w15_stage5_0 : pluckerChunk 148 46 46 20 194 16 23 cML_other_w15_stage5 rIL_other_w15_stage5 567 26 214 0 0 = (208985, 3936645) := by decide +kernel
private theorem other_w15_stage5_1 : pluckerChunk 148 46 46 20 194 16 23 cML_other_w15_stage5 rIL_other_w15_stage5 567 26 188 208985 3936645 = (1341080, 28980610) := by decide +kernel
private theorem other_w15_stage5_2 : pluckerChunk 148 46 46 20 194 16 23 cML_other_w15_stage5 rIL_other_w15_stage5 567 26 162 1341080 28980610 = (2606128, 79348326) := by decide +kernel
private theorem other_w15_stage5_3 : pluckerChunk 148 46 46 20 194 16 23 cML_other_w15_stage5 rIL_other_w15_stage5 567 26 136 2606128 79348326 = (3487983, 137235623) := by decide +kernel
private theorem other_w15_stage5_4 : pluckerChunk 148 46 46 20 194 16 23 cML_other_w15_stage5 rIL_other_w15_stage5 567 26 110 3487983 137235623 = (3986546, 182718995) := by decide +kernel
private theorem other_w15_stage5_5 : pluckerChunk 148 46 46 20 194 16 23 cML_other_w15_stage5 rIL_other_w15_stage5 567 26 84 3986546 182718995 = (4122427, 198386923) := by decide +kernel
private theorem other_w15_stage5_6 : pluckerChunk 148 46 46 20 194 16 23 cML_other_w15_stage5 rIL_other_w15_stage5 567 26 58 4122427 198386923 = (4123246, 198501612) := by decide +kernel
private theorem other_w15_stage5_7 : pluckerChunk 148 46 46 20 194 16 23 cML_other_w15_stage5 rIL_other_w15_stage5 567 26 32 4123246 198501612 = (4123246, 198501612) := by decide +kernel
private theorem other_w15_stage5_8 : pluckerChunk 148 46 46 20 194 16 23 cML_other_w15_stage5 rIL_other_w15_stage5 567 26 6 4123246 198501612 = (4123246, 198501612) := by decide +kernel
private theorem other_w15_stage5_9 : pluckerChunk 148 46 46 20 194 16 23 cML_other_w15_stage5 rIL_other_w15_stage5 567 6 0 4123246 198501612 = (4123246, 198501612) := by decide +kernel
private theorem other_w15_stage5 : pluckerUGFast 148 46 46 20 194 16 = (4123246, 198501612) := by
  apply pluckerUGFast_of_chunk cMF_other_w15_stage5 root_other_w15_stage5 cm_other_w15_stage5 rl_other_w15_stage5
  rw [show 46 + 194 = 26 + 214 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage5_0]
  rw [show 214 = 26 + 188 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage5_1]
  rw [show 188 = 26 + 162 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage5_2]
  rw [show 162 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage5_3]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage5_4]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage5_5]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage5_6]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage5_7]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage5_8]
  exact other_w15_stage5_9
theorem w15_stage5 : skewCheck 3201 3280 25000 16 ⟨109,148,46,46,20,16,118⟩ = true :=
  skewCheck_of_vals stats_w15_stage5 rank_w15_stage5 other_w15_stage5 ug_w15_stage5 (by decide +kernel)

private theorem stats_w15_stage6 : triStatsFast 157 47 47 17 = (75051, 6743523, 2211642) := by decide +kernel
private theorem rank_w15_stage6_0 : triRankChunk 115 47 47 17 70 88 0 = 348615 := by decide +kernel
private theorem rank_w15_stage6_1 : triRankChunk 115 47 47 17 70 18 348615 = 2415267 := by decide +kernel
private theorem rank_w15_stage6_2 : triRankChunk 115 47 47 17 18 0 2415267 = 2531832 := by decide +kernel
private theorem rank_w15_stage6 : triRankFastB 115 157 47 47 17 = 2531832 := by
  apply triRankFastB_of_chunk
  rw [show 157 + 1 = 70 + 88 by decide, triRankChunk_add, Nat.zero_add, rank_w15_stage6_0]
  rw [show 88 = 70 + 18 by decide, triRankChunk_add, Nat.zero_add, rank_w15_stage6_1]
  exact rank_w15_stage6_2
private def cML_ug_w15_stage6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 387, 405, 422, 438, 453, 467, 480, 492, 503, 513, 522, 530, 537, 543, 548, 552, 555, 557]
private def rIL_ug_w15_stage6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497, 526, 555]
private theorem cMF_ug_w15_stage6 : cFastB 47 47 17 204 47 47 = 558 := by decide +kernel
private theorem root_ug_w15_stage6 : Nat.sqrt 558 = 23 := by decide +kernel
private theorem cm_ug_w15_stage6 : buildCMid 47 47 17 204 (nmin (157 + 1) 47) 0 = cML_ug_w15_stage6 := by decide +kernel
private theorem rl_ug_w15_stage6 : buildRInf 14 558 200 1 = rIL_ug_w15_stage6 := by decide +kernel
private theorem ug_w15_stage6_0 : pluckerChunk 157 47 47 17 204 14 23 cML_ug_w15_stage6 rIL_ug_w15_stage6 558 26 225 0 0 = (228004, 3838456) := by decide +kernel
private theorem ug_w15_stage6_1 : pluckerChunk 157 47 47 17 204 14 23 cML_ug_w15_stage6 rIL_ug_w15_stage6 558 26 199 228004 3838456 = (1453320, 28563188) := by decide +kernel
private theorem ug_w15_stage6_2 : pluckerChunk 157 47 47 17 204 14 23 cML_ug_w15_stage6 rIL_ug_w15_stage6 558 26 173 1453320 28563188 = (2860153, 80957400) := by decide +kernel
private theorem ug_w15_stage6_3 : pluckerChunk 157 47 47 17 204 14 23 cML_ug_w15_stage6 rIL_ug_w15_stage6 558 26 147 2860153 80957400 = (3890273, 145946779) := by decide +kernel
private theorem ug_w15_stage6_4 : pluckerChunk 157 47 47 17 204 14 23 cML_ug_w15_stage6 rIL_ug_w15_stage6 558 26 121 3890273 145946779 = (4543185, 203960514) := by decide +kernel
private theorem ug_w15_stage6_5 : pluckerChunk 157 47 47 17 204 14 23 cML_ug_w15_stage6 rIL_ug_w15_stage6 558 26 95 4543185 203960514 = (4820674, 235593619) := by decide +kernel
private theorem ug_w15_stage6_6 : pluckerChunk 157 47 47 17 204 14 23 cML_ug_w15_stage6 rIL_ug_w15_stage6 558 26 69 4820674 235593619 = (4843453, 238713667) := by decide +kernel
private theorem ug_w15_stage6_7 : pluckerChunk 157 47 47 17 204 14 23 cML_ug_w15_stage6 rIL_ug_w15_stage6 558 26 43 4843453 238713667 = (4843453, 238713667) := by decide +kernel
private theorem ug_w15_stage6_8 : pluckerChunk 157 47 47 17 204 14 23 cML_ug_w15_stage6 rIL_ug_w15_stage6 558 26 17 4843453 238713667 = (4843453, 238713667) := by decide +kernel
private theorem ug_w15_stage6_9 : pluckerChunk 157 47 47 17 204 14 23 cML_ug_w15_stage6 rIL_ug_w15_stage6 558 17 0 4843453 238713667 = (4843453, 238713667) := by decide +kernel
private theorem ug_w15_stage6 : pluckerUGFast 157 47 47 17 204 14 = (4843453, 238713667) := by
  apply pluckerUGFast_of_chunk cMF_ug_w15_stage6 root_ug_w15_stage6 cm_ug_w15_stage6 rl_ug_w15_stage6
  rw [show 47 + 204 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage6_0]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage6_1]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage6_2]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage6_3]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage6_4]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage6_5]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage6_6]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage6_7]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage6_8]
  exact ug_w15_stage6_9
private def cML_other_w15_stage6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 333, 351, 369, 387, 405, 422, 438, 453, 467, 480, 492, 503, 513, 522, 530, 537, 543, 548, 552, 555, 557]
private def rIL_other_w15_stage6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441, 471, 502, 533]
private theorem cMF_other_w15_stage6 : cFastB 47 47 17 204 47 47 = 558 := by decide +kernel
private theorem root_other_w15_stage6 : Nat.sqrt 558 = 23 := by decide +kernel
private theorem cm_other_w15_stage6 : buildCMid 47 47 17 204 (nmin (157 + 1) 47) 0 = cML_other_w15_stage6 := by decide +kernel
private theorem rl_other_w15_stage6 : buildRInf 17 558 200 1 = rIL_other_w15_stage6 := by decide +kernel
private theorem other_w15_stage6_0 : pluckerChunk 157 47 47 17 204 17 23 cML_other_w15_stage6 rIL_other_w15_stage6 558 26 225 0 0 = (222817, 4419694) := by decide +kernel
private theorem other_w15_stage6_1 : pluckerChunk 157 47 47 17 204 17 23 cML_other_w15_stage6 rIL_other_w15_stage6 558 26 199 222817 4419694 = (1416603, 32129302) := by decide +kernel
private theorem other_w15_stage6_2 : pluckerChunk 157 47 47 17 204 17 23 cML_other_w15_stage6 rIL_other_w15_stage6 558 26 173 1416603 32129302 = (2773321, 87358163) := by decide +kernel
private theorem other_w15_stage6_3 : pluckerChunk 157 47 47 17 204 17 23 cML_other_w15_stage6 rIL_other_w15_stage6 558 26 147 2773321 87358163 = (3752897, 152592332) := by decide +kernel
private theorem other_w15_stage6_4 : pluckerChunk 157 47 47 17 204 17 23 cML_other_w15_stage6 rIL_other_w15_stage6 558 26 121 3752897 152592332 = (4355265, 208222569) := by decide +kernel
private theorem other_w15_stage6_5 : pluckerChunk 157 47 47 17 204 17 23 cML_other_w15_stage6 rIL_other_w15_stage6 558 26 95 4355265 208222569 = (4584521, 235129091) := by decide +kernel
private theorem other_w15_stage6_6 : pluckerChunk 157 47 47 17 204 17 23 cML_other_w15_stage6 rIL_other_w15_stage6 558 26 69 4584521 235129091 = (4595042, 236609472) := by decide +kernel
private theorem other_w15_stage6_7 : pluckerChunk 157 47 47 17 204 17 23 cML_other_w15_stage6 rIL_other_w15_stage6 558 26 43 4595042 236609472 = (4595042, 236609472) := by decide +kernel
private theorem other_w15_stage6_8 : pluckerChunk 157 47 47 17 204 17 23 cML_other_w15_stage6 rIL_other_w15_stage6 558 26 17 4595042 236609472 = (4595042, 236609472) := by decide +kernel
private theorem other_w15_stage6_9 : pluckerChunk 157 47 47 17 204 17 23 cML_other_w15_stage6 rIL_other_w15_stage6 558 17 0 4595042 236609472 = (4595042, 236609472) := by decide +kernel
private theorem other_w15_stage6 : pluckerUGFast 157 47 47 17 204 17 = (4595042, 236609472) := by
  apply pluckerUGFast_of_chunk cMF_other_w15_stage6 root_other_w15_stage6 cm_other_w15_stage6 rl_other_w15_stage6
  rw [show 47 + 204 = 26 + 225 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage6_0]
  rw [show 225 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage6_1]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage6_2]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage6_3]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage6_4]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage6_5]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage6_6]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage6_7]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage6_8]
  exact other_w15_stage6_9
theorem w15_stage6 : skewCheck 3201 3280 25000 17 ⟨115,157,47,47,17,14,119⟩ = true :=
  skewCheck_of_vals stats_w15_stage6 rank_w15_stage6 other_w15_stage6 ug_w15_stage6 (by decide +kernel)

private theorem stats_w15_stage7 : triStatsFast 141 42 42 14 = (52635, 4244150, 1367450) := by decide +kernel
private theorem rank_w15_stage7_0 : triRankChunk 103 42 42 14 70 72 0 = 304605 := by decide +kernel
private theorem rank_w15_stage7_1 : triRankChunk 103 42 42 14 70 2 304605 = 1588351 := by decide +kernel
private theorem rank_w15_stage7_2 : triRankChunk 103 42 42 14 2 0 1588351 = 1588760 := by decide +kernel
private theorem rank_w15_stage7 : triRankFastB 103 141 42 42 14 = 1588760 := by
  apply triRankFastB_of_chunk
  rw [show 141 + 1 = 70 + 72 by decide, triRankChunk_add, Nat.zero_add, rank_w15_stage7_0]
  rw [show 72 = 70 + 2 by decide, triRankChunk_add, Nat.zero_add, rank_w15_stage7_1]
  exact rank_w15_stage7_2
private def cML_ug_w15_stage7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 285, 300, 315, 330, 344, 357, 369, 380, 390, 399, 407, 414, 420, 425, 429, 432, 434]
private def rIL_ug_w15_stage7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416]
private theorem cMF_ug_w15_stage7 : cFastB 42 42 14 183 42 42 = 435 := by decide +kernel
private theorem root_ug_w15_stage7 : Nat.sqrt 435 = 20 := by decide +kernel
private theorem cm_ug_w15_stage7 : buildCMid 42 42 14 183 (nmin (141 + 1) 42) 0 = cML_ug_w15_stage7 := by decide +kernel
private theorem rl_ug_w15_stage7 : buildRInf 12 435 200 1 = rIL_ug_w15_stage7 := by decide +kernel
private theorem ug_w15_stage7_0 : pluckerChunk 141 42 42 14 183 12 20 cML_ug_w15_stage7 rIL_ug_w15_stage7 435 26 199 0 0 = (203798, 3023866) := by decide +kernel
private theorem ug_w15_stage7_1 : pluckerChunk 141 42 42 14 183 12 20 cML_ug_w15_stage7 rIL_ug_w15_stage7 435 26 173 203798 3023866 = (1162812, 21794978) := by decide +kernel
private theorem ug_w15_stage7_2 : pluckerChunk 141 42 42 14 183 12 20 cML_ug_w15_stage7 rIL_ug_w15_stage7 435 26 147 1162812 21794978 = (2077178, 58140289) := by decide +kernel
private theorem ug_w15_stage7_3 : pluckerChunk 141 42 42 14 183 12 20 cML_ug_w15_stage7 rIL_ug_w15_stage7 435 26 121 2077178 58140289 = (2697499, 98805485) := by decide +kernel
private theorem ug_w15_stage7_4 : pluckerChunk 141 42 42 14 183 12 20 cML_ug_w15_stage7 rIL_ug_w15_stage7 435 26 95 2697499 98805485 = (3023760, 128500497) := by decide +kernel
private theorem ug_w15_stage7_5 : pluckerChunk 141 42 42 14 183 12 20 cML_ug_w15_stage7 rIL_ug_w15_stage7 435 26 69 3023760 128500497 = (3087356, 135765732) := by decide +kernel
private theorem ug_w15_stage7_6 : pluckerChunk 141 42 42 14 183 12 20 cML_ug_w15_stage7 rIL_ug_w15_stage7 435 26 43 3087356 135765732 = (3087356, 135765732) := by decide +kernel
private theorem ug_w15_stage7_7 : pluckerChunk 141 42 42 14 183 12 20 cML_ug_w15_stage7 rIL_ug_w15_stage7 435 26 17 3087356 135765732 = (3087356, 135765732) := by decide +kernel
private theorem ug_w15_stage7_8 : pluckerChunk 141 42 42 14 183 12 20 cML_ug_w15_stage7 rIL_ug_w15_stage7 435 17 0 3087356 135765732 = (3087356, 135765732) := by decide +kernel
private theorem ug_w15_stage7 : pluckerUGFast 141 42 42 14 183 12 = (3087356, 135765732) := by
  apply pluckerUGFast_of_chunk cMF_ug_w15_stage7 root_ug_w15_stage7 cm_ug_w15_stage7 rl_ug_w15_stage7
  rw [show 42 + 183 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage7_0]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage7_1]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage7_2]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage7_3]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage7_4]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage7_5]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage7_6]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage7_7]
  exact ug_w15_stage7_8
private def cML_other_w15_stage7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 285, 300, 315, 330, 344, 357, 369, 380, 390, 399, 407, 414, 420, 425, 429, 432, 434]
private def rIL_other_w15_stage7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414]
private theorem cMF_other_w15_stage7 : cFastB 42 42 14 183 42 42 = 435 := by decide +kernel
private theorem root_other_w15_stage7 : Nat.sqrt 435 = 20 := by decide +kernel
private theorem cm_other_w15_stage7 : buildCMid 42 42 14 183 (nmin (141 + 1) 42) 0 = cML_other_w15_stage7 := by decide +kernel
private theorem rl_other_w15_stage7 : buildRInf 14 435 200 1 = rIL_other_w15_stage7 := by decide +kernel
private theorem other_w15_stage7_0 : pluckerChunk 141 42 42 14 183 14 20 cML_other_w15_stage7 rIL_other_w15_stage7 435 26 199 0 0 = (200340, 3373320) := by decide +kernel
private theorem other_w15_stage7_1 : pluckerChunk 141 42 42 14 183 14 20 cML_other_w15_stage7 rIL_other_w15_stage7 435 26 173 200340 3373320 = (1140009, 23721865) := by decide +kernel
private theorem other_w15_stage7_2 : pluckerChunk 141 42 42 14 183 14 20 cML_other_w15_stage7 rIL_other_w15_stage7 435 26 147 1140009 23721865 = (2027532, 61119069) := by decide +kernel
private theorem other_w15_stage7_3 : pluckerChunk 141 42 42 14 183 14 20 cML_other_w15_stage7 rIL_other_w15_stage7 435 26 121 2027532 61119069 = (2620995, 101440649) := by decide +kernel
private theorem other_w15_stage7_4 : pluckerChunk 141 42 42 14 183 14 20 cML_other_w15_stage7 rIL_other_w15_stage7 435 26 95 2620995 101440649 = (2920403, 129395563) := by decide +kernel
private theorem other_w15_stage7_5 : pluckerChunk 141 42 42 14 183 14 20 cML_other_w15_stage7 rIL_other_w15_stage7 435 26 69 2920403 129395563 = (2967978, 134929557) := by decide +kernel
private theorem other_w15_stage7_6 : pluckerChunk 141 42 42 14 183 14 20 cML_other_w15_stage7 rIL_other_w15_stage7 435 26 43 2967978 134929557 = (2967978, 134929557) := by decide +kernel
private theorem other_w15_stage7_7 : pluckerChunk 141 42 42 14 183 14 20 cML_other_w15_stage7 rIL_other_w15_stage7 435 26 17 2967978 134929557 = (2967978, 134929557) := by decide +kernel
private theorem other_w15_stage7_8 : pluckerChunk 141 42 42 14 183 14 20 cML_other_w15_stage7 rIL_other_w15_stage7 435 17 0 2967978 134929557 = (2967978, 134929557) := by decide +kernel
private theorem other_w15_stage7 : pluckerUGFast 141 42 42 14 183 14 = (2967978, 134929557) := by
  apply pluckerUGFast_of_chunk cMF_other_w15_stage7 root_other_w15_stage7 cm_other_w15_stage7 rl_other_w15_stage7
  rw [show 42 + 183 = 26 + 199 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage7_0]
  rw [show 199 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage7_1]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage7_2]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage7_3]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage7_4]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage7_5]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage7_6]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage7_7]
  exact other_w15_stage7_8
theorem w15_stage7 : skewCheck 3201 3280 25000 14 ⟨103,141,42,42,14,12,116⟩ = true :=
  skewCheck_of_vals stats_w15_stage7 rank_w15_stage7 other_w15_stage7 ug_w15_stage7 (by decide +kernel)

private theorem stats_w15_stage8 : triStatsFast 123 36 36 12 = (34450, 2418000, 766766) := by decide +kernel
private theorem rank_w15_stage8_0 : triRankChunk 90 36 36 12 70 54 0 = 266080 := by decide +kernel
private theorem rank_w15_stage8_1 : triRankChunk 90 36 36 12 54 0 266080 = 914455 := by decide +kernel
private theorem rank_w15_stage8 : triRankFastB 90 123 36 36 12 = 914455 := by
  apply triRankFastB_of_chunk
  rw [show 123 + 1 = 70 + 54 by decide, triRankChunk_add, Nat.zero_add, rank_w15_stage8_0]
  exact rank_w15_stage8_1
private def cML_ug_w15_stage8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 247, 259, 270, 280, 289, 297, 304, 310, 315, 319, 322, 324]
private def rIL_ug_w15_stage8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308]
private theorem cMF_ug_w15_stage8 : cFastB 36 36 12 159 36 36 = 325 := by decide +kernel
private theorem root_ug_w15_stage8 : Nat.sqrt 325 = 18 := by decide +kernel
private theorem cm_ug_w15_stage8 : buildCMid 36 36 12 159 (nmin (123 + 1) 36) 0 = cML_ug_w15_stage8 := by decide +kernel
private theorem rl_ug_w15_stage8 : buildRInf 11 325 200 1 = rIL_ug_w15_stage8 := by decide +kernel
private theorem ug_w15_stage8_0 : pluckerChunk 123 36 36 12 159 11 18 cML_ug_w15_stage8 rIL_ug_w15_stage8 325 26 169 0 0 = (174405, 2414040) := by decide +kernel
private theorem ug_w15_stage8_1 : pluckerChunk 123 36 36 12 159 11 18 cML_ug_w15_stage8 rIL_ug_w15_stage8 325 26 143 174405 2414040 = (838079, 16248138) := by decide +kernel
private theorem ug_w15_stage8_2 : pluckerChunk 123 36 36 12 159 11 18 cML_ug_w15_stage8 rIL_ug_w15_stage8 325 26 117 838079 16248138 = (1357000, 39064113) := by decide +kernel
private theorem ug_w15_stage8_3 : pluckerChunk 123 36 36 12 159 11 18 cML_ug_w15_stage8 rIL_ug_w15_stage8 325 26 91 1357000 39064113 = (1656221, 59863580) := by decide +kernel
private theorem ug_w15_stage8_4 : pluckerChunk 123 36 36 12 159 11 18 cML_ug_w15_stage8 rIL_ug_w15_stage8 325 26 65 1656221 59863580 = (1742233, 67881615) := by decide +kernel
private theorem ug_w15_stage8_5 : pluckerChunk 123 36 36 12 159 11 18 cML_ug_w15_stage8 rIL_ug_w15_stage8 325 26 39 1742233 67881615 = (1742622, 67927031) := by decide +kernel
private theorem ug_w15_stage8_6 : pluckerChunk 123 36 36 12 159 11 18 cML_ug_w15_stage8 rIL_ug_w15_stage8 325 26 13 1742622 67927031 = (1742622, 67927031) := by decide +kernel
private theorem ug_w15_stage8_7 : pluckerChunk 123 36 36 12 159 11 18 cML_ug_w15_stage8 rIL_ug_w15_stage8 325 13 0 1742622 67927031 = (1742622, 67927031) := by decide +kernel
private theorem ug_w15_stage8 : pluckerUGFast 123 36 36 12 159 11 = (1742622, 67927031) := by
  apply pluckerUGFast_of_chunk cMF_ug_w15_stage8 root_ug_w15_stage8 cm_ug_w15_stage8 rl_ug_w15_stage8
  rw [show 36 + 159 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage8_0]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage8_1]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage8_2]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage8_3]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage8_4]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage8_5]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage8_6]
  exact ug_w15_stage8_7
private def cML_other_w15_stage8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 247, 259, 270, 280, 289, 297, 304, 310, 315, 319, 322, 324]
private def rIL_other_w15_stage8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318]
private theorem cMF_other_w15_stage8 : cFastB 36 36 12 159 36 36 = 325 := by decide +kernel
private theorem root_other_w15_stage8 : Nat.sqrt 325 = 18 := by decide +kernel
private theorem cm_other_w15_stage8 : buildCMid 36 36 12 159 (nmin (123 + 1) 36) 0 = cML_other_w15_stage8 := by decide +kernel
private theorem rl_other_w15_stage8 : buildRInf 12 325 200 1 = rIL_other_w15_stage8 := by decide +kernel
private theorem other_w15_stage8_0 : pluckerChunk 123 36 36 12 159 12 18 cML_other_w15_stage8 rIL_other_w15_stage8 325 26 169 0 0 = (172676, 2562832) := by decide +kernel
private theorem other_w15_stage8_1 : pluckerChunk 123 36 36 12 159 12 18 cML_other_w15_stage8 rIL_other_w15_stage8 325 26 143 172676 2562832 = (827967, 16927115) := by decide +kernel
private theorem other_w15_stage8_2 : pluckerChunk 123 36 36 12 159 12 18 cML_other_w15_stage8 rIL_other_w15_stage8 325 26 117 827967 16927115 = (1337008, 39903952) := by decide +kernel
private theorem other_w15_stage8_3 : pluckerChunk 123 36 36 12 159 12 18 cML_other_w15_stage8 rIL_other_w15_stage8 325 26 91 1337008 39903952 = (1626349, 60350521) := by decide +kernel
private theorem other_w15_stage8_4 : pluckerChunk 123 36 36 12 159 12 18 cML_other_w15_stage8 rIL_other_w15_stage8 325 26 65 1626349 60350521 = (1704065, 67670420) := by decide +kernel
private theorem other_w15_stage8_5 : pluckerChunk 123 36 36 12 159 12 18 cML_other_w15_stage8 rIL_other_w15_stage8 325 26 39 1704065 67670420 = (1704199, 67686307) := by decide +kernel
private theorem other_w15_stage8_6 : pluckerChunk 123 36 36 12 159 12 18 cML_other_w15_stage8 rIL_other_w15_stage8 325 26 13 1704199 67686307 = (1704199, 67686307) := by decide +kernel
private theorem other_w15_stage8_7 : pluckerChunk 123 36 36 12 159 12 18 cML_other_w15_stage8 rIL_other_w15_stage8 325 13 0 1704199 67686307 = (1704199, 67686307) := by decide +kernel
private theorem other_w15_stage8 : pluckerUGFast 123 36 36 12 159 12 = (1704199, 67686307) := by
  apply pluckerUGFast_of_chunk cMF_other_w15_stage8 root_other_w15_stage8 cm_other_w15_stage8 rl_other_w15_stage8
  rw [show 36 + 159 = 26 + 169 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage8_0]
  rw [show 169 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage8_1]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage8_2]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage8_3]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage8_4]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage8_5]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage8_6]
  exact other_w15_stage8_7
theorem w15_stage8 : skewCheck 3201 3280 25000 12 ⟨90,123,36,36,12,11,122⟩ = true :=
  skewCheck_of_vals stats_w15_stage8 rank_w15_stage8 other_w15_stage8 ug_w15_stage8 (by decide +kernel)

private theorem stats_w15_stage9 : triStatsFast 116 35 34 14 = (32753, 2175824, 726425) := by decide +kernel
private theorem rank_w15_stage9_0 : triRankChunk 85 35 34 14 70 47 0 = 290451 := by decide +kernel
private theorem rank_w15_stage9_1 : triRankChunk 85 35 34 14 47 0 290451 = 818027 := by decide +kernel
private theorem rank_w15_stage9 : triRankFastB 85 116 35 34 14 = 818027 := by
  apply triRankFastB_of_chunk
  rw [show 116 + 1 = 70 + 47 by decide, triRankChunk_add, Nat.zero_add, rank_w15_stage9_0]
  exact rank_w15_stage9_1
private def cML_ug_w15_stage9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 239, 252, 264, 275, 285, 294, 302, 309, 315, 320, 324, 327]
private def rIL_ug_w15_stage9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319]
private theorem cMF_ug_w15_stage9 : cFastB 35 34 14 151 34 35 = 329 := by decide +kernel
private theorem root_ug_w15_stage9 : Nat.sqrt 329 = 18 := by decide +kernel
private theorem cm_ug_w15_stage9 : buildCMid 35 34 14 151 (nmin (116 + 1) 34) 0 = cML_ug_w15_stage9 := by decide +kernel
private theorem rl_ug_w15_stage9 : buildRInf 10 329 200 1 = rIL_ug_w15_stage9 := by decide +kernel
private theorem ug_w15_stage9_0 : pluckerChunk 116 35 34 14 151 10 18 cML_ug_w15_stage9 rIL_ug_w15_stage9 329 26 160 0 0 = (164031, 2106705) := by decide +kernel
private theorem ug_w15_stage9_1 : pluckerChunk 116 35 34 14 151 10 18 cML_ug_w15_stage9 rIL_ug_w15_stage9 329 26 134 164031 2106705 = (796321, 14626375) := by decide +kernel
private theorem ug_w15_stage9_2 : pluckerChunk 116 35 34 14 151 10 18 cML_ug_w15_stage9 rIL_ug_w15_stage9 329 26 108 796321 14626375 = (1273122, 35145185) := by decide +kernel
private theorem ug_w15_stage9_3 : pluckerChunk 116 35 34 14 151 10 18 cML_ug_w15_stage9 rIL_ug_w15_stage9 329 26 82 1273122 35145185 = (1527519, 52534115) := by decide +kernel
private theorem ug_w15_stage9_4 : pluckerChunk 116 35 34 14 151 10 18 cML_ug_w15_stage9 rIL_ug_w15_stage9 329 26 56 1527519 52534115 = (1578883, 57200081) := by decide +kernel
private theorem ug_w15_stage9_5 : pluckerChunk 116 35 34 14 151 10 18 cML_ug_w15_stage9 rIL_ug_w15_stage9 329 26 30 1578883 57200081 = (1578883, 57200081) := by decide +kernel
private theorem ug_w15_stage9_6 : pluckerChunk 116 35 34 14 151 10 18 cML_ug_w15_stage9 rIL_ug_w15_stage9 329 26 4 1578883 57200081 = (1578883, 57200081) := by decide +kernel
private theorem ug_w15_stage9_7 : pluckerChunk 116 35 34 14 151 10 18 cML_ug_w15_stage9 rIL_ug_w15_stage9 329 4 0 1578883 57200081 = (1578883, 57200081) := by decide +kernel
private theorem ug_w15_stage9 : pluckerUGFast 116 35 34 14 151 10 = (1578883, 57200081) := by
  apply pluckerUGFast_of_chunk cMF_ug_w15_stage9 root_ug_w15_stage9 cm_ug_w15_stage9 rl_ug_w15_stage9
  rw [show 35 + 151 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage9_0]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage9_1]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage9_2]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage9_3]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage9_4]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage9_5]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage9_6]
  exact ug_w15_stage9_7
private def cML_other_w15_stage9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 239, 252, 264, 275, 285, 294, 302, 309, 315, 320, 324, 327]
private def rIL_other_w15_stage9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310]
private theorem cMF_other_w15_stage9 : cFastB 35 34 14 151 34 35 = 329 := by decide +kernel
private theorem root_other_w15_stage9 : Nat.sqrt 329 = 18 := by decide +kernel
private theorem cm_other_w15_stage9 : buildCMid 35 34 14 151 (nmin (116 + 1) 34) 0 = cML_other_w15_stage9 := by decide +kernel
private theorem rl_other_w15_stage9 : buildRInf 14 329 200 1 = rIL_other_w15_stage9 := by decide +kernel
private theorem other_w15_stage9_0 : pluckerChunk 116 35 34 14 151 14 18 cML_other_w15_stage9 rIL_other_w15_stage9 329 26 160 0 0 = (157115, 2646545) := by decide +kernel
private theorem other_w15_stage9_1 : pluckerChunk 116 35 34 14 151 14 18 cML_other_w15_stage9 rIL_other_w15_stage9 329 26 134 157115 2646545 = (755171, 17063109) := by decide +kernel
private theorem other_w15_stage9_2 : pluckerChunk 116 35 34 14 151 14 18 cML_other_w15_stage9 rIL_other_w15_stage9 329 26 108 755171 17063109 = (1192400, 37897013) := by decide +kernel
private theorem other_w15_stage9_3 : pluckerChunk 116 35 34 14 151 14 18 cML_other_w15_stage9 rIL_other_w15_stage9 329 26 82 1192400 37897013 = (1407226, 53543335) := by decide +kernel
private theorem other_w15_stage9_4 : pluckerChunk 116 35 34 14 151 14 18 cML_other_w15_stage9 rIL_other_w15_stage9 329 26 56 1407226 53543335 = (1435650, 56234994) := by decide +kernel
private theorem other_w15_stage9_5 : pluckerChunk 116 35 34 14 151 14 18 cML_other_w15_stage9 rIL_other_w15_stage9 329 26 30 1435650 56234994 = (1435650, 56234994) := by decide +kernel
private theorem other_w15_stage9_6 : pluckerChunk 116 35 34 14 151 14 18 cML_other_w15_stage9 rIL_other_w15_stage9 329 26 4 1435650 56234994 = (1435650, 56234994) := by decide +kernel
private theorem other_w15_stage9_7 : pluckerChunk 116 35 34 14 151 14 18 cML_other_w15_stage9 rIL_other_w15_stage9 329 4 0 1435650 56234994 = (1435650, 56234994) := by decide +kernel
private theorem other_w15_stage9 : pluckerUGFast 116 35 34 14 151 14 = (1435650, 56234994) := by
  apply pluckerUGFast_of_chunk cMF_other_w15_stage9 root_other_w15_stage9 cm_other_w15_stage9 rl_other_w15_stage9
  rw [show 35 + 151 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage9_0]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage9_1]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage9_2]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage9_3]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage9_4]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage9_5]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage9_6]
  exact other_w15_stage9_7
theorem w15_stage9 : skewCheck 3201 3280 25000 14 ⟨85,116,35,34,14,10,119⟩ = true :=
  skewCheck_of_vals stats_w15_stage9 rank_w15_stage9 other_w15_stage9 ug_w15_stage9 (by decide +kernel)

private theorem stats_w15_stage10 : triStatsFast 90 27 27 12 = (16120, 830544, 278798) := by decide +kernel
private theorem rank_w15_stage10_0 : triRankChunk 66 27 27 12 70 21 0 = 230948 := by decide +kernel
private theorem rank_w15_stage10_1 : triRankChunk 66 27 27 12 21 0 230948 = 313894 := by decide +kernel
private theorem rank_w15_stage10 : triRankFastB 66 90 27 27 12 = 313894 := by
  apply triRankFastB_of_chunk
  rw [show 90 + 1 = 70 + 21 by decide, triRankChunk_add, Nat.zero_add, rank_w15_stage10_0]
  exact rank_w15_stage10_1
private def cML_ug_w15_stage10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 142, 153, 163, 172, 180, 187, 193, 198, 202, 205, 207]
private def rIL_ug_w15_stage10 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195]
private theorem cMF_ug_w15_stage10 : cFastB 27 27 12 117 27 27 = 208 := by decide +kernel
private theorem root_ug_w15_stage10 : Nat.sqrt 208 = 14 := by decide +kernel
private theorem cm_ug_w15_stage10 : buildCMid 27 27 12 117 (nmin (90 + 1) 27) 0 = cML_ug_w15_stage10 := by decide +kernel
private theorem rl_ug_w15_stage10 : buildRInf 5 208 200 1 = rIL_ug_w15_stage10 := by decide +kernel
private theorem ug_w15_stage10_0 : pluckerChunk 90 27 27 12 117 5 14 cML_ug_w15_stage10 rIL_ug_w15_stage10 208 26 118 0 0 = (127722, 1002840) := by decide +kernel
private theorem ug_w15_stage10_1 : pluckerChunk 90 27 27 12 117 5 14 cML_ug_w15_stage10 rIL_ug_w15_stage10 208 26 92 127722 1002840 = (442980, 6781279) := by decide +kernel
private theorem ug_w15_stage10_2 : pluckerChunk 90 27 27 12 117 5 14 cML_ug_w15_stage10 rIL_ug_w15_stage10 208 26 66 442980 6781279 = (620534, 14428633) := by decide +kernel
private theorem ug_w15_stage10_3 : pluckerChunk 90 27 27 12 117 5 14 cML_ug_w15_stage10 rIL_ug_w15_stage10 208 26 40 620534 14428633 = (664260, 17291885) := by decide +kernel
private theorem ug_w15_stage10_4 : pluckerChunk 90 27 27 12 117 5 14 cML_ug_w15_stage10 rIL_ug_w15_stage10 208 26 14 664260 17291885 = (664273, 17293031) := by decide +kernel
private theorem ug_w15_stage10_5 : pluckerChunk 90 27 27 12 117 5 14 cML_ug_w15_stage10 rIL_ug_w15_stage10 208 14 0 664273 17293031 = (664273, 17293031) := by decide +kernel
private theorem ug_w15_stage10 : pluckerUGFast 90 27 27 12 117 5 = (664273, 17293031) := by
  apply pluckerUGFast_of_chunk cMF_ug_w15_stage10 root_ug_w15_stage10 cm_ug_w15_stage10 rl_ug_w15_stage10
  rw [show 27 + 117 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage10_0]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage10_1]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage10_2]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage10_3]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage10_4]
  exact ug_w15_stage10_5
private def cML_other_w15_stage10 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 142, 153, 163, 172, 180, 187, 193, 198, 202, 205, 207]
private def rIL_other_w15_stage10 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207]
private theorem cMF_other_w15_stage10 : cFastB 27 27 12 117 27 27 = 208 := by decide +kernel
private theorem root_other_w15_stage10 : Nat.sqrt 208 = 14 := by decide +kernel
private theorem cm_other_w15_stage10 : buildCMid 27 27 12 117 (nmin (90 + 1) 27) 0 = cML_other_w15_stage10 := by decide +kernel
private theorem rl_other_w15_stage10 : buildRInf 12 208 200 1 = rIL_other_w15_stage10 := by decide +kernel
private theorem other_w15_stage10_0 : pluckerChunk 90 27 27 12 117 12 14 cML_other_w15_stage10 rIL_other_w15_stage10 208 26 118 0 0 = (115619, 1717603) := by decide +kernel
private theorem other_w15_stage10_1 : pluckerChunk 90 27 27 12 117 12 14 cML_other_w15_stage10 rIL_other_w15_stage10 208 26 92 115619 1717603 = (385971, 8878142) := by decide +kernel
private theorem other_w15_stage10_2 : pluckerChunk 90 27 27 12 117 12 14 cML_other_w15_stage10 rIL_other_w15_stage10 208 26 66 385971 8878142 = (516569, 15593005) := by decide +kernel
private theorem other_w15_stage10_3 : pluckerChunk 90 27 27 12 117 12 14 cML_other_w15_stage10 rIL_other_w15_stage10 208 26 40 516569 15593005 = (531141, 16646422) := by decide +kernel
private theorem other_w15_stage10_4 : pluckerChunk 90 27 27 12 117 12 14 cML_other_w15_stage10 rIL_other_w15_stage10 208 26 14 531141 16646422 = (531141, 16646422) := by decide +kernel
private theorem other_w15_stage10_5 : pluckerChunk 90 27 27 12 117 12 14 cML_other_w15_stage10 rIL_other_w15_stage10 208 14 0 531141 16646422 = (531141, 16646422) := by decide +kernel
private theorem other_w15_stage10 : pluckerUGFast 90 27 27 12 117 12 = (531141, 16646422) := by
  apply pluckerUGFast_of_chunk cMF_other_w15_stage10 root_other_w15_stage10 cm_other_w15_stage10 rl_other_w15_stage10
  rw [show 27 + 117 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage10_0]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage10_1]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage10_2]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage10_3]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage10_4]
  exact other_w15_stage10_5
theorem w15_stage10 : skewCheck 3201 3280 25000 12 ⟨66,90,27,27,12,5,107⟩ = true :=
  skewCheck_of_vals stats_w15_stage10 rank_w15_stage10 other_w15_stage10 ug_w15_stage10 (by decide +kernel)

private theorem stats_w15_stage11 : triStatsFast 83 24 24 10 = (11880, 561935, 181390) := by decide +kernel
private theorem rank_w15_stage11_0 : triRankChunk 61 24 24 10 70 14 0 = 187824 := by decide +kernel
private theorem rank_w15_stage11_1 : triRankChunk 61 24 24 10 14 0 187824 = 216039 := by decide +kernel
private theorem rank_w15_stage11 : triRankFastB 61 83 24 24 10 = 216039 := by
  apply triRankFastB_of_chunk
  rw [show 83 + 1 = 70 + 14 by decide, triRankChunk_add, Nat.zero_add, rank_w15_stage11_0]
  exact rank_w15_stage11_1
private def cML_ug_w15_stage11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_ug_w15_stage11 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152]
private theorem cMF_ug_w15_stage11 : cFastB 24 24 10 107 24 24 = 165 := by decide +kernel
private theorem root_ug_w15_stage11 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem cm_ug_w15_stage11 : buildCMid 24 24 10 107 (nmin (83 + 1) 24) 0 = cML_ug_w15_stage11 := by decide +kernel
private theorem rl_ug_w15_stage11 : buildRInf 4 165 200 1 = rIL_ug_w15_stage11 := by decide +kernel
private theorem ug_w15_stage11_0 : pluckerChunk 83 24 24 10 107 4 12 cML_ug_w15_stage11 rIL_ug_w15_stage11 165 26 105 0 0 = (115723, 802822) := by decide +kernel
private theorem ug_w15_stage11_1 : pluckerChunk 83 24 24 10 107 4 12 cML_ug_w15_stage11 rIL_ug_w15_stage11 165 26 79 115723 802822 = (336608, 5121620) := by decide +kernel
private theorem ug_w15_stage11_2 : pluckerChunk 83 24 24 10 107 4 12 cML_ug_w15_stage11 rIL_ug_w15_stage11 165 26 53 336608 5121620 = (446679, 9993123) := by decide +kernel
private theorem ug_w15_stage11_3 : pluckerChunk 83 24 24 10 107 4 12 cML_ug_w15_stage11 rIL_ug_w15_stage11 165 26 27 446679 9993123 = (461774, 10974124) := by decide +kernel
private theorem ug_w15_stage11_4 : pluckerChunk 83 24 24 10 107 4 12 cML_ug_w15_stage11 rIL_ug_w15_stage11 165 26 1 461774 10974124 = (461774, 10974124) := by decide +kernel
private theorem ug_w15_stage11_5 : pluckerChunk 83 24 24 10 107 4 12 cML_ug_w15_stage11 rIL_ug_w15_stage11 165 1 0 461774 10974124 = (461774, 10974124) := by decide +kernel
private theorem ug_w15_stage11 : pluckerUGFast 83 24 24 10 107 4 = (461774, 10974124) := by
  apply pluckerUGFast_of_chunk cMF_ug_w15_stage11 root_ug_w15_stage11 cm_ug_w15_stage11 rl_ug_w15_stage11
  rw [show 24 + 107 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage11_0]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage11_1]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage11_2]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage11_3]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, ug_w15_stage11_4]
  exact ug_w15_stage11_5
private def cML_other_w15_stage11 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_other_w15_stage11 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163]
private theorem cMF_other_w15_stage11 : cFastB 24 24 10 107 24 24 = 165 := by decide +kernel
private theorem root_other_w15_stage11 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem cm_other_w15_stage11 : buildCMid 24 24 10 107 (nmin (83 + 1) 24) 0 = cML_other_w15_stage11 := by decide +kernel
private theorem rl_other_w15_stage11 : buildRInf 11 165 200 1 = rIL_other_w15_stage11 := by decide +kernel
private theorem other_w15_stage11_0 : pluckerChunk 83 24 24 10 107 11 12 cML_other_w15_stage11 rIL_other_w15_stage11 165 26 105 0 0 = (103736, 1449203) := by decide +kernel
private theorem other_w15_stage11_1 : pluckerChunk 83 24 24 10 107 11 12 cML_other_w15_stage11 rIL_other_w15_stage11 165 26 79 103736 1449203 = (287832, 6596462) := by decide +kernel
private theorem other_w15_stage11_2 : pluckerChunk 83 24 24 10 107 11 12 cML_other_w15_stage11 rIL_other_w15_stage11 165 26 53 287832 6596462 = (360466, 10390803) := by decide +kernel
private theorem other_w15_stage11_3 : pluckerChunk 83 24 24 10 107 11 12 cML_other_w15_stage11 rIL_other_w15_stage11 165 26 27 360466 10390803 = (362671, 10550991) := by decide +kernel
private theorem other_w15_stage11_4 : pluckerChunk 83 24 24 10 107 11 12 cML_other_w15_stage11 rIL_other_w15_stage11 165 26 1 362671 10550991 = (362671, 10550991) := by decide +kernel
private theorem other_w15_stage11_5 : pluckerChunk 83 24 24 10 107 11 12 cML_other_w15_stage11 rIL_other_w15_stage11 165 1 0 362671 10550991 = (362671, 10550991) := by decide +kernel
private theorem other_w15_stage11 : pluckerUGFast 83 24 24 10 107 11 = (362671, 10550991) := by
  apply pluckerUGFast_of_chunk cMF_other_w15_stage11 root_other_w15_stage11 cm_other_w15_stage11 rl_other_w15_stage11
  rw [show 24 + 107 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage11_0]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage11_1]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage11_2]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage11_3]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, other_w15_stage11_4]
  exact other_w15_stage11_5
theorem w15_stage11 : skewCheck 3201 3280 25000 11 ⟨61,83,24,24,10,4,114⟩ = true :=
  skewCheck_of_vals stats_w15_stage11 rank_w15_stage11 other_w15_stage11 ug_w15_stage11 (by decide +kernel)

theorem w15_window_dimensions : windowCheck win704015 = true :=
  windowCheck_of_rows (W := win704015) (by decide) (by decide) (by decide) r0 r0 r0 r0 r0 r0 r6 r7 r8 r9 r10 r10

#print axioms w15_window_dimensions

end Koala7000.MiddleBanks
