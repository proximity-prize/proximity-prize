import ProximityPrize.SubmissionLower.MiddleBanks7000Core
import ProximityPrize.SubmissionLower.Grades7044B5

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 58000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks

private def cML_m285_387_127_127_59_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1890, 1950, 2010, 2070, 2130, 2190, 2250, 2310, 2370, 2429, 2487, 2544, 2600, 2655, 2709, 2762, 2814, 2865, 2915, 2964, 3012, 3059, 3105, 3150, 3194, 3237, 3279, 3320, 3360, 3399, 3437, 3474, 3510, 3545, 3579, 3612, 3644, 3675, 3705, 3734, 3762, 3789, 3815, 3840, 3864, 3887, 3909, 3930, 3950, 3969, 3987, 4004, 4020, 4035, 4049, 4062, 4074, 4085, 4095, 4104, 4112, 4119, 4125, 4130, 4134, 4137, 4139]
private def rIL_m285_387_127_127_59_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797, 1840, 1883, 1927, 1971, 2016, 2061, 2107, 2153, 2200, 2247, 2295, 2343, 2392, 2441, 2491, 2541, 2592, 2643, 2695, 2747, 2800, 2853, 2907, 2961, 3016, 3071, 3127, 3183, 3240, 3297, 3355, 3413, 3472, 3531, 3591, 3651, 3712, 3773, 3835, 3897, 3960, 4023, 4087]
private theorem hMF_m285_387_127_127_59_2 : cFastB 127 127 59 514 127 127 = 4140 := by decide +kernel
private theorem hsB_m285_387_127_127_59_2 : Nat.sqrt 4140 = 64 := by decide +kernel
private theorem hML_m285_387_127_127_59_2 : buildCMid 127 127 59 514 (nmin (387 + 1) 127) 0 = cML_m285_387_127_127_59_2 := by decide +kernel
private theorem hRL_m285_387_127_127_59_2 : buildRInf 2 4140 200 1 = rIL_m285_387_127_127_59_2 := by decide +kernel
theorem hTS_m285_387_127_127_59_2 : triStatsFast 387 127 127 59 = (1343430, 301165680, 110376380) := by decide +kernel
private theorem hTR_m285_387_127_127_59_2_0 : triRankChunk 285 127 127 59 50 338 0 = 467608 := by decide +kernel
private theorem hTR_m285_387_127_127_59_2_1 : triRankChunk 285 127 127 59 50 288 467608 = 3325733 := by decide +kernel
private theorem hTR_m285_387_127_127_59_2_2 : triRankChunk 285 127 127 59 50 238 3325733 = 11224483 := by decide +kernel
private theorem hTR_m285_387_127_127_59_2_3 : triRankChunk 285 127 127 59 50 188 11224483 = 26828369 := by decide +kernel
private theorem hTR_m285_387_127_127_59_2_4 : triRankChunk 285 127 127 59 50 138 26828369 = 52199454 := by decide +kernel
private theorem hTR_m285_387_127_127_59_2_5 : triRankChunk 285 127 127 59 50 88 52199454 = 85908204 := by decide +kernel
private theorem hTR_m285_387_127_127_59_2_6 : triRankChunk 285 127 127 59 50 38 85908204 = 108082194 := by decide +kernel
private theorem hTR_m285_387_127_127_59_2_7 : triRankChunk 285 127 127 59 38 0 108082194 = 110623824 := by decide +kernel
theorem hTR_m285_387_127_127_59_2 : triRankFastB 285 387 127 127 59 = 110623824 := by
  apply triRankFastB_of_chunk
  rw [show 387 + 1 = 50 + 338 by decide, triRankChunk_add, Nat.zero_add, hTR_m285_387_127_127_59_2_0]
  rw [show 338 = 50 + 288 by decide, triRankChunk_add, Nat.zero_add, hTR_m285_387_127_127_59_2_1]
  rw [show 288 = 50 + 238 by decide, triRankChunk_add, Nat.zero_add, hTR_m285_387_127_127_59_2_2]
  rw [show 238 = 50 + 188 by decide, triRankChunk_add, Nat.zero_add, hTR_m285_387_127_127_59_2_3]
  rw [show 188 = 50 + 138 by decide, triRankChunk_add, Nat.zero_add, hTR_m285_387_127_127_59_2_4]
  rw [show 138 = 50 + 88 by decide, triRankChunk_add, Nat.zero_add, hTR_m285_387_127_127_59_2_5]
  rw [show 88 = 50 + 38 by decide, triRankChunk_add, Nat.zero_add, hTR_m285_387_127_127_59_2_6]
  exact hTR_m285_387_127_127_59_2_7
private theorem hPK_m285_387_127_127_59_2_0 : pluckerChunk 387 127 127 59 514 2 64 cML_m285_387_127_127_59_2 rIL_m285_387_127_127_59_2 4140 28 613 0 0 = (796260, 3971456) := by decide +kernel
private theorem hPK_m285_387_127_127_59_2_1 : pluckerChunk 387 127 127 59 514 2 64 cML_m285_387_127_127_59_2 rIL_m285_387_127_127_59_2 4140 28 585 796260 3971456 = (5702357, 41843055) := by decide +kernel
private theorem hPK_m285_387_127_127_59_2_2 : pluckerChunk 387 127 127 59 514 2 64 cML_m285_387_127_127_59_2 rIL_m285_387_127_127_59_2 4140 28 557 5702357 41843055 = (18085179, 175687066) := by decide +kernel
private theorem hPK_m285_387_127_127_59_2_3 : pluckerChunk 387 127 127 59 514 2 64 cML_m285_387_127_127_59_2 rIL_m285_387_127_127_59_2 4140 28 529 18085179 175687066 = (40748179, 493653171) := by decide +kernel
private theorem hPK_m285_387_127_127_59_2_4 : pluckerChunk 387 127 127 59 514 2 64 cML_m285_387_127_127_59_2 rIL_m285_387_127_127_59_2 4140 28 501 40748179 493653171 = (74328906, 1103084696) := by decide +kernel
private theorem hPK_m285_387_127_127_59_2_5 : pluckerChunk 387 127 127 59 514 2 64 cML_m285_387_127_127_59_2 rIL_m285_387_127_127_59_2 4140 28 473 74328906 1103084696 = (108572154, 2112008428) := by decide +kernel
private theorem hPK_m285_387_127_127_59_2_6 : pluckerChunk 387 127 127 59 514 2 64 cML_m285_387_127_127_59_2 rIL_m285_387_127_127_59_2 4140 28 445 108572154 2112008428 = (140765974, 3616391423) := by decide +kernel
private theorem hPK_m285_387_127_127_59_2_7 : pluckerChunk 387 127 127 59 514 2 64 cML_m285_387_127_127_59_2 rIL_m285_387_127_127_59_2 4140 28 417 140765974 3616391423 = (170288621, 5663531483) := by decide +kernel
private theorem hPK_m285_387_127_127_59_2_8 : pluckerChunk 387 127 127 59 514 2 64 cML_m285_387_127_127_59_2 rIL_m285_387_127_127_59_2 4140 28 389 170288621 5663531483 = (196716862, 8194786750) := by decide +kernel
private theorem hPK_m285_387_127_127_59_2_9 : pluckerChunk 387 127 127 59 514 2 64 cML_m285_387_127_127_59_2 rIL_m285_387_127_127_59_2 4140 28 361 196716862 8194786750 = (219908394, 11060726414) := by decide +kernel
private theorem hPK_m285_387_127_127_59_2_10 : pluckerChunk 387 127 127 59 514 2 64 cML_m285_387_127_127_59_2 rIL_m285_387_127_127_59_2 4140 28 333 219908394 11060726414 = (239854166, 14081261470) := by decide +kernel
private theorem hPK_m285_387_127_127_59_2_11 : pluckerChunk 387 127 127 59 514 2 64 cML_m285_387_127_127_59_2 rIL_m285_387_127_127_59_2 4140 28 305 239854166 14081261470 = (256554178, 17074629358) := by decide +kernel
private theorem hPK_m285_387_127_127_59_2_12 : pluckerChunk 387 127 127 59 514 2 64 cML_m285_387_127_127_59_2 rIL_m285_387_127_127_59_2 4140 28 277 256554178 17074629358 = (270008430, 19859067518) := by decide +kernel
private theorem hPK_m285_387_127_127_59_2_13 : pluckerChunk 387 127 127 59 514 2 64 cML_m285_387_127_127_59_2 rIL_m285_387_127_127_59_2 4140 28 249 270008430 19859067518 = (280217057, 22252847140) := by decide +kernel
private theorem hPK_m285_387_127_127_59_2_14 : pluckerChunk 387 127 127 59 514 2 64 cML_m285_387_127_127_59_2 rIL_m285_387_127_127_59_2 4140 28 221 280217057 22252847140 = (287227067, 24087269599) := by decide +kernel
private theorem hPK_m285_387_127_127_59_2_15 : pluckerChunk 387 127 127 59 514 2 64 cML_m285_387_127_127_59_2 rIL_m285_387_127_127_59_2 4140 28 193 287227067 24087269599 = (291323341, 25269922350) := by decide +kernel
private theorem hPK_m285_387_127_127_59_2_16 : pluckerChunk 387 127 127 59 514 2 64 cML_m285_387_127_127_59_2 rIL_m285_387_127_127_59_2 4140 28 165 291323341 25269922350 = (293098583, 25831473439) := by decide +kernel
private theorem hPK_m285_387_127_127_59_2_17 : pluckerChunk 387 127 127 59 514 2 64 cML_m285_387_127_127_59_2 rIL_m285_387_127_127_59_2 4140 28 137 293098583 25831473439 = (293452825, 25953734386) := by decide +kernel
private theorem hPK_m285_387_127_127_59_2_18 : pluckerChunk 387 127 127 59 514 2 64 cML_m285_387_127_127_59_2 rIL_m285_387_127_127_59_2 4140 28 109 293452825 25953734386 = (293453991, 25954174778) := by decide +kernel
private theorem hPK_m285_387_127_127_59_2_19 : pluckerChunk 387 127 127 59 514 2 64 cML_m285_387_127_127_59_2 rIL_m285_387_127_127_59_2 4140 28 81 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem hPK_m285_387_127_127_59_2_20 : pluckerChunk 387 127 127 59 514 2 64 cML_m285_387_127_127_59_2 rIL_m285_387_127_127_59_2 4140 28 53 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem hPK_m285_387_127_127_59_2_21 : pluckerChunk 387 127 127 59 514 2 64 cML_m285_387_127_127_59_2 rIL_m285_387_127_127_59_2 4140 28 25 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
private theorem hPK_m285_387_127_127_59_2_22 : pluckerChunk 387 127 127 59 514 2 64 cML_m285_387_127_127_59_2 rIL_m285_387_127_127_59_2 4140 25 0 293453991 25954174778 = (293453991, 25954174778) := by decide +kernel
theorem hPK_m285_387_127_127_59_2 : pluckerUGFast 387 127 127 59 514 2 = (293453991, 25954174778) := by
  apply pluckerUGFast_of_chunk hMF_m285_387_127_127_59_2 hsB_m285_387_127_127_59_2 hML_m285_387_127_127_59_2 hRL_m285_387_127_127_59_2
  rw [show 127 + 514 = 28 + 613 by decide, pluckerChunk_add, Nat.zero_add, hPK_m285_387_127_127_59_2_0]
  rw [show 613 = 28 + 585 by decide, pluckerChunk_add, Nat.zero_add, hPK_m285_387_127_127_59_2_1]
  rw [show 585 = 28 + 557 by decide, pluckerChunk_add, Nat.zero_add, hPK_m285_387_127_127_59_2_2]
  rw [show 557 = 28 + 529 by decide, pluckerChunk_add, Nat.zero_add, hPK_m285_387_127_127_59_2_3]
  rw [show 529 = 28 + 501 by decide, pluckerChunk_add, Nat.zero_add, hPK_m285_387_127_127_59_2_4]
  rw [show 501 = 28 + 473 by decide, pluckerChunk_add, Nat.zero_add, hPK_m285_387_127_127_59_2_5]
  rw [show 473 = 28 + 445 by decide, pluckerChunk_add, Nat.zero_add, hPK_m285_387_127_127_59_2_6]
  rw [show 445 = 28 + 417 by decide, pluckerChunk_add, Nat.zero_add, hPK_m285_387_127_127_59_2_7]
  rw [show 417 = 28 + 389 by decide, pluckerChunk_add, Nat.zero_add, hPK_m285_387_127_127_59_2_8]
  rw [show 389 = 28 + 361 by decide, pluckerChunk_add, Nat.zero_add, hPK_m285_387_127_127_59_2_9]
  rw [show 361 = 28 + 333 by decide, pluckerChunk_add, Nat.zero_add, hPK_m285_387_127_127_59_2_10]
  rw [show 333 = 28 + 305 by decide, pluckerChunk_add, Nat.zero_add, hPK_m285_387_127_127_59_2_11]
  rw [show 305 = 28 + 277 by decide, pluckerChunk_add, Nat.zero_add, hPK_m285_387_127_127_59_2_12]
  rw [show 277 = 28 + 249 by decide, pluckerChunk_add, Nat.zero_add, hPK_m285_387_127_127_59_2_13]
  rw [show 249 = 28 + 221 by decide, pluckerChunk_add, Nat.zero_add, hPK_m285_387_127_127_59_2_14]
  rw [show 221 = 28 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_m285_387_127_127_59_2_15]
  rw [show 193 = 28 + 165 by decide, pluckerChunk_add, Nat.zero_add, hPK_m285_387_127_127_59_2_16]
  rw [show 165 = 28 + 137 by decide, pluckerChunk_add, Nat.zero_add, hPK_m285_387_127_127_59_2_17]
  rw [show 137 = 28 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_m285_387_127_127_59_2_18]
  rw [show 109 = 28 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_m285_387_127_127_59_2_19]
  rw [show 81 = 28 + 53 by decide, pluckerChunk_add, Nat.zero_add, hPK_m285_387_127_127_59_2_20]
  rw [show 53 = 28 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_m285_387_127_127_59_2_21]
  exact hPK_m285_387_127_127_59_2_22

private def cML_m173_235_76_76_36_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 814, 851, 887, 922, 956, 989, 1021, 1052, 1082, 1111, 1139, 1166, 1192, 1217, 1241, 1264, 1286, 1307, 1327, 1346, 1364, 1381, 1397, 1412, 1426, 1439, 1451, 1462, 1472, 1481, 1489, 1496, 1502, 1507, 1511, 1514, 1516]
private def rIL_m173_235_76_76_36_7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296, 316, 336, 357, 378, 400, 422, 445, 468, 492, 516, 541, 566, 592, 618, 645, 672, 700, 728, 757, 786, 816, 846, 877, 908, 940, 972, 1005, 1038, 1072, 1106, 1141, 1176, 1212, 1248, 1285, 1322, 1360, 1398, 1437, 1476, 1516]
private theorem hMF_m173_235_76_76_36_7 : cFastB 76 76 36 311 76 76 = 1517 := by decide +kernel
private theorem hsB_m173_235_76_76_36_7 : Nat.sqrt 1517 = 38 := by decide +kernel
private theorem hML_m173_235_76_76_36_7 : buildCMid 76 76 36 311 (nmin (235 + 1) 76) 0 = cML_m173_235_76_76_36_7 := by decide +kernel
private theorem hRL_m173_235_76_76_36_7 : buildRInf 7 1517 200 1 = rIL_m173_235_76_76_36_7 := by decide +kernel
theorem hTS_m173_235_76_76_36_7 : triStatsFast 235 76 76 36 = (300366, 40807300, 14764850) := by decide +kernel
private theorem hTR_m173_235_76_76_36_7_0 : triRankChunk 173 76 76 36 80 156 0 = 1009360 := by decide +kernel
private theorem hTR_m173_235_76_76_36_7_1 : triRankChunk 173 76 76 36 80 76 1009360 = 8169967 := by decide +kernel
private theorem hTR_m173_235_76_76_36_7_2 : triRankChunk 173 76 76 36 76 0 8169967 = 15078385 := by decide +kernel
theorem hTR_m173_235_76_76_36_7 : triRankFastB 173 235 76 76 36 = 15078385 := by
  apply triRankFastB_of_chunk
  rw [show 235 + 1 = 80 + 156 by decide, triRankChunk_add, Nat.zero_add, hTR_m173_235_76_76_36_7_0]
  rw [show 156 = 80 + 76 by decide, triRankChunk_add, Nat.zero_add, hTR_m173_235_76_76_36_7_1]
  exact hTR_m173_235_76_76_36_7_2
private theorem hPK_m173_235_76_76_36_7_0 : pluckerChunk 235 76 76 36 311 7 38 cML_m173_235_76_76_36_7 rIL_m173_235_76_76_36_7 1517 40 347 0 0 = (1252251, 13780233) := by decide +kernel
private theorem hPK_m173_235_76_76_36_7_1 : pluckerChunk 235 76 76 36 311 7 38 cML_m173_235_76_76_36_7 rIL_m173_235_76_76_36_7 1517 40 307 1252251 13780233 = (8619541, 125041943) := by decide +kernel
private theorem hPK_m173_235_76_76_36_7_2 : pluckerChunk 235 76 76 36 311 7 38 cML_m173_235_76_76_36_7 rIL_m173_235_76_76_36_7 1517 40 267 8619541 125041943 = (18660341, 447982729) := by decide +kernel
private theorem hPK_m173_235_76_76_36_7_3 : pluckerChunk 235 76 76 36 311 7 38 cML_m173_235_76_76_36_7 rIL_m173_235_76_76_36_7 1517 40 227 18660341 447982729 = (26463537, 980854212) := by decide +kernel
private theorem hPK_m173_235_76_76_36_7_4 : pluckerChunk 235 76 76 36 311 7 38 cML_m173_235_76_76_36_7 rIL_m173_235_76_76_36_7 1517 40 187 26463537 980854212 = (31840797, 1560263832) := by decide +kernel
private theorem hPK_m173_235_76_76_36_7_5 : pluckerChunk 235 76 76 36 311 7 38 cML_m173_235_76_76_36_7 rIL_m173_235_76_76_36_7 1517 40 147 31840797 1560263832 = (34792138, 1992396349) := by decide +kernel
private theorem hPK_m173_235_76_76_36_7_6 : pluckerChunk 235 76 76 36 311 7 38 cML_m173_235_76_76_36_7 rIL_m173_235_76_76_36_7 1517 40 107 34792138 1992396349 = (35607508, 2141233125) := by decide +kernel
private theorem hPK_m173_235_76_76_36_7_7 : pluckerChunk 235 76 76 36 311 7 38 cML_m173_235_76_76_36_7 rIL_m173_235_76_76_36_7 1517 40 67 35607508 2141233125 = (35621578, 2144289382) := by decide +kernel
private theorem hPK_m173_235_76_76_36_7_8 : pluckerChunk 235 76 76 36 311 7 38 cML_m173_235_76_76_36_7 rIL_m173_235_76_76_36_7 1517 40 27 35621578 2144289382 = (35621578, 2144289382) := by decide +kernel
private theorem hPK_m173_235_76_76_36_7_9 : pluckerChunk 235 76 76 36 311 7 38 cML_m173_235_76_76_36_7 rIL_m173_235_76_76_36_7 1517 27 0 35621578 2144289382 = (35621578, 2144289382) := by decide +kernel
theorem hPK_m173_235_76_76_36_7 : pluckerUGFast 235 76 76 36 311 7 = (35621578, 2144289382) := by
  apply pluckerUGFast_of_chunk hMF_m173_235_76_76_36_7 hsB_m173_235_76_76_36_7 hML_m173_235_76_76_36_7 hRL_m173_235_76_76_36_7
  rw [show 76 + 311 = 40 + 347 by decide, pluckerChunk_add, Nat.zero_add, hPK_m173_235_76_76_36_7_0]
  rw [show 347 = 40 + 307 by decide, pluckerChunk_add, Nat.zero_add, hPK_m173_235_76_76_36_7_1]
  rw [show 307 = 40 + 267 by decide, pluckerChunk_add, Nat.zero_add, hPK_m173_235_76_76_36_7_2]
  rw [show 267 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_m173_235_76_76_36_7_3]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_m173_235_76_76_36_7_4]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_m173_235_76_76_36_7_5]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_m173_235_76_76_36_7_6]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_m173_235_76_76_36_7_7]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_m173_235_76_76_36_7_8]
  exact hPK_m173_235_76_76_36_7_9

private def cML_m168_228_73_73_34_75 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 735, 770, 805, 839, 872, 904, 935, 965, 994, 1022, 1049, 1075, 1100, 1124, 1147, 1169, 1190, 1210, 1229, 1247, 1264, 1280, 1295, 1309, 1322, 1334, 1345, 1355, 1364, 1372, 1379, 1385, 1390, 1394, 1397, 1399]
private def rIL_m168_228_73_73_34_75 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1083, 1141, 1200, 1261, 1323, 1387]
private theorem hMF_m168_228_73_73_34_75 : cFastB 73 73 34 301 73 73 = 1400 := by decide +kernel
private theorem hsB_m168_228_73_73_34_75 : Nat.sqrt 1400 = 37 := by decide +kernel
private theorem hML_m168_228_73_73_34_75 : buildCMid 73 73 34 301 (nmin (228 + 1) 73) 0 = cML_m168_228_73_73_34_75 := by decide +kernel
private theorem hRL_m168_228_73_73_34_75 : buildRInf 75 1400 200 1 = rIL_m168_228_73_73_34_75 := by decide +kernel
theorem hTS_m168_228_73_73_34_75 : triStatsFast 228 73 73 34 = (269500, 35476700, 12714450) := by decide +kernel
private theorem hTR_m168_228_73_73_34_75_0 : triRankChunk 168 73 73 34 80 149 0 = 955110 := by decide +kernel
private theorem hTR_m168_228_73_73_34_75_1 : triRankChunk 168 73 73 34 80 69 955110 = 7746790 := by decide +kernel
private theorem hTR_m168_228_73_73_34_75_2 : triRankChunk 168 73 73 34 69 0 7746790 = 13180055 := by decide +kernel
theorem hTR_m168_228_73_73_34_75 : triRankFastB 168 228 73 73 34 = 13180055 := by
  apply triRankFastB_of_chunk
  rw [show 228 + 1 = 80 + 149 by decide, triRankChunk_add, Nat.zero_add, hTR_m168_228_73_73_34_75_0]
  rw [show 149 = 80 + 69 by decide, triRankChunk_add, Nat.zero_add, hTR_m168_228_73_73_34_75_1]
  exact hTR_m168_228_73_73_34_75_2
private theorem hPK_m168_228_73_73_34_75_0 : pluckerChunk 228 73 73 34 301 75 37 cML_m168_228_73_73_34_75 rIL_m168_228_73_73_34_75 1400 40 334 0 0 = (806001, 63691626) := by decide +kernel
private theorem hPK_m168_228_73_73_34_75_1 : pluckerChunk 228 73 73 34 301 75 37 cML_m168_228_73_73_34_75 rIL_m168_228_73_73_34_75 1400 40 294 806001 63691626 = (5177614, 429995855) := by decide +kernel
private theorem hPK_m168_228_73_73_34_75_2 : pluckerChunk 228 73 73 34 301 75 37 cML_m168_228_73_73_34_75 rIL_m168_228_73_73_34_75 1400 40 254 5177614 429995855 = (9758401, 933301645) := by decide +kernel
private theorem hPK_m168_228_73_73_34_75_3 : pluckerChunk 228 73 73 34 301 75 37 cML_m168_228_73_73_34_75 rIL_m168_228_73_73_34_75 1400 40 214 9758401 933301645 = (12099311, 1282285927) := by decide +kernel
private theorem hPK_m168_228_73_73_34_75_4 : pluckerChunk 228 73 73 34 301 75 37 cML_m168_228_73_73_34_75 rIL_m168_228_73_73_34_75 1400 40 174 12099311 1282285927 = (12504320, 1357172060) := by decide +kernel
private theorem hPK_m168_228_73_73_34_75_5 : pluckerChunk 228 73 73 34 301 75 37 cML_m168_228_73_73_34_75 rIL_m168_228_73_73_34_75 1400 40 134 12504320 1357172060 = (12504320, 1357172060) := by decide +kernel
private theorem hPK_m168_228_73_73_34_75_6 : pluckerChunk 228 73 73 34 301 75 37 cML_m168_228_73_73_34_75 rIL_m168_228_73_73_34_75 1400 40 94 12504320 1357172060 = (12504320, 1357172060) := by decide +kernel
private theorem hPK_m168_228_73_73_34_75_7 : pluckerChunk 228 73 73 34 301 75 37 cML_m168_228_73_73_34_75 rIL_m168_228_73_73_34_75 1400 40 54 12504320 1357172060 = (12504320, 1357172060) := by decide +kernel
private theorem hPK_m168_228_73_73_34_75_8 : pluckerChunk 228 73 73 34 301 75 37 cML_m168_228_73_73_34_75 rIL_m168_228_73_73_34_75 1400 40 14 12504320 1357172060 = (12504320, 1357172060) := by decide +kernel
private theorem hPK_m168_228_73_73_34_75_9 : pluckerChunk 228 73 73 34 301 75 37 cML_m168_228_73_73_34_75 rIL_m168_228_73_73_34_75 1400 14 0 12504320 1357172060 = (12504320, 1357172060) := by decide +kernel
theorem hPK_m168_228_73_73_34_75 : pluckerUGFast 228 73 73 34 301 75 = (12504320, 1357172060) := by
  apply pluckerUGFast_of_chunk hMF_m168_228_73_73_34_75 hsB_m168_228_73_73_34_75 hML_m168_228_73_73_34_75 hRL_m168_228_73_73_34_75
  rw [show 73 + 301 = 40 + 334 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_228_73_73_34_75_0]
  rw [show 334 = 40 + 294 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_228_73_73_34_75_1]
  rw [show 294 = 40 + 254 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_228_73_73_34_75_2]
  rw [show 254 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_228_73_73_34_75_3]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_228_73_73_34_75_4]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_228_73_73_34_75_5]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_228_73_73_34_75_6]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_228_73_73_34_75_7]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_m168_228_73_73_34_75_8]
  exact hPK_m168_228_73_73_34_75_9

private def cML_m160_218_70_70_34_34 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 665, 700, 734, 767, 799, 830, 860, 889, 917, 944, 970, 995, 1019, 1042, 1064, 1085, 1105, 1124, 1142, 1159, 1175, 1190, 1204, 1217, 1229, 1240, 1250, 1259, 1267, 1274, 1280, 1285, 1289, 1292, 1294]
private def rIL_m160_218_70_70_34_34 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 971, 1024, 1077, 1131, 1185, 1240]
private theorem hMF_m160_218_70_70_34_34 : cFastB 70 70 34 288 70 70 = 1295 := by decide +kernel
private theorem hsB_m160_218_70_70_34_34 : Nat.sqrt 1295 = 35 := by decide +kernel
private theorem hML_m160_218_70_70_34_34 : buildCMid 70 70 34 288 (nmin (218 + 1) 70) 0 = cML_m160_218_70_70_34_34 := by decide +kernel
private theorem hRL_m160_218_70_70_34_34 : buildRInf 34 1295 200 1 = rIL_m160_218_70_70_34_34 := by decide +kernel
theorem hTS_m160_218_70_70_34_34 : triStatsFast 218 70 70 34 = (238280, 30002560, 10797080) := by decide +kernel
private theorem hTR_m160_218_70_70_34_34_0 : triRankChunk 160 70 70 34 80 139 0 = 907914 := by decide +kernel
private theorem hTR_m160_218_70_70_34_34_1 : triRankChunk 160 70 70 34 80 59 907914 = 7340599 := by decide +kernel
private theorem hTR_m160_218_70_70_34_34_2 : triRankChunk 160 70 70 34 59 0 7340599 = 11036210 := by decide +kernel
theorem hTR_m160_218_70_70_34_34 : triRankFastB 160 218 70 70 34 = 11036210 := by
  apply triRankFastB_of_chunk
  rw [show 218 + 1 = 80 + 139 by decide, triRankChunk_add, Nat.zero_add, hTR_m160_218_70_70_34_34_0]
  rw [show 139 = 80 + 59 by decide, triRankChunk_add, Nat.zero_add, hTR_m160_218_70_70_34_34_1]
  exact hTR_m160_218_70_70_34_34_2
private theorem hPK_m160_218_70_70_34_34_0 : pluckerChunk 218 70 70 34 288 34 35 cML_m160_218_70_70_34_34 rIL_m160_218_70_70_34_34 1295 40 318 0 0 = (990451, 37649694) := by decide +kernel
private theorem hPK_m160_218_70_70_34_34_1 : pluckerChunk 218 70 70 34 288 34 35 cML_m160_218_70_70_34_34 rIL_m160_218_70_70_34_34 1295 40 278 990451 37649694 = (6422198, 273019570) := by decide +kernel
private theorem hPK_m160_218_70_70_34_34_2 : pluckerChunk 218 70 70 34 288 34 35 cML_m160_218_70_70_34_34 rIL_m160_218_70_70_34_34 1295 40 238 6422198 273019570 = (12210502, 687433900) := by decide +kernel
private theorem hPK_m160_218_70_70_34_34_3 : pluckerChunk 218 70 70 34 288 34 35 cML_m160_218_70_70_34_34 rIL_m160_218_70_70_34_34 1295 40 198 12210502 687433900 = (15926802, 1100784600) := by decide +kernel
private theorem hPK_m160_218_70_70_34_34_4 : pluckerChunk 218 70 70 34 288 34 35 cML_m160_218_70_70_34_34 rIL_m160_218_70_70_34_34 1295 40 158 15926802 1100784600 = (17575198, 1347943885) := by decide +kernel
private theorem hPK_m160_218_70_70_34_34_5 : pluckerChunk 218 70 70 34 288 34 35 cML_m160_218_70_70_34_34 rIL_m160_218_70_70_34_34 1295 40 118 17575198 1347943885 = (17723142, 1375286407) := by decide +kernel
private theorem hPK_m160_218_70_70_34_34_6 : pluckerChunk 218 70 70 34 288 34 35 cML_m160_218_70_70_34_34 rIL_m160_218_70_70_34_34 1295 40 78 17723142 1375286407 = (17723142, 1375286407) := by decide +kernel
private theorem hPK_m160_218_70_70_34_34_7 : pluckerChunk 218 70 70 34 288 34 35 cML_m160_218_70_70_34_34 rIL_m160_218_70_70_34_34 1295 40 38 17723142 1375286407 = (17723142, 1375286407) := by decide +kernel
private theorem hPK_m160_218_70_70_34_34_8 : pluckerChunk 218 70 70 34 288 34 35 cML_m160_218_70_70_34_34 rIL_m160_218_70_70_34_34 1295 38 0 17723142 1375286407 = (17723142, 1375286407) := by decide +kernel
theorem hPK_m160_218_70_70_34_34 : pluckerUGFast 218 70 70 34 288 34 = (17723142, 1375286407) := by
  apply pluckerUGFast_of_chunk hMF_m160_218_70_70_34_34 hsB_m160_218_70_70_34_34 hML_m160_218_70_70_34_34 hRL_m160_218_70_70_34_34
  rw [show 70 + 288 = 40 + 318 by decide, pluckerChunk_add, Nat.zero_add, hPK_m160_218_70_70_34_34_0]
  rw [show 318 = 40 + 278 by decide, pluckerChunk_add, Nat.zero_add, hPK_m160_218_70_70_34_34_1]
  rw [show 278 = 40 + 238 by decide, pluckerChunk_add, Nat.zero_add, hPK_m160_218_70_70_34_34_2]
  rw [show 238 = 40 + 198 by decide, pluckerChunk_add, Nat.zero_add, hPK_m160_218_70_70_34_34_3]
  rw [show 198 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_m160_218_70_70_34_34_4]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_m160_218_70_70_34_34_5]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_m160_218_70_70_34_34_6]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_m160_218_70_70_34_34_7]
  exact hPK_m160_218_70_70_34_34_8

private def cML_m153_208_66_66_29_9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 495, 525, 555, 585, 615, 645, 675, 705, 734, 762, 789, 815, 840, 864, 887, 909, 930, 950, 969, 987, 1004, 1020, 1035, 1049, 1062, 1074, 1085, 1095, 1104, 1112, 1119, 1125, 1130, 1134, 1137, 1139]
private def rIL_m153_208_66_66_29_9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125]
private theorem hMF_m153_208_66_66_29_9 : cFastB 66 66 29 274 66 66 = 1140 := by decide +kernel
private theorem hsB_m153_208_66_66_29_9 : Nat.sqrt 1140 = 33 := by decide +kernel
private theorem hML_m153_208_66_66_29_9 : buildCMid 66 66 29 274 (nmin (208 + 1) 66) 0 = cML_m153_208_66_66_29_9 := by decide +kernel
private theorem hRL_m153_208_66_66_29_9 : buildRInf 9 1140 200 1 = rIL_m153_208_66_66_29_9 := by decide +kernel
theorem hTS_m153_208_66_66_29_9 : triStatsFast 208 66 66 29 = (200640, 24065875, 8516790) := by decide +kernel
private theorem hTR_m153_208_66_66_29_9_0 : triRankChunk 153 66 66 29 80 129 0 = 840816 := by decide +kernel
private theorem hTR_m153_208_66_66_29_9_1 : triRankChunk 153 66 66 29 80 49 840816 = 6675540 := by decide +kernel
private theorem hTR_m153_208_66_66_29_9_2 : triRankChunk 153 66 66 29 49 0 6675540 = 8935685 := by decide +kernel
theorem hTR_m153_208_66_66_29_9 : triRankFastB 153 208 66 66 29 = 8935685 := by
  apply triRankFastB_of_chunk
  rw [show 208 + 1 = 80 + 129 by decide, triRankChunk_add, Nat.zero_add, hTR_m153_208_66_66_29_9_0]
  rw [show 129 = 80 + 49 by decide, triRankChunk_add, Nat.zero_add, hTR_m153_208_66_66_29_9_1]
  exact hTR_m153_208_66_66_29_9_2
private theorem hPK_m153_208_66_66_29_9_0 : pluckerChunk 208 66 66 29 274 9 33 cML_m153_208_66_66_29_9 rIL_m153_208_66_66_29_9 1140 40 300 0 0 = (1079701, 14046254) := by decide +kernel
private theorem hPK_m153_208_66_66_29_9_1 : pluckerChunk 208 66 66 29 274 9 33 cML_m153_208_66_66_29_9 rIL_m153_208_66_66_29_9 1140 40 260 1079701 14046254 = (6800219, 120204888) := by decide +kernel
private theorem hPK_m153_208_66_66_29_9_2 : pluckerChunk 208 66 66 29 274 9 33 cML_m153_208_66_66_29_9 rIL_m153_208_66_66_29_9 1140 40 220 6800219 120204888 = (12770759, 384378475) := by decide +kernel
private theorem hPK_m153_208_66_66_29_9_3 : pluckerChunk 208 66 66 29 274 9 33 cML_m153_208_66_66_29_9 rIL_m153_208_66_66_29_9 1140 40 180 12770759 384378475 = (16937759, 731275275) := by decide +kernel
private theorem hPK_m153_208_66_66_29_9_4 : pluckerChunk 208 66 66 29 274 9 33 cML_m153_208_66_66_29_9 rIL_m153_208_66_66_29_9 1140 40 140 16937759 731275275 = (19280759, 1017548074) := by decide +kernel
private theorem hPK_m153_208_66_66_29_9_5 : pluckerChunk 208 66 66 29 274 9 33 cML_m153_208_66_66_29_9 rIL_m153_208_66_66_29_9 1140 40 100 19280759 1017548074 = (19935449, 1121160008) := by decide +kernel
private theorem hPK_m153_208_66_66_29_9_6 : pluckerChunk 208 66 66 29 274 9 33 cML_m153_208_66_66_29_9 rIL_m153_208_66_66_29_9 1140 40 60 19935449 1121160008 = (19943939, 1122794809) := by decide +kernel
private theorem hPK_m153_208_66_66_29_9_7 : pluckerChunk 208 66 66 29 274 9 33 cML_m153_208_66_66_29_9 rIL_m153_208_66_66_29_9 1140 40 20 19943939 1122794809 = (19943939, 1122794809) := by decide +kernel
private theorem hPK_m153_208_66_66_29_9_8 : pluckerChunk 208 66 66 29 274 9 33 cML_m153_208_66_66_29_9 rIL_m153_208_66_66_29_9 1140 20 0 19943939 1122794809 = (19943939, 1122794809) := by decide +kernel
theorem hPK_m153_208_66_66_29_9 : pluckerUGFast 208 66 66 29 274 9 = (19943939, 1122794809) := by
  apply pluckerUGFast_of_chunk hMF_m153_208_66_66_29_9 hsB_m153_208_66_66_29_9 hML_m153_208_66_66_29_9 hRL_m153_208_66_66_29_9
  rw [show 66 + 274 = 40 + 300 by decide, pluckerChunk_add, Nat.zero_add, hPK_m153_208_66_66_29_9_0]
  rw [show 300 = 40 + 260 by decide, pluckerChunk_add, Nat.zero_add, hPK_m153_208_66_66_29_9_1]
  rw [show 260 = 40 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_m153_208_66_66_29_9_2]
  rw [show 220 = 40 + 180 by decide, pluckerChunk_add, Nat.zero_add, hPK_m153_208_66_66_29_9_3]
  rw [show 180 = 40 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_m153_208_66_66_29_9_4]
  rw [show 140 = 40 + 100 by decide, pluckerChunk_add, Nat.zero_add, hPK_m153_208_66_66_29_9_5]
  rw [show 100 = 40 + 60 by decide, pluckerChunk_add, Nat.zero_add, hPK_m153_208_66_66_29_9_6]
  rw [show 60 = 40 + 20 by decide, pluckerChunk_add, Nat.zero_add, hPK_m153_208_66_66_29_9_7]
  exact hPK_m153_208_66_66_29_9_8

private def cML_m144_196_63_63_28_8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 464, 493, 522, 551, 580, 609, 638, 666, 693, 719, 744, 768, 791, 813, 834, 854, 873, 891, 908, 924, 939, 953, 966, 978, 989, 999, 1008, 1016, 1023, 1029, 1034, 1038, 1041, 1043]
private def rIL_m144_196_63_63_28_8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014]
private theorem hMF_m144_196_63_63_28_8 : cFastB 63 63 28 259 63 63 = 1044 := by decide +kernel
private theorem hsB_m144_196_63_63_28_8 : Nat.sqrt 1044 = 32 := by decide +kernel
private theorem hML_m144_196_63_63_28_8 : buildCMid 63 63 28 259 (nmin (196 + 1) 63) 0 = cML_m144_196_63_63_28_8 := by decide +kernel
private theorem hRL_m144_196_63_63_28_8 : buildRInf 8 1044 200 1 = rIL_m144_196_63_63_28_8 := by decide +kernel
theorem hTS_m144_196_63_63_28_8 : triStatsFast 196 63 63 28 = (172782, 19561080, 7003906) := by decide +kernel
private theorem hTR_m144_196_63_63_28_8_0 : triRankChunk 144 63 63 28 80 117 0 = 825798 := by decide +kernel
private theorem hTR_m144_196_63_63_28_8_1 : triRankChunk 144 63 63 28 80 37 825798 = 6160630 := by decide +kernel
private theorem hTR_m144_196_63_63_28_8_2 : triRankChunk 144 63 63 28 37 0 6160630 = 7216615 := by decide +kernel
theorem hTR_m144_196_63_63_28_8 : triRankFastB 144 196 63 63 28 = 7216615 := by
  apply triRankFastB_of_chunk
  rw [show 196 + 1 = 80 + 117 by decide, triRankChunk_add, Nat.zero_add, hTR_m144_196_63_63_28_8_0]
  rw [show 117 = 80 + 37 by decide, triRankChunk_add, Nat.zero_add, hTR_m144_196_63_63_28_8_1]
  exact hTR_m144_196_63_63_28_8_2
private theorem hPK_m144_196_63_63_28_8_0 : pluckerChunk 196 63 63 28 259 8 32 cML_m144_196_63_63_28_8 rIL_m144_196_63_63_28_8 1044 40 282 0 0 = (1014251, 12182924) := by decide +kernel
private theorem hPK_m144_196_63_63_28_8_1 : pluckerChunk 196 63 63 28 259 8 32 cML_m144_196_63_63_28_8 rIL_m144_196_63_63_28_8 1044 40 242 1014251 12182924 = (6129619, 105009903) := by decide +kernel
private theorem hPK_m144_196_63_63_28_8_2 : pluckerChunk 196 63 63 28 259 8 32 cML_m144_196_63_63_28_8 rIL_m144_196_63_63_28_8 1044 40 202 6129619 105009903 = (11106580, 330672832) := by decide +kernel
private theorem hPK_m144_196_63_63_28_8_3 : pluckerChunk 196 63 63 28 259 8 32 cML_m144_196_63_63_28_8 rIL_m144_196_63_63_28_8 1044 40 162 11106580 330672832 = (14425580, 610794512) := by decide +kernel
private theorem hPK_m144_196_63_63_28_8_4 : pluckerChunk 196 63 63 28 259 8 32 cML_m144_196_63_63_28_8 rIL_m144_196_63_63_28_8 1044 40 122 14425580 610794512 = (16075471, 813354475) := by decide +kernel
private theorem hPK_m144_196_63_63_28_8_5 : pluckerChunk 196 63 63 28 259 8 32 cML_m144_196_63_63_28_8 rIL_m144_196_63_63_28_8 1044 40 82 16075471 813354475 = (16360357, 858033845) := by decide +kernel
private theorem hPK_m144_196_63_63_28_8_6 : pluckerChunk 196 63 63 28 259 8 32 cML_m144_196_63_63_28_8 rIL_m144_196_63_63_28_8 1044 40 42 16360357 858033845 = (16360357, 858033845) := by decide +kernel
private theorem hPK_m144_196_63_63_28_8_7 : pluckerChunk 196 63 63 28 259 8 32 cML_m144_196_63_63_28_8 rIL_m144_196_63_63_28_8 1044 40 2 16360357 858033845 = (16360357, 858033845) := by decide +kernel
private theorem hPK_m144_196_63_63_28_8_8 : pluckerChunk 196 63 63 28 259 8 32 cML_m144_196_63_63_28_8 rIL_m144_196_63_63_28_8 1044 2 0 16360357 858033845 = (16360357, 858033845) := by decide +kernel
theorem hPK_m144_196_63_63_28_8 : pluckerUGFast 196 63 63 28 259 8 = (16360357, 858033845) := by
  apply pluckerUGFast_of_chunk hMF_m144_196_63_63_28_8 hsB_m144_196_63_63_28_8 hML_m144_196_63_63_28_8 hRL_m144_196_63_63_28_8
  rw [show 63 + 259 = 40 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_m144_196_63_63_28_8_0]
  rw [show 282 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_m144_196_63_63_28_8_1]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_m144_196_63_63_28_8_2]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_m144_196_63_63_28_8_3]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_m144_196_63_63_28_8_4]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_m144_196_63_63_28_8_5]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_m144_196_63_63_28_8_6]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_m144_196_63_63_28_8_7]
  exact hPK_m144_196_63_63_28_8_8

private def cML_m140_191_58_58_23_26 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_m140_191_58_58_23_26 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 587, 628, 669, 711, 753, 796, 839]
private theorem hMF_m140_191_58_58_23_26 : cFastB 58 58 23 249 58 58 = 864 := by decide +kernel
private theorem hsB_m140_191_58_58_23_26 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem hML_m140_191_58_58_23_26 : buildCMid 58 58 23 249 (nmin (191 + 1) 58) 0 = cML_m140_191_58_58_23_26 := by decide +kernel
private theorem hRL_m140_191_58_58_23_26 : buildRInf 26 864 200 1 = rIL_m140_191_58_58_23_26 := by decide +kernel
theorem hTS_m140_191_58_58_23_26 : triStatsFast 191 58 58 23 = (140832, 15424200, 5194156) := by decide +kernel
private theorem hTR_m140_191_58_58_23_26_0 : triRankChunk 140 58 58 23 80 112 0 = 661643 := by decide +kernel
private theorem hTR_m140_191_58_58_23_26_1 : triRankChunk 140 58 58 23 80 32 661643 = 5077016 := by decide +kernel
private theorem hTR_m140_191_58_58_23_26_2 : triRankChunk 140 58 58 23 32 0 5077016 = 5762358 := by decide +kernel
theorem hTR_m140_191_58_58_23_26 : triRankFastB 140 191 58 58 23 = 5762358 := by
  apply triRankFastB_of_chunk
  rw [show 191 + 1 = 80 + 112 by decide, triRankChunk_add, Nat.zero_add, hTR_m140_191_58_58_23_26_0]
  rw [show 112 = 80 + 32 by decide, triRankChunk_add, Nat.zero_add, hTR_m140_191_58_58_23_26_1]
  exact hTR_m140_191_58_58_23_26_2
private theorem hPK_m140_191_58_58_23_26_0 : pluckerChunk 191 58 58 23 249 26 29 cML_m140_191_58_58_23_26 rIL_m140_191_58_58_23_26 864 40 267 0 0 = (877401, 26337645) := by decide +kernel
private theorem hPK_m140_191_58_58_23_26_1 : pluckerChunk 191 58 58 23 249 26 29 cML_m140_191_58_58_23_26 rIL_m140_191_58_58_23_26 864 40 227 877401 26337645 = (4680940, 176759930) := by decide +kernel
private theorem hPK_m140_191_58_58_23_26_2 : pluckerChunk 191 58 58 23 249 26 29 cML_m140_191_58_58_23_26 rIL_m140_191_58_58_23_26 864 40 187 4680940 176759930 = (7712300, 401928130) := by decide +kernel
private theorem hPK_m140_191_58_58_23_26_3 : pluckerChunk 191 58 58 23 249 26 29 cML_m140_191_58_58_23_26 rIL_m140_191_58_58_23_26 864 40 147 7712300 401928130 = (9361260, 588977930) := by decide +kernel
private theorem hPK_m140_191_58_58_23_26_4 : pluckerChunk 191 58 58 23 249 26 29 cML_m140_191_58_58_23_26 rIL_m140_191_58_58_23_26 864 40 107 9361260 588977930 = (9721399, 642538574) := by decide +kernel
private theorem hPK_m140_191_58_58_23_26_5 : pluckerChunk 191 58 58 23 249 26 29 cML_m140_191_58_58_23_26 rIL_m140_191_58_58_23_26 864 40 67 9721399 642538574 = (9721399, 642538574) := by decide +kernel
private theorem hPK_m140_191_58_58_23_26_6 : pluckerChunk 191 58 58 23 249 26 29 cML_m140_191_58_58_23_26 rIL_m140_191_58_58_23_26 864 40 27 9721399 642538574 = (9721399, 642538574) := by decide +kernel
private theorem hPK_m140_191_58_58_23_26_7 : pluckerChunk 191 58 58 23 249 26 29 cML_m140_191_58_58_23_26 rIL_m140_191_58_58_23_26 864 27 0 9721399 642538574 = (9721399, 642538574) := by decide +kernel
theorem hPK_m140_191_58_58_23_26 : pluckerUGFast 191 58 58 23 249 26 = (9721399, 642538574) := by
  apply pluckerUGFast_of_chunk hMF_m140_191_58_58_23_26 hsB_m140_191_58_58_23_26 hML_m140_191_58_58_23_26 hRL_m140_191_58_58_23_26
  rw [show 58 + 249 = 40 + 267 by decide, pluckerChunk_add, Nat.zero_add, hPK_m140_191_58_58_23_26_0]
  rw [show 267 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_m140_191_58_58_23_26_1]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_m140_191_58_58_23_26_2]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_m140_191_58_58_23_26_3]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_m140_191_58_58_23_26_4]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_m140_191_58_58_23_26_5]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_m140_191_58_58_23_26_6]
  exact hPK_m140_191_58_58_23_26_7

private def cML_m135_184_57_57_26_39 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 405, 432, 459, 486, 513, 539, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_m135_184_57_57_26_39 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817]
private theorem hMF_m135_184_57_57_26_39 : cFastB 57 57 26 241 57 57 = 864 := by decide +kernel
private theorem hsB_m135_184_57_57_26_39 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem hML_m135_184_57_57_26_39 : buildCMid 57 57 26 241 (nmin (184 + 1) 57) 0 = cML_m135_184_57_57_26_39 := by decide +kernel
private theorem hRL_m135_184_57_57_26_39 : buildRInf 39 864 200 1 = rIL_m135_184_57_57_26_39 := by decide +kernel
theorem hTS_m135_184_57_57_26_39 : triStatsFast 184 57 57 26 = (135216, 14303664, 4972698) := by decide +kernel
private theorem hTR_m135_184_57_57_26_39_0 : triRankChunk 135 57 57 26 80 105 0 = 705315 := by decide +kernel
private theorem hTR_m135_184_57_57_26_39_1 : triRankChunk 135 57 57 26 80 25 705315 = 4979316 := by decide +kernel
private theorem hTR_m135_184_57_57_26_39_2 : triRankChunk 135 57 57 26 25 0 4979316 = 5321541 := by decide +kernel
theorem hTR_m135_184_57_57_26_39 : triRankFastB 135 184 57 57 26 = 5321541 := by
  apply triRankFastB_of_chunk
  rw [show 184 + 1 = 80 + 105 by decide, triRankChunk_add, Nat.zero_add, hTR_m135_184_57_57_26_39_0]
  rw [show 105 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_m135_184_57_57_26_39_1]
  exact hTR_m135_184_57_57_26_39_2
private theorem hPK_m135_184_57_57_26_39_0 : pluckerChunk 184 57 57 26 241 39 29 cML_m135_184_57_57_26_39 rIL_m135_184_57_57_26_39 864 40 258 0 0 = (758401, 32630078) := by decide +kernel
private theorem hPK_m135_184_57_57_26_39_1 : pluckerChunk 184 57 57 26 241 39 29 cML_m135_184_57_57_26_39 rIL_m135_184_57_57_26_39 864 40 218 758401 32630078 = (3964838, 201696430) := by decide +kernel
private theorem hPK_m135_184_57_57_26_39_2 : pluckerChunk 184 57 57 26 241 39 29 cML_m135_184_57_57_26_39 rIL_m135_184_57_57_26_39 864 40 178 3964838 201696430 = (6301758, 406208950) := by decide +kernel
private theorem hPK_m135_184_57_57_26_39_3 : pluckerChunk 184 57 57 26 241 39 29 cML_m135_184_57_57_26_39 rIL_m135_184_57_57_26_39 864 40 138 6301758 406208950 = (7259442, 526460800) := by decide +kernel
private theorem hPK_m135_184_57_57_26_39_4 : pluckerChunk 184 57 57 26 241 39 29 cML_m135_184_57_57_26_39 rIL_m135_184_57_57_26_39 864 40 98 7259442 526460800 = (7308924, 534335794) := by decide +kernel
private theorem hPK_m135_184_57_57_26_39_5 : pluckerChunk 184 57 57 26 241 39 29 cML_m135_184_57_57_26_39 rIL_m135_184_57_57_26_39 864 40 58 7308924 534335794 = (7308924, 534335794) := by decide +kernel
private theorem hPK_m135_184_57_57_26_39_6 : pluckerChunk 184 57 57 26 241 39 29 cML_m135_184_57_57_26_39 rIL_m135_184_57_57_26_39 864 40 18 7308924 534335794 = (7308924, 534335794) := by decide +kernel
private theorem hPK_m135_184_57_57_26_39_7 : pluckerChunk 184 57 57 26 241 39 29 cML_m135_184_57_57_26_39 rIL_m135_184_57_57_26_39 864 18 0 7308924 534335794 = (7308924, 534335794) := by decide +kernel
theorem hPK_m135_184_57_57_26_39 : pluckerUGFast 184 57 57 26 241 39 = (7308924, 534335794) := by
  apply pluckerUGFast_of_chunk hMF_m135_184_57_57_26_39 hsB_m135_184_57_57_26_39 hML_m135_184_57_57_26_39 hRL_m135_184_57_57_26_39
  rw [show 57 + 241 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_57_57_26_39_0]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_57_57_26_39_1]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_57_57_26_39_2]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_57_57_26_39_3]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_57_57_26_39_4]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_57_57_26_39_5]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_m135_184_57_57_26_39_6]
  exact hPK_m135_184_57_57_26_39_7

private def cML_m130_177_55_55_25_26 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 506, 530, 553, 575, 596, 616, 635, 653, 670, 686, 701, 715, 728, 740, 751, 761, 770, 778, 785, 791, 796, 800, 803, 805]
private def rIL_m130_177_55_55_25_26 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 587, 628, 669, 711, 753, 796]
private theorem hMF_m130_177_55_55_25_26 : cFastB 55 55 25 232 55 55 = 806 := by decide +kernel
private theorem hsB_m130_177_55_55_25_26 : Nat.sqrt 806 = 28 := by decide +kernel
private theorem hML_m130_177_55_55_25_26 : buildCMid 55 55 25 232 (nmin (177 + 1) 55) 0 = cML_m130_177_55_55_25_26 := by decide +kernel
private theorem hRL_m130_177_55_55_25_26 : buildRInf 26 806 200 1 = rIL_m130_177_55_55_25_26 := by decide +kernel
theorem hTS_m130_177_55_55_25_26 : triStatsFast 177 55 55 25 = (121303, 12348323, 4302090) := by decide +kernel
private theorem hTR_m130_177_55_55_25_26_0 : triRankChunk 130 55 55 25 80 98 0 = 692798 := by decide +kernel
private theorem hTR_m130_177_55_55_25_26_1 : triRankChunk 130 55 55 25 80 18 692798 = 4468750 := by decide +kernel
private theorem hTR_m130_177_55_55_25_26_2 : triRankChunk 130 55 55 25 18 0 4468750 = 4602415 := by decide +kernel
theorem hTR_m130_177_55_55_25_26 : triRankFastB 130 177 55 55 25 = 4602415 := by
  apply triRankFastB_of_chunk
  rw [show 177 + 1 = 80 + 98 by decide, triRankChunk_add, Nat.zero_add, hTR_m130_177_55_55_25_26_0]
  rw [show 98 = 80 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_m130_177_55_55_25_26_1]
  exact hTR_m130_177_55_55_25_26_2
private theorem hPK_m130_177_55_55_25_26_0 : pluckerChunk 177 55 55 25 232 26 28 cML_m130_177_55_55_25_26 rIL_m130_177_55_55_25_26 806 40 247 0 0 = (794101, 23840899) := by decide +kernel
private theorem hPK_m130_177_55_55_25_26_1 : pluckerChunk 177 55 55 25 232 26 28 cML_m130_177_55_55_25_26 rIL_m130_177_55_55_25_26 806 40 207 794101 23840899 = (4024992, 154992788) := by decide +kernel
private theorem hPK_m130_177_55_55_25_26_2 : pluckerChunk 177 55 55 25 232 26 28 cML_m130_177_55_55_25_26 rIL_m130_177_55_55_25_26 806 40 167 4024992 154992788 = (6375472, 334293688) := by decide +kernel
private theorem hPK_m130_177_55_55_25_26_3 : pluckerChunk 177 55 55 25 232 26 28 cML_m130_177_55_55_25_26 rIL_m130_177_55_55_25_26 806 40 127 6375472 334293688 = (7436762, 456012200) := by decide +kernel
private theorem hPK_m130_177_55_55_25_26_4 : pluckerChunk 177 55 55 25 232 26 28 cML_m130_177_55_55_25_26 rIL_m130_177_55_55_25_26 806 40 87 7436762 456012200 = (7527922, 469495255) := by decide +kernel
private theorem hPK_m130_177_55_55_25_26_5 : pluckerChunk 177 55 55 25 232 26 28 cML_m130_177_55_55_25_26 rIL_m130_177_55_55_25_26 806 40 47 7527922 469495255 = (7527922, 469495255) := by decide +kernel
private theorem hPK_m130_177_55_55_25_26_6 : pluckerChunk 177 55 55 25 232 26 28 cML_m130_177_55_55_25_26 rIL_m130_177_55_55_25_26 806 40 7 7527922 469495255 = (7527922, 469495255) := by decide +kernel
private theorem hPK_m130_177_55_55_25_26_7 : pluckerChunk 177 55 55 25 232 26 28 cML_m130_177_55_55_25_26 rIL_m130_177_55_55_25_26 806 7 0 7527922 469495255 = (7527922, 469495255) := by decide +kernel
theorem hPK_m130_177_55_55_25_26 : pluckerUGFast 177 55 55 25 232 26 = (7527922, 469495255) := by
  apply pluckerUGFast_of_chunk hMF_m130_177_55_55_25_26 hsB_m130_177_55_55_25_26 hML_m130_177_55_55_25_26 hRL_m130_177_55_55_25_26
  rw [show 55 + 232 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_m130_177_55_55_25_26_0]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_m130_177_55_55_25_26_1]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_m130_177_55_55_25_26_2]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_m130_177_55_55_25_26_3]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_m130_177_55_55_25_26_4]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_m130_177_55_55_25_26_5]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_m130_177_55_55_25_26_6]
  exact hPK_m130_177_55_55_25_26_7

private def cML_m124_169_52_52_21_20 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 275, 297, 319, 341, 363, 385, 407, 429, 451, 473, 494, 514, 533, 551, 568, 584, 599, 613, 626, 638, 649, 659, 668, 676, 683, 689, 694, 698, 701, 703]
private def rIL_m124_169_52_52_21_20 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702]
private theorem hMF_m124_169_52_52_21_20 : cFastB 52 52 21 221 52 52 = 704 := by decide +kernel
private theorem hsB_m124_169_52_52_21_20 : Nat.sqrt 704 = 26 := by decide +kernel
private theorem hML_m124_169_52_52_21_20 : buildCMid 52 52 21 221 (nmin (169 + 1) 52) 0 = cML_m124_169_52_52_21_20 := by decide +kernel
private theorem hRL_m124_169_52_52_21_20 : buildRInf 20 704 200 1 = rIL_m124_169_52_52_21_20 := by decide +kernel
theorem hTS_m124_169_52_52_21_20 : triStatsFast 169 52 52 21 = (101376, 9839984, 3356848) := by decide +kernel
private theorem hTR_m124_169_52_52_21_20_0 : triRankChunk 124 52 52 21 80 90 0 = 630735 := by decide +kernel
private theorem hTR_m124_169_52_52_21_20_1 : triRankChunk 124 52 52 21 80 10 630735 = 3647314 := by decide +kernel
private theorem hTR_m124_169_52_52_21_20_2 : triRankChunk 124 52 52 21 10 0 3647314 = 3673109 := by decide +kernel
theorem hTR_m124_169_52_52_21_20 : triRankFastB 124 169 52 52 21 = 3673109 := by
  apply triRankFastB_of_chunk
  rw [show 169 + 1 = 80 + 90 by decide, triRankChunk_add, Nat.zero_add, hTR_m124_169_52_52_21_20_0]
  rw [show 90 = 80 + 10 by decide, triRankChunk_add, Nat.zero_add, hTR_m124_169_52_52_21_20_1]
  exact hTR_m124_169_52_52_21_20_2
private theorem hPK_m124_169_52_52_21_20_0 : pluckerChunk 169 52 52 21 221 20 26 cML_m124_169_52_52_21_20 rIL_m124_169_52_52_21_20 704 40 233 0 0 = (782201, 18791015) := by decide +kernel
private theorem hPK_m124_169_52_52_21_20_1 : pluckerChunk 169 52 52 21 221 20 26 cML_m124_169_52_52_21_20 rIL_m124_169_52_52_21_20 704 40 193 782201 18791015 = (3641150, 121915462) := by decide +kernel
private theorem hPK_m124_169_52_52_21_20_2 : pluckerChunk 169 52 52 21 221 20 26 cML_m124_169_52_52_21_20 rIL_m124_169_52_52_21_20 704 40 153 3641150 121915462 = (5604270, 264959342) := by decide +kernel
private theorem hPK_m124_169_52_52_21_20_3 : pluckerChunk 169 52 52 21 221 20 26 cML_m124_169_52_52_21_20 rIL_m124_169_52_52_21_20 704 40 113 5604270 264959342 = (6441905, 357904768) := by decide +kernel
private theorem hPK_m124_169_52_52_21_20_4 : pluckerChunk 169 52 52 21 221 20 26 cML_m124_169_52_52_21_20 rIL_m124_169_52_52_21_20 704 40 73 6441905 357904768 = (6494177, 365426853) := by decide +kernel
private theorem hPK_m124_169_52_52_21_20_5 : pluckerChunk 169 52 52 21 221 20 26 cML_m124_169_52_52_21_20 rIL_m124_169_52_52_21_20 704 40 33 6494177 365426853 = (6494177, 365426853) := by decide +kernel
private theorem hPK_m124_169_52_52_21_20_6 : pluckerChunk 169 52 52 21 221 20 26 cML_m124_169_52_52_21_20 rIL_m124_169_52_52_21_20 704 33 0 6494177 365426853 = (6494177, 365426853) := by decide +kernel
theorem hPK_m124_169_52_52_21_20 : pluckerUGFast 169 52 52 21 221 20 = (6494177, 365426853) := by
  apply pluckerUGFast_of_chunk hMF_m124_169_52_52_21_20 hsB_m124_169_52_52_21_20 hML_m124_169_52_52_21_20 hRL_m124_169_52_52_21_20
  rw [show 52 + 221 = 40 + 233 by decide, pluckerChunk_add, Nat.zero_add, hPK_m124_169_52_52_21_20_0]
  rw [show 233 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_m124_169_52_52_21_20_1]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_m124_169_52_52_21_20_2]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_m124_169_52_52_21_20_3]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_m124_169_52_52_21_20_4]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_m124_169_52_52_21_20_5]
  exact hPK_m124_169_52_52_21_20_6

private def cML_m114_156_47_47_18_19 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 380, 399, 417, 434, 450, 465, 479, 492, 504, 515, 525, 534, 542, 549, 555, 560, 564, 567, 569]
private def rIL_m114_156_47_47_18_19 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552]
private theorem hMF_m114_156_47_47_18_19 : cFastB 47 47 18 203 47 47 = 570 := by decide +kernel
private theorem hsB_m114_156_47_47_18_19 : Nat.sqrt 570 = 23 := by decide +kernel
private theorem hML_m114_156_47_47_18_19 : buildCMid 47 47 18 203 (nmin (156 + 1) 47) 0 = cML_m114_156_47_47_18_19 := by decide +kernel
private theorem hRL_m114_156_47_47_18_19 : buildRInf 19 570 200 1 = rIL_m114_156_47_47_18_19 := by decide +kernel
theorem hTS_m114_156_47_47_18_19 : triStatsFast 156 47 47 18 = (76095, 6799625, 2261095) := by decide +kernel
private theorem hTR_m114_156_47_47_18_19_0 : triRankChunk 114 47 47 18 80 77 0 = 543433 := by decide +kernel
private theorem hTR_m114_156_47_47_18_19_1 : triRankChunk 114 47 47 18 77 0 543433 = 2532869 := by decide +kernel
theorem hTR_m114_156_47_47_18_19 : triRankFastB 114 156 47 47 18 = 2532869 := by
  apply triRankFastB_of_chunk
  rw [show 156 + 1 = 80 + 77 by decide, triRankChunk_add, Nat.zero_add, hTR_m114_156_47_47_18_19_0]
  exact hTR_m114_156_47_47_18_19_1
private theorem hPK_m114_156_47_47_18_19_0 : pluckerChunk 156 47 47 18 203 19 23 cML_m114_156_47_47_18_19 rIL_m114_156_47_47_18_19 570 40 210 0 0 = (710428, 16363397) := by decide +kernel
private theorem hPK_m114_156_47_47_18_19_1 : pluckerChunk 156 47 47 18 203 19 23 cML_m114_156_47_47_18_19 rIL_m114_156_47_47_18_19 570 40 170 710428 16363397 = (2824273, 96571742) := by decide +kernel
private theorem hPK_m114_156_47_47_18_19_2 : pluckerChunk 156 47 47 18 203 19 23 cML_m114_156_47_47_18_19 rIL_m114_156_47_47_18_19 570 40 130 2824273 96571742 = (4090913, 192941922) := by decide +kernel
private theorem hPK_m114_156_47_47_18_19_3 : pluckerChunk 156 47 47 18 203 19 23 cML_m114_156_47_47_18_19 rIL_m114_156_47_47_18_19 570 40 90 4090913 192941922 = (4463038, 234642506) := by decide +kernel
private theorem hPK_m114_156_47_47_18_19_4 : pluckerChunk 156 47 47 18 203 19 23 cML_m114_156_47_47_18_19 rIL_m114_156_47_47_18_19 570 40 50 4463038 234642506 = (4463964, 234779273) := by decide +kernel
private theorem hPK_m114_156_47_47_18_19_5 : pluckerChunk 156 47 47 18 203 19 23 cML_m114_156_47_47_18_19 rIL_m114_156_47_47_18_19 570 40 10 4463964 234779273 = (4463964, 234779273) := by decide +kernel
private theorem hPK_m114_156_47_47_18_19_6 : pluckerChunk 156 47 47 18 203 19 23 cML_m114_156_47_47_18_19 rIL_m114_156_47_47_18_19 570 10 0 4463964 234779273 = (4463964, 234779273) := by decide +kernel
theorem hPK_m114_156_47_47_18_19 : pluckerUGFast 156 47 47 18 203 19 = (4463964, 234779273) := by
  apply pluckerUGFast_of_chunk hMF_m114_156_47_47_18_19 hsB_m114_156_47_47_18_19 hML_m114_156_47_47_18_19 hRL_m114_156_47_47_18_19
  rw [show 47 + 203 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_m114_156_47_47_18_19_0]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_m114_156_47_47_18_19_1]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_m114_156_47_47_18_19_2]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_m114_156_47_47_18_19_3]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_m114_156_47_47_18_19_4]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_m114_156_47_47_18_19_5]
  exact hPK_m114_156_47_47_18_19_6

private def cML_m94_128_40_40_19_19 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 269, 287, 304, 320, 335, 349, 362, 374, 385, 395, 404, 412, 419, 425, 430, 434, 437, 439]
private def rIL_m94_128_40_40_19_19 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422]
private theorem hMF_m94_128_40_40_19_19 : cFastB 40 40 19 168 40 40 = 440 := by decide +kernel
private theorem hsB_m94_128_40_40_19_19 : Nat.sqrt 440 = 20 := by decide +kernel
private theorem hML_m94_128_40_40_19_19 : buildCMid 40 40 19 168 (nmin (128 + 1) 40) 0 = cML_m94_128_40_40_19_19 := by decide +kernel
private theorem hRL_m94_128_40_40_19_19 : buildRInf 19 440 200 1 = rIL_m94_128_40_40_19_19 := by decide +kernel
theorem hTS_m94_128_40_40_19_19 : triStatsFast 128 40 40 19 = (47960, 3532870, 1237510) := by decide +kernel
private theorem hTR_m94_128_40_40_19_19_0 : triRankChunk 94 40 40 19 80 49 0 = 536001 := by decide +kernel
private theorem hTR_m94_128_40_40_19_19_1 : triRankChunk 94 40 40 19 49 0 536001 = 1317771 := by decide +kernel
theorem hTR_m94_128_40_40_19_19 : triRankFastB 94 128 40 40 19 = 1317771 := by
  apply triRankFastB_of_chunk
  rw [show 128 + 1 = 80 + 49 by decide, triRankChunk_add, Nat.zero_add, hTR_m94_128_40_40_19_19_0]
  exact hTR_m94_128_40_40_19_19_1
private theorem hPK_m94_128_40_40_19_19_0 : pluckerChunk 128 40 40 19 168 19 20 cML_m94_128_40_40_19_19 rIL_m94_128_40_40_19_19 440 40 168 0 0 = (544201, 12541254) := by decide +kernel
private theorem hPK_m94_128_40_40_19_19_1 : pluckerChunk 128 40 40 19 168 19 20 cML_m94_128_40_40_19_19 rIL_m94_128_40_40_19_19 440 40 128 544201 12541254 = (1691592, 60806316) := by decide +kernel
private theorem hPK_m94_128_40_40_19_19_2 : pluckerChunk 128 40 40 19 168 19 20 cML_m94_128_40_40_19_19 rIL_m94_128_40_40_19_19 440 40 88 1691592 60806316 = (2135787, 96051617) := by decide +kernel
private theorem hPK_m94_128_40_40_19_19_3 : pluckerChunk 128 40 40 19 168 19 20 cML_m94_128_40_40_19_19 rIL_m94_128_40_40_19_19 440 40 48 2135787 96051617 = (2148079, 97416500) := by decide +kernel
private theorem hPK_m94_128_40_40_19_19_4 : pluckerChunk 128 40 40 19 168 19 20 cML_m94_128_40_40_19_19 rIL_m94_128_40_40_19_19 440 40 8 2148079 97416500 = (2148079, 97416500) := by decide +kernel
private theorem hPK_m94_128_40_40_19_19_5 : pluckerChunk 128 40 40 19 168 19 20 cML_m94_128_40_40_19_19 rIL_m94_128_40_40_19_19 440 8 0 2148079 97416500 = (2148079, 97416500) := by decide +kernel
theorem hPK_m94_128_40_40_19_19 : pluckerUGFast 128 40 40 19 168 19 = (2148079, 97416500) := by
  apply pluckerUGFast_of_chunk hMF_m94_128_40_40_19_19 hsB_m94_128_40_40_19_19 hML_m94_128_40_40_19_19 hRL_m94_128_40_40_19_19
  rw [show 40 + 168 = 40 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_m94_128_40_40_19_19_0]
  rw [show 168 = 40 + 128 by decide, pluckerChunk_add, Nat.zero_add, hPK_m94_128_40_40_19_19_1]
  rw [show 128 = 40 + 88 by decide, pluckerChunk_add, Nat.zero_add, hPK_m94_128_40_40_19_19_2]
  rw [show 88 = 40 + 48 by decide, pluckerChunk_add, Nat.zero_add, hPK_m94_128_40_40_19_19_3]
  rw [show 48 = 40 + 8 by decide, pluckerChunk_add, Nat.zero_add, hPK_m94_128_40_40_19_19_4]
  exact hPK_m94_128_40_40_19_19_5

private def cML_m89_121_37_37_17_17 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 242, 258, 273, 287, 300, 312, 323, 333, 342, 350, 357, 363, 368, 372, 375, 377]
private def rIL_m89_121_37_37_17_17 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353]
private theorem hMF_m89_121_37_37_17_17 : cFastB 37 37 17 158 37 37 = 378 := by decide +kernel
private theorem hsB_m89_121_37_37_17_17 : Nat.sqrt 378 = 19 := by decide +kernel
private theorem hML_m89_121_37_37_17_17 : buildCMid 37 37 17 158 (nmin (121 + 1) 37) 0 = cML_m89_121_37_37_17_17 := by decide +kernel
private theorem hRL_m89_121_37_37_17_17 : buildRInf 17 378 200 1 = rIL_m89_121_37_37_17_17 := by decide +kernel
theorem hTS_m89_121_37_37_17_17 : triStatsFast 121 37 37 17 = (39123, 2716812, 931995) := by decide +kernel
private theorem hTR_m89_121_37_37_17_17_0 : triRankChunk 89 37 37 17 80 42 0 = 486060 := by decide +kernel
private theorem hTR_m89_121_37_37_17_17_1 : triRankChunk 89 37 37 17 42 0 486060 = 1024395 := by decide +kernel
theorem hTR_m89_121_37_37_17_17 : triRankFastB 89 121 37 37 17 = 1024395 := by
  apply triRankFastB_of_chunk
  rw [show 121 + 1 = 80 + 42 by decide, triRankChunk_add, Nat.zero_add, hTR_m89_121_37_37_17_17_0]
  exact hTR_m89_121_37_37_17_17_1
private theorem hPK_m89_121_37_37_17_17_0 : pluckerChunk 121 37 37 17 158 17 19 cML_m89_121_37_37_17_17 rIL_m89_121_37_37_17_17 378 40 155 0 0 = (508497, 10785520) := by decide +kernel
private theorem hPK_m89_121_37_37_17_17_1 : pluckerChunk 121 37 37 17 158 17 19 cML_m89_121_37_37_17_17 rIL_m89_121_37_37_17_17 378 40 115 508497 10785520 = (1400827, 48726649) := by decide +kernel
private theorem hPK_m89_121_37_37_17_17_2 : pluckerChunk 121 37 37 17 158 17 19 cML_m89_121_37_37_17_17 rIL_m89_121_37_37_17_17 378 40 75 1400827 48726649 = (1692443, 71660955) := by decide +kernel
private theorem hPK_m89_121_37_37_17_17_3 : pluckerChunk 121 37 37 17 158 17 19 cML_m89_121_37_37_17_17 rIL_m89_121_37_37_17_17 378 40 35 1692443 71660955 = (1693937, 71827614) := by decide +kernel
private theorem hPK_m89_121_37_37_17_17_4 : pluckerChunk 121 37 37 17 158 17 19 cML_m89_121_37_37_17_17 rIL_m89_121_37_37_17_17 378 35 0 1693937 71827614 = (1693937, 71827614) := by decide +kernel
theorem hPK_m89_121_37_37_17_17 : pluckerUGFast 121 37 37 17 158 17 = (1693937, 71827614) := by
  apply pluckerUGFast_of_chunk hMF_m89_121_37_37_17_17 hsB_m89_121_37_37_17_17 hML_m89_121_37_37_17_17 hRL_m89_121_37_37_17_17
  rw [show 37 + 158 = 40 + 155 by decide, pluckerChunk_add, Nat.zero_add, hPK_m89_121_37_37_17_17_0]
  rw [show 155 = 40 + 115 by decide, pluckerChunk_add, Nat.zero_add, hPK_m89_121_37_37_17_17_1]
  rw [show 115 = 40 + 75 by decide, pluckerChunk_add, Nat.zero_add, hPK_m89_121_37_37_17_17_2]
  rw [show 75 = 40 + 35 by decide, pluckerChunk_add, Nat.zero_add, hPK_m89_121_37_37_17_17_3]
  exact hPK_m89_121_37_37_17_17_4

private def cML_m76_104_31_31_13_7 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_m76_104_31_31_13_7 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258]
private theorem hMF_m76_104_31_31_13_7 : cFastB 31 31 13 135 31 31 = 266 := by decide +kernel
private theorem hsB_m76_104_31_31_13_7 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem hML_m76_104_31_31_13_7 : buildCMid 31 31 13 135 (nmin (104 + 1) 31) 0 = cML_m76_104_31_31_13_7 := by decide +kernel
private theorem hRL_m76_104_31_31_13_7 : buildRInf 7 266 200 1 = rIL_m76_104_31_31_13_7 := by decide +kernel
theorem hTS_m76_104_31_31_13_7 : triStatsFast 104 31 31 13 = (23807, 1416317, 470729) := by decide +kernel
private theorem hTR_m76_104_31_31_13_7_0 : triRankChunk 76 31 31 13 80 25 0 = 379991 := by decide +kernel
private theorem hTR_m76_104_31_31_13_7_1 : triRankChunk 76 31 31 13 25 0 379991 = 531072 := by decide +kernel
theorem hTR_m76_104_31_31_13_7 : triRankFastB 76 104 31 31 13 = 531072 := by
  apply triRankFastB_of_chunk
  rw [show 104 + 1 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_m76_104_31_31_13_7_0]
  exact hTR_m76_104_31_31_13_7_1
private theorem hPK_m76_104_31_31_13_7_0 : pluckerChunk 104 31 31 13 135 7 16 cML_m76_104_31_31_13_7 rIL_m76_104_31_31_13_7 266 40 126 0 0 = (417127, 5098852) := by decide +kernel
private theorem hPK_m76_104_31_31_13_7_1 : pluckerChunk 104 31 31 13 135 7 16 cML_m76_104_31_31_13_7 rIL_m76_104_31_31_13_7 266 40 86 417127 5098852 = (958586, 24670907) := by decide +kernel
private theorem hPK_m76_104_31_31_13_7_2 : pluckerChunk 104 31 31 13 135 7 16 cML_m76_104_31_31_13_7 rIL_m76_104_31_31_13_7 266 40 46 958586 24670907 = (1089616, 33844800) := by decide +kernel
private theorem hPK_m76_104_31_31_13_7_3 : pluckerChunk 104 31 31 13 135 7 16 cML_m76_104_31_31_13_7 rIL_m76_104_31_31_13_7 266 40 6 1089616 33844800 = (1089616, 33844800) := by decide +kernel
private theorem hPK_m76_104_31_31_13_7_4 : pluckerChunk 104 31 31 13 135 7 16 cML_m76_104_31_31_13_7 rIL_m76_104_31_31_13_7 266 6 0 1089616 33844800 = (1089616, 33844800) := by decide +kernel
theorem hPK_m76_104_31_31_13_7 : pluckerUGFast 104 31 31 13 135 7 = (1089616, 33844800) := by
  apply pluckerUGFast_of_chunk hMF_m76_104_31_31_13_7 hsB_m76_104_31_31_13_7 hML_m76_104_31_31_13_7 hRL_m76_104_31_31_13_7
  rw [show 31 + 135 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_m76_104_31_31_13_7_0]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_m76_104_31_31_13_7_1]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_m76_104_31_31_13_7_2]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_m76_104_31_31_13_7_3]
  exact hPK_m76_104_31_31_13_7_4

private def cML_m69_94_28_28_14_14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 134, 147, 159, 170, 180, 189, 197, 204, 210, 215, 219, 222, 224]
private def rIL_m69_94_28_28_14_14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214]
private theorem hMF_m69_94_28_28_14_14 : cFastB 28 28 14 122 28 28 = 225 := by decide +kernel
private theorem hsB_m69_94_28_28_14_14 : Nat.sqrt 225 = 15 := by decide +kernel
private theorem hML_m69_94_28_28_14_14 : buildCMid 28 28 14 122 (nmin (94 + 1) 28) 0 = cML_m69_94_28_28_14_14 := by decide +kernel
private theorem hRL_m69_94_28_28_14_14 : buildRInf 14 225 200 1 = rIL_m69_94_28_28_14_14 := by decide +kernel
theorem hTS_m69_94_28_28_14_14 : triStatsFast 94 28 28 14 = (18225, 979950, 328965) := by decide +kernel
private theorem hTR_m69_94_28_28_14_14_0 : triRankChunk 69 28 28 14 80 15 0 = 331916 := by decide +kernel
private theorem hTR_m69_94_28_28_14_14_1 : triRankChunk 69 28 28 14 15 0 331916 = 371696 := by decide +kernel
theorem hTR_m69_94_28_28_14_14 : triRankFastB 69 94 28 28 14 = 371696 := by
  apply triRankFastB_of_chunk
  rw [show 94 + 1 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_m69_94_28_28_14_14_0]
  exact hTR_m69_94_28_28_14_14_1
private theorem hPK_m69_94_28_28_14_14_0 : pluckerChunk 94 28 28 14 122 14 15 cML_m69_94_28_28_14_14 rIL_m69_94_28_28_14_14 225 40 110 0 0 = (300528, 6106697) := by decide +kernel
private theorem hPK_m69_94_28_28_14_14_1 : pluckerChunk 94 28 28 14 122 14 15 cML_m69_94_28_28_14_14 rIL_m69_94_28_28_14_14 225 40 70 300528 6106697 = (584548, 19041176) := by decide +kernel
private theorem hPK_m69_94_28_28_14_14_2 : pluckerChunk 94 28 28 14 122 14 15 cML_m69_94_28_28_14_14 rIL_m69_94_28_28_14_14 225 40 30 584548 19041176 = (601463, 20319421) := by decide +kernel
private theorem hPK_m69_94_28_28_14_14_3 : pluckerChunk 94 28 28 14 122 14 15 cML_m69_94_28_28_14_14 rIL_m69_94_28_28_14_14 225 30 0 601463 20319421 = (601463, 20319421) := by decide +kernel
theorem hPK_m69_94_28_28_14_14 : pluckerUGFast 94 28 28 14 122 14 = (601463, 20319421) := by
  apply pluckerUGFast_of_chunk hMF_m69_94_28_28_14_14 hsB_m69_94_28_28_14_14 hML_m69_94_28_28_14_14 hRL_m69_94_28_28_14_14
  rw [show 28 + 122 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_m69_94_28_28_14_14_0]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_m69_94_28_28_14_14_1]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_m69_94_28_28_14_14_2]
  exact hPK_m69_94_28_28_14_14_3

private def cML_m65_89_26_26_12_12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 129, 140, 150, 159, 167, 174, 180, 185, 189, 192, 194]
private def rIL_m65_89_26_26_12_12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186]
private theorem hMF_m65_89_26_26_12_12 : cFastB 26 26 12 115 26 26 = 195 := by decide +kernel
private theorem hsB_m65_89_26_26_12_12 : Nat.sqrt 195 = 13 := by decide +kernel
private theorem hML_m65_89_26_26_12_12 : buildCMid 26 26 12 115 (nmin (89 + 1) 26) 0 = cML_m65_89_26_26_12_12 := by decide +kernel
private theorem hRL_m65_89_26_26_12_12 : buildRInf 12 195 200 1 = rIL_m65_89_26_26_12_12 := by decide +kernel
theorem hTS_m65_89_26_26_12_12 : triStatsFast 89 26 26 12 = (15015, 762580, 250887) := by decide +kernel
private theorem hTR_m65_89_26_26_12_12_0 : triRankChunk 65 26 26 12 80 10 0 = 274913 := by decide +kernel
private theorem hTR_m65_89_26_26_12_12_1 : triRankChunk 65 26 26 12 10 0 274913 = 287728 := by decide +kernel
theorem hTR_m65_89_26_26_12_12 : triRankFastB 65 89 26 26 12 = 287728 := by
  apply triRankFastB_of_chunk
  rw [show 89 + 1 = 80 + 10 by decide, triRankChunk_add, Nat.zero_add, hTR_m65_89_26_26_12_12_0]
  exact hTR_m65_89_26_26_12_12_1
private theorem hPK_m65_89_26_26_12_12_0 : pluckerChunk 89 26 26 12 115 12 13 cML_m65_89_26_26_12_12 rIL_m65_89_26_26_12_12 195 40 101 0 0 = (263477, 4992862) := by decide +kernel
private theorem hPK_m65_89_26_26_12_12_1 : pluckerChunk 89 26 26 12 115 12 13 cML_m65_89_26_26_12_12 rIL_m65_89_26_26_12_12 195 40 61 263477 4992862 = (480222, 14688151) := by decide +kernel
private theorem hPK_m65_89_26_26_12_12_2 : pluckerChunk 89 26 26 12 115 12 13 cML_m65_89_26_26_12_12 rIL_m65_89_26_26_12_12 195 40 21 480222 14688151 = (487571, 15235105) := by decide +kernel
private theorem hPK_m65_89_26_26_12_12_3 : pluckerChunk 89 26 26 12 115 12 13 cML_m65_89_26_26_12_12 rIL_m65_89_26_26_12_12 195 21 0 487571 15235105 = (487571, 15235105) := by decide +kernel
theorem hPK_m65_89_26_26_12_12 : pluckerUGFast 89 26 26 12 115 12 = (487571, 15235105) := by
  apply pluckerUGFast_of_chunk hMF_m65_89_26_26_12_12 hsB_m65_89_26_26_12_12 hML_m65_89_26_26_12_12 hRL_m65_89_26_26_12_12
  rw [show 26 + 115 = 40 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_m65_89_26_26_12_12_0]
  rw [show 101 = 40 + 61 by decide, pluckerChunk_add, Nat.zero_add, hPK_m65_89_26_26_12_12_1]
  rw [show 61 = 40 + 21 by decide, pluckerChunk_add, Nat.zero_add, hPK_m65_89_26_26_12_12_2]
  exact hPK_m65_89_26_26_12_12_3

end Koala7039
