import ProximityPrize.SubmissionLower.MiddleBanks7000Core
import ProximityPrize.SubmissionLower.Grades7044B4

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 58000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks

private def cML_m300_408_132_132_62_9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1711, 1770, 1830, 1891, 1953, 2016, 2079, 2142, 2205, 2268, 2331, 2394, 2457, 2520, 2582, 2643, 2703, 2762, 2820, 2877, 2933, 2988, 3042, 3095, 3147, 3198, 3248, 3297, 3345, 3392, 3438, 3483, 3527, 3570, 3612, 3653, 3693, 3732, 3770, 3807, 3843, 3878, 3912, 3945, 3977, 4008, 4038, 4067, 4095, 4122, 4148, 4173, 4197, 4220, 4242, 4263, 4283, 4302, 4320, 4337, 4353, 4368, 4382, 4395, 4407, 4418, 4428, 4437, 4445, 4452, 4458, 4463, 4467, 4470, 4472]
private def rIL_m300_408_132_132_62_9 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306, 327, 349, 371, 394, 417, 441, 465, 490, 515, 541, 567, 594, 621, 649, 677, 706, 735, 765, 795, 826, 857, 889, 921, 954, 987, 1021, 1055, 1090, 1125, 1161, 1197, 1234, 1271, 1309, 1347, 1386, 1425, 1465, 1505, 1546, 1587, 1629, 1671, 1714, 1757, 1801, 1845, 1890, 1935, 1981, 2027, 2074, 2121, 2169, 2217, 2266, 2315, 2365, 2415, 2466, 2517, 2569, 2621, 2674, 2727, 2781, 2835, 2890, 2945, 3001, 3057, 3114, 3171, 3229, 3287, 3346, 3405, 3465, 3525, 3586, 3647, 3709, 3771, 3834, 3897, 3961, 4025, 4090, 4155, 4221, 4287, 4354, 4421]
private theorem hMF_m300_408_132_132_62_9 : cFastB 132 132 62 540 132 132 = 4473 := by decide +kernel
private theorem hsB_m300_408_132_132_62_9 : Nat.sqrt 4473 = 66 := by decide +kernel
private theorem hML_m300_408_132_132_62_9 : buildCMid 132 132 62 540 (nmin (408 + 1) 132) 0 = cML_m300_408_132_132_62_9 := by decide +kernel
private theorem hRL_m300_408_132_132_62_9 : buildRInf 9 4473 200 1 = rIL_m300_408_132_132_62_9 := by decide +kernel
theorem hTS_m300_408_132_132_62_9 : triStatsFast 408 132 132 62 = (1534239, 361935777, 131172699) := by decide +kernel
private theorem hTR_m300_408_132_132_62_9_0 : triRankChunk 300 132 132 62 50 359 0 = 444716 := by decide +kernel
private theorem hTR_m300_408_132_132_62_9_1 : triRankChunk 300 132 132 62 50 309 444716 = 3263302 := by decide +kernel
private theorem hTR_m300_408_132_132_62_9_2 : triRankChunk 300 132 132 62 50 259 3263302 = 11198555 := by decide +kernel
private theorem hTR_m300_408_132_132_62_9_3 : triRankChunk 300 132 132 62 50 209 11198555 = 27034206 := by decide +kernel
private theorem hTR_m300_408_132_132_62_9_4 : triRankChunk 300 132 132 62 50 159 27034206 = 53134581 := by decide +kernel
private theorem hTR_m300_408_132_132_62_9_5 : triRankChunk 300 132 132 62 50 109 53134581 = 89945656 := by decide +kernel
private theorem hTR_m300_408_132_132_62_9_6 : triRankChunk 300 132 132 62 50 59 89945656 = 123787944 := by decide +kernel
private theorem hTR_m300_408_132_132_62_9_7 : triRankChunk 300 132 132 62 50 9 123787944 = 132970869 := by decide +kernel
private theorem hTR_m300_408_132_132_62_9_8 : triRankChunk 300 132 132 62 9 0 132970869 = 133019379 := by decide +kernel
theorem hTR_m300_408_132_132_62_9 : triRankFastB 300 408 132 132 62 = 133019379 := by
  apply triRankFastB_of_chunk
  rw [show 408 + 1 = 50 + 359 by decide, triRankChunk_add, Nat.zero_add, hTR_m300_408_132_132_62_9_0]
  rw [show 359 = 50 + 309 by decide, triRankChunk_add, Nat.zero_add, hTR_m300_408_132_132_62_9_1]
  rw [show 309 = 50 + 259 by decide, triRankChunk_add, Nat.zero_add, hTR_m300_408_132_132_62_9_2]
  rw [show 259 = 50 + 209 by decide, triRankChunk_add, Nat.zero_add, hTR_m300_408_132_132_62_9_3]
  rw [show 209 = 50 + 159 by decide, triRankChunk_add, Nat.zero_add, hTR_m300_408_132_132_62_9_4]
  rw [show 159 = 50 + 109 by decide, triRankChunk_add, Nat.zero_add, hTR_m300_408_132_132_62_9_5]
  rw [show 109 = 50 + 59 by decide, triRankChunk_add, Nat.zero_add, hTR_m300_408_132_132_62_9_6]
  rw [show 59 = 50 + 9 by decide, triRankChunk_add, Nat.zero_add, hTR_m300_408_132_132_62_9_7]
  exact hTR_m300_408_132_132_62_9_8
private theorem hPK_m300_408_132_132_62_9_0 : pluckerChunk 408 132 132 62 540 9 66 cML_m300_408_132_132_62_9 rIL_m300_408_132_132_62_9 4473 28 644 0 0 = (826150, 9903326) := by decide +kernel
private theorem hPK_m300_408_132_132_62_9_1 : pluckerChunk 408 132 132 62 540 9 66 cML_m300_408_132_132_62_9 rIL_m300_408_132_132_62_9 4473 28 616 826150 9903326 = (5924033, 84930008) := by decide +kernel
private theorem hPK_m300_408_132_132_62_9_2 : pluckerChunk 408 132 132 62 540 9 66 cML_m300_408_132_132_62_9 rIL_m300_408_132_132_62_9 4473 28 588 5924033 84930008 = (18814201, 314408467) := by decide +kernel
private theorem hPK_m300_408_132_132_62_9_3 : pluckerChunk 408 132 132 62 540 9 66 cML_m300_408_132_132_62_9 rIL_m300_408_132_132_62_9 4473 28 560 18814201 314408467 = (42453771, 811234694) := by decide +kernel
private theorem hPK_m300_408_132_132_62_9_4 : pluckerChunk 408 132 132 62 540 9 66 cML_m300_408_132_132_62_9 rIL_m300_408_132_132_62_9 4473 28 532 42453771 811234694 = (78593322, 1705282059) := by decide +kernel
private theorem hPK_m300_408_132_132_62_9_5 : pluckerChunk 408 132 132 62 540 9 66 cML_m300_408_132_132_62_9 rIL_m300_408_132_132_62_9 4473 28 504 78593322 1705282059 = (116991251, 3117026955) := by decide +kernel
private theorem hPK_m300_408_132_132_62_9_6 : pluckerChunk 408 132 132 62 540 9 66 cML_m300_408_132_132_62_9 rIL_m300_408_132_132_62_9 4473 28 476 116991251 3117026955 = (152888467, 5139548908) := by decide +kernel
private theorem hPK_m300_408_132_132_62_9_7 : pluckerChunk 408 132 132 62 540 9 66 cML_m300_408_132_132_62_9 rIL_m300_408_132_132_62_9 4473 28 448 152888467 5139548908 = (185702249, 7785209937) := by decide +kernel
private theorem hPK_m300_408_132_132_62_9_8 : pluckerChunk 408 132 132 62 540 9 66 cML_m300_408_132_132_62_9 rIL_m300_408_132_132_62_9 4473 28 420 185702249 7785209937 = (215103238, 10951705382) := by decide +kernel
private theorem hPK_m300_408_132_132_62_9_9 : pluckerChunk 408 132 132 62 540 9 66 cML_m300_408_132_132_62_9 rIL_m300_408_132_132_62_9 4473 28 392 215103238 10951705382 = (240999612, 14463329358) := by decide +kernel
private theorem hPK_m300_408_132_132_62_9_10 : pluckerChunk 408 132 132 62 540 9 66 cML_m300_408_132_132_62_9 rIL_m300_408_132_132_62_9 4473 28 364 240999612 14463329358 = (263389154, 18124115606) := by decide +kernel
private theorem hPK_m300_408_132_132_62_9_11 : pluckerChunk 408 132 132 62 540 9 66 cML_m300_408_132_132_62_9 rIL_m300_408_132_132_62_9 4473 28 336 263389154 18124115606 = (282271864, 21737681534) := by decide +kernel
private theorem hPK_m300_408_132_132_62_9_12 : pluckerChunk 408 132 132 62 540 9 66 cML_m300_408_132_132_62_9 rIL_m300_408_132_132_62_9 4473 28 308 282271864 21737681534 = (297647742, 25107644550) := by decide +kernel
private theorem hPK_m300_408_132_132_62_9_13 : pluckerChunk 408 132 132 62 540 9 66 cML_m300_408_132_132_62_9 rIL_m300_408_132_132_62_9 4473 28 280 297647742 25107644550 = (309516788, 28037622062) := by decide +kernel
private theorem hPK_m300_408_132_132_62_9_14 : pluckerChunk 408 132 132 62 540 9 66 cML_m300_408_132_132_62_9 rIL_m300_408_132_132_62_9 4473 28 252 309516788 28037622062 = (317890442, 30334544710) := by decide +kernel
private theorem hPK_m300_408_132_132_62_9_15 : pluckerChunk 408 132 132 62 540 9 66 cML_m300_408_132_132_62_9 rIL_m300_408_132_132_62_9 4473 28 224 317890442 30334544710 = (322993414, 31873334762) := by decide +kernel
private theorem hPK_m300_408_132_132_62_9_16 : pluckerChunk 408 132 132 62 540 9 66 cML_m300_408_132_132_62_9 rIL_m300_408_132_132_62_9 4473 28 196 322993414 31873334762 = (325415498, 32670665177) := by decide +kernel
private theorem hPK_m300_408_132_132_62_9_17 : pluckerChunk 408 132 132 62 540 9 66 cML_m300_408_132_132_62_9 rIL_m300_408_132_132_62_9 4473 28 168 325415498 32670665177 = (326056726, 32900391955) := by decide +kernel
private theorem hPK_m300_408_132_132_62_9_18 : pluckerChunk 408 132 132 62 540 9 66 cML_m300_408_132_132_62_9 rIL_m300_408_132_132_62_9 4473 28 140 326056726 32900391955 = (326074698, 32907374386) := by decide +kernel
private theorem hPK_m300_408_132_132_62_9_19 : pluckerChunk 408 132 132 62 540 9 66 cML_m300_408_132_132_62_9 rIL_m300_408_132_132_62_9 4473 28 112 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem hPK_m300_408_132_132_62_9_20 : pluckerChunk 408 132 132 62 540 9 66 cML_m300_408_132_132_62_9 rIL_m300_408_132_132_62_9 4473 28 84 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem hPK_m300_408_132_132_62_9_21 : pluckerChunk 408 132 132 62 540 9 66 cML_m300_408_132_132_62_9 rIL_m300_408_132_132_62_9 4473 28 56 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem hPK_m300_408_132_132_62_9_22 : pluckerChunk 408 132 132 62 540 9 66 cML_m300_408_132_132_62_9 rIL_m300_408_132_132_62_9 4473 28 28 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
private theorem hPK_m300_408_132_132_62_9_23 : pluckerChunk 408 132 132 62 540 9 66 cML_m300_408_132_132_62_9 rIL_m300_408_132_132_62_9 4473 28 0 326074698 32907374386 = (326074698, 32907374386) := by decide +kernel
theorem hPK_m300_408_132_132_62_9 : pluckerUGFast 408 132 132 62 540 9 = (326074698, 32907374386) := by
  apply pluckerUGFast_of_chunk hMF_m300_408_132_132_62_9 hsB_m300_408_132_132_62_9 hML_m300_408_132_132_62_9 hRL_m300_408_132_132_62_9
  rw [show 132 + 540 = 28 + 644 by decide, pluckerChunk_add, Nat.zero_add, hPK_m300_408_132_132_62_9_0]
  rw [show 644 = 28 + 616 by decide, pluckerChunk_add, Nat.zero_add, hPK_m300_408_132_132_62_9_1]
  rw [show 616 = 28 + 588 by decide, pluckerChunk_add, Nat.zero_add, hPK_m300_408_132_132_62_9_2]
  rw [show 588 = 28 + 560 by decide, pluckerChunk_add, Nat.zero_add, hPK_m300_408_132_132_62_9_3]
  rw [show 560 = 28 + 532 by decide, pluckerChunk_add, Nat.zero_add, hPK_m300_408_132_132_62_9_4]
  rw [show 532 = 28 + 504 by decide, pluckerChunk_add, Nat.zero_add, hPK_m300_408_132_132_62_9_5]
  rw [show 504 = 28 + 476 by decide, pluckerChunk_add, Nat.zero_add, hPK_m300_408_132_132_62_9_6]
  rw [show 476 = 28 + 448 by decide, pluckerChunk_add, Nat.zero_add, hPK_m300_408_132_132_62_9_7]
  rw [show 448 = 28 + 420 by decide, pluckerChunk_add, Nat.zero_add, hPK_m300_408_132_132_62_9_8]
  rw [show 420 = 28 + 392 by decide, pluckerChunk_add, Nat.zero_add, hPK_m300_408_132_132_62_9_9]
  rw [show 392 = 28 + 364 by decide, pluckerChunk_add, Nat.zero_add, hPK_m300_408_132_132_62_9_10]
  rw [show 364 = 28 + 336 by decide, pluckerChunk_add, Nat.zero_add, hPK_m300_408_132_132_62_9_11]
  rw [show 336 = 28 + 308 by decide, pluckerChunk_add, Nat.zero_add, hPK_m300_408_132_132_62_9_12]
  rw [show 308 = 28 + 280 by decide, pluckerChunk_add, Nat.zero_add, hPK_m300_408_132_132_62_9_13]
  rw [show 280 = 28 + 252 by decide, pluckerChunk_add, Nat.zero_add, hPK_m300_408_132_132_62_9_14]
  rw [show 252 = 28 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_m300_408_132_132_62_9_15]
  rw [show 224 = 28 + 196 by decide, pluckerChunk_add, Nat.zero_add, hPK_m300_408_132_132_62_9_16]
  rw [show 196 = 28 + 168 by decide, pluckerChunk_add, Nat.zero_add, hPK_m300_408_132_132_62_9_17]
  rw [show 168 = 28 + 140 by decide, pluckerChunk_add, Nat.zero_add, hPK_m300_408_132_132_62_9_18]
  rw [show 140 = 28 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_m300_408_132_132_62_9_19]
  rw [show 112 = 28 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_m300_408_132_132_62_9_20]
  rw [show 84 = 28 + 56 by decide, pluckerChunk_add, Nat.zero_add, hPK_m300_408_132_132_62_9_21]
  rw [show 56 = 28 + 28 by decide, pluckerChunk_add, Nat.zero_add, hPK_m300_408_132_132_62_9_22]
  exact hPK_m300_408_132_132_62_9_23

private def cML_m169_230_74_74_36_36 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 740, 777, 813, 848, 882, 915, 947, 978, 1008, 1037, 1065, 1092, 1118, 1143, 1167, 1190, 1212, 1233, 1253, 1272, 1290, 1307, 1323, 1338, 1352, 1365, 1377, 1388, 1398, 1407, 1415, 1422, 1428, 1433, 1437, 1440, 1442]
private def rIL_m169_230_74_74_36_36 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919, 972, 1027, 1082, 1138, 1194, 1251, 1308, 1366, 1424]
private theorem hMF_m169_230_74_74_36_36 : cFastB 74 74 36 304 74 74 = 1443 := by decide +kernel
private theorem hsB_m169_230_74_74_36_36 : Nat.sqrt 1443 = 37 := by decide +kernel
private theorem hML_m169_230_74_74_36_36 : buildCMid 74 74 36 304 (nmin (230 + 1) 74) 0 = cML_m169_230_74_74_36_36 := by decide +kernel
private theorem hRL_m169_230_74_74_36_36 : buildRInf 36 1443 200 1 = rIL_m169_230_74_74_36_36 := by decide +kernel
theorem hTS_m169_230_74_74_36_36 : triStatsFast 230 74 74 36 = (279942, 37198616, 13412944) := by decide +kernel
private theorem hTR_m169_230_74_74_36_36_0 : triRankChunk 169 74 74 36 80 151 0 = 964199 := by decide +kernel
private theorem hTR_m169_230_74_74_36_36_1 : triRankChunk 169 74 74 36 80 71 964199 = 7865925 := by decide +kernel
private theorem hTR_m169_230_74_74_36_36_2 : triRankChunk 169 74 74 36 71 0 7865925 = 13707202 := by decide +kernel
theorem hTR_m169_230_74_74_36_36 : triRankFastB 169 230 74 74 36 = 13707202 := by
  apply triRankFastB_of_chunk
  rw [show 230 + 1 = 80 + 151 by decide, triRankChunk_add, Nat.zero_add, hTR_m169_230_74_74_36_36_0]
  rw [show 151 = 80 + 71 by decide, triRankChunk_add, Nat.zero_add, hTR_m169_230_74_74_36_36_1]
  exact hTR_m169_230_74_74_36_36_2
private theorem hPK_m169_230_74_74_36_36_0 : pluckerChunk 230 74 74 36 304 36 37 cML_m169_230_74_74_36_36 rIL_m169_230_74_74_36_36 1443 40 338 0 0 = (1049951, 42008986) := by decide +kernel
private theorem hPK_m169_230_74_74_36_36_1 : pluckerChunk 230 74 74 36 304 36 37 cML_m169_230_74_74_36_36 rIL_m169_230_74_74_36_36 1443 40 298 1049951 42008986 = (7035988, 308522255) := by decide +kernel
private theorem hPK_m169_230_74_74_36_36_2 : pluckerChunk 230 74 74 36 304 36 37 cML_m169_230_74_74_36_36 rIL_m169_230_74_74_36_36 1443 40 258 7035988 308522255 = (14152348, 807830057) := by decide +kernel
private theorem hPK_m169_230_74_74_36_36_3 : pluckerChunk 230 74 74 36 304 36 37 cML_m169_230_74_74_36_36 rIL_m169_230_74_74_36_36 1443 40 218 14152348 807830057 = (18959808, 1336189837) := by decide +kernel
private theorem hPK_m169_230_74_74_36_36_4 : pluckerChunk 230 74 74 36 304 36 37 cML_m169_230_74_74_36_36 rIL_m169_230_74_74_36_36 1443 40 178 18959808 1336189837 = (21458549, 1708894880) := by decide +kernel
private theorem hPK_m169_230_74_74_36_36_5 : pluckerChunk 230 74 74 36 304 36 37 cML_m169_230_74_74_36_36 rIL_m169_230_74_74_36_36 1443 40 138 21458549 1708894880 = (21927799, 1795816101) := by decide +kernel
private theorem hPK_m169_230_74_74_36_36_6 : pluckerChunk 230 74 74 36 304 36 37 cML_m169_230_74_74_36_36 rIL_m169_230_74_74_36_36 1443 40 98 21927799 1795816101 = (21927799, 1795816101) := by decide +kernel
private theorem hPK_m169_230_74_74_36_36_7 : pluckerChunk 230 74 74 36 304 36 37 cML_m169_230_74_74_36_36 rIL_m169_230_74_74_36_36 1443 40 58 21927799 1795816101 = (21927799, 1795816101) := by decide +kernel
private theorem hPK_m169_230_74_74_36_36_8 : pluckerChunk 230 74 74 36 304 36 37 cML_m169_230_74_74_36_36 rIL_m169_230_74_74_36_36 1443 40 18 21927799 1795816101 = (21927799, 1795816101) := by decide +kernel
private theorem hPK_m169_230_74_74_36_36_9 : pluckerChunk 230 74 74 36 304 36 37 cML_m169_230_74_74_36_36 rIL_m169_230_74_74_36_36 1443 18 0 21927799 1795816101 = (21927799, 1795816101) := by decide +kernel
theorem hPK_m169_230_74_74_36_36 : pluckerUGFast 230 74 74 36 304 36 = (21927799, 1795816101) := by
  apply pluckerUGFast_of_chunk hMF_m169_230_74_74_36_36 hsB_m169_230_74_74_36_36 hML_m169_230_74_74_36_36 hRL_m169_230_74_74_36_36
  rw [show 74 + 304 = 40 + 338 by decide, pluckerChunk_add, Nat.zero_add, hPK_m169_230_74_74_36_36_0]
  rw [show 338 = 40 + 298 by decide, pluckerChunk_add, Nat.zero_add, hPK_m169_230_74_74_36_36_1]
  rw [show 298 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_m169_230_74_74_36_36_2]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_m169_230_74_74_36_36_3]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_m169_230_74_74_36_36_4]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_m169_230_74_74_36_36_5]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_m169_230_74_74_36_36_6]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_m169_230_74_74_36_36_7]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_m169_230_74_74_36_36_8]
  exact hPK_m169_230_74_74_36_36_9

private def cML_m164_223_72_72_36_18 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 739, 774, 808, 841, 873, 904, 934, 963, 991, 1018, 1044, 1069, 1093, 1116, 1138, 1159, 1179, 1198, 1216, 1233, 1249, 1264, 1278, 1291, 1303, 1314, 1324, 1333, 1341, 1348, 1354, 1359, 1363, 1366, 1368]
private def rIL_m164_223_72_72_36_18 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712, 747, 783, 819, 856, 893, 931, 969, 1008, 1047, 1087, 1127, 1168, 1209, 1251, 1293, 1336]
private theorem hMF_m164_223_72_72_36_18 : cFastB 72 72 36 295 72 72 = 1369 := by decide +kernel
private theorem hsB_m164_223_72_72_36_18 : Nat.sqrt 1369 = 37 := by decide +kernel
private theorem hML_m164_223_72_72_36_18 : buildCMid 72 72 36 295 (nmin (223 + 1) 72) 0 = cML_m164_223_72_72_36_18 := by decide +kernel
private theorem hRL_m164_223_72_72_36_18 : buildRInf 18 1369 200 1 = rIL_m164_223_72_72_36_18 := by decide +kernel
theorem hTS_m164_223_72_72_36_18 : triStatsFast 223 72 72 36 = (257372, 33173608, 11999988) := by decide +kernel
private theorem hTR_m164_223_72_72_36_18_0 : triRankChunk 164 72 72 36 80 144 0 = 954704 := by decide +kernel
private theorem hTR_m164_223_72_72_36_18_1 : triRankChunk 164 72 72 36 80 64 954704 = 7681395 := by decide +kernel
private theorem hTR_m164_223_72_72_36_18_2 : triRankChunk 164 72 72 36 64 0 7681395 = 12238265 := by decide +kernel
theorem hTR_m164_223_72_72_36_18 : triRankFastB 164 223 72 72 36 = 12238265 := by
  apply triRankFastB_of_chunk
  rw [show 223 + 1 = 80 + 144 by decide, triRankChunk_add, Nat.zero_add, hTR_m164_223_72_72_36_18_0]
  rw [show 144 = 80 + 64 by decide, triRankChunk_add, Nat.zero_add, hTR_m164_223_72_72_36_18_1]
  exact hTR_m164_223_72_72_36_18_2
private theorem hPK_m164_223_72_72_36_18_0 : pluckerChunk 223 72 72 36 295 18 37 cML_m164_223_72_72_36_18 rIL_m164_223_72_72_36_18 1369 40 327 0 0 = (1115401, 24547997) := by decide +kernel
private theorem hPK_m164_223_72_72_36_18_1 : pluckerChunk 223 72 72 36 295 18 37 cML_m164_223_72_72_36_18 rIL_m164_223_72_72_36_18 1369 40 287 1115401 24547997 = (7450139, 193498945) := by decide +kernel
private theorem hPK_m164_223_72_72_36_18_2 : pluckerChunk 223 72 72 36 295 18 37 cML_m164_223_72_72_36_18 rIL_m164_223_72_72_36_18 1369 40 247 7450139 193498945 = (14886574, 576934796) := by decide +kernel
private theorem hPK_m164_223_72_72_36_18_3 : pluckerChunk 223 72 72 36 295 18 37 cML_m164_223_72_72_36_18 rIL_m164_223_72_72_36_18 1369 40 207 14886574 576934796 = (20141994, 1055438696) := by decide +kernel
private theorem hPK_m164_223_72_72_36_18_4 : pluckerChunk 223 72 72 36 295 18 37 cML_m164_223_72_72_36_18 rIL_m164_223_72_72_36_18 1369 40 167 20141994 1055438696 = (23207014, 1454964996) := by decide +kernel
private theorem hPK_m164_223_72_72_36_18_5 : pluckerChunk 223 72 72 36 295 18 37 cML_m164_223_72_72_36_18 rIL_m164_223_72_72_36_18 1369 40 127 23207014 1454964996 = (24172363, 1616721624) := by decide +kernel
private theorem hPK_m164_223_72_72_36_18_6 : pluckerChunk 223 72 72 36 295 18 37 cML_m164_223_72_72_36_18 rIL_m164_223_72_72_36_18 1369 40 87 24172363 1616721624 = (24194609, 1621234461) := by decide +kernel
private theorem hPK_m164_223_72_72_36_18_7 : pluckerChunk 223 72 72 36 295 18 37 cML_m164_223_72_72_36_18 rIL_m164_223_72_72_36_18 1369 40 47 24194609 1621234461 = (24194609, 1621234461) := by decide +kernel
private theorem hPK_m164_223_72_72_36_18_8 : pluckerChunk 223 72 72 36 295 18 37 cML_m164_223_72_72_36_18 rIL_m164_223_72_72_36_18 1369 40 7 24194609 1621234461 = (24194609, 1621234461) := by decide +kernel
private theorem hPK_m164_223_72_72_36_18_9 : pluckerChunk 223 72 72 36 295 18 37 cML_m164_223_72_72_36_18 rIL_m164_223_72_72_36_18 1369 7 0 24194609 1621234461 = (24194609, 1621234461) := by decide +kernel
theorem hPK_m164_223_72_72_36_18 : pluckerUGFast 223 72 72 36 295 18 = (24194609, 1621234461) := by
  apply pluckerUGFast_of_chunk hMF_m164_223_72_72_36_18 hsB_m164_223_72_72_36_18 hML_m164_223_72_72_36_18 hRL_m164_223_72_72_36_18
  rw [show 72 + 295 = 40 + 327 by decide, pluckerChunk_add, Nat.zero_add, hPK_m164_223_72_72_36_18_0]
  rw [show 327 = 40 + 287 by decide, pluckerChunk_add, Nat.zero_add, hPK_m164_223_72_72_36_18_1]
  rw [show 287 = 40 + 247 by decide, pluckerChunk_add, Nat.zero_add, hPK_m164_223_72_72_36_18_2]
  rw [show 247 = 40 + 207 by decide, pluckerChunk_add, Nat.zero_add, hPK_m164_223_72_72_36_18_3]
  rw [show 207 = 40 + 167 by decide, pluckerChunk_add, Nat.zero_add, hPK_m164_223_72_72_36_18_4]
  rw [show 167 = 40 + 127 by decide, pluckerChunk_add, Nat.zero_add, hPK_m164_223_72_72_36_18_5]
  rw [show 127 = 40 + 87 by decide, pluckerChunk_add, Nat.zero_add, hPK_m164_223_72_72_36_18_6]
  rw [show 87 = 40 + 47 by decide, pluckerChunk_add, Nat.zero_add, hPK_m164_223_72_72_36_18_7]
  rw [show 47 = 40 + 7 by decide, pluckerChunk_add, Nat.zero_add, hPK_m164_223_72_72_36_18_8]
  exact hPK_m164_223_72_72_36_18_9

private def cML_m155_211_68_68_32_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 594, 627, 660, 693, 725, 756, 786, 815, 843, 870, 896, 921, 945, 968, 990, 1011, 1031, 1050, 1068, 1085, 1101, 1116, 1130, 1143, 1155, 1166, 1176, 1185, 1193, 1200, 1206, 1211, 1215, 1218, 1220]
private def rIL_m155_211_68_68_32_5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211, 227, 244, 261, 279, 297, 316, 335, 355, 375, 396, 417, 439, 461, 484, 507, 531, 555, 580, 605, 631, 657, 684, 711, 739, 767, 796, 825, 855, 885, 916, 947, 979, 1011, 1044, 1077, 1111, 1145, 1180, 1215]
private theorem hMF_m155_211_68_68_32_5 : cFastB 68 68 32 279 68 68 = 1221 := by decide +kernel
private theorem hsB_m155_211_68_68_32_5 : Nat.sqrt 1221 = 34 := by decide +kernel
private theorem hML_m155_211_68_68_32_5 : buildCMid 68 68 32 279 (nmin (211 + 1) 68) 0 = cML_m155_211_68_68_32_5 := by decide +kernel
private theorem hRL_m155_211_68_68_32_5 : buildRInf 5 1221 200 1 = rIL_m155_211_68_68_32_5 := by decide +kernel
theorem hTS_m155_211_68_68_32_5 : triStatsFast 211 68 68 32 = (217338, 26498956, 9551850) := by decide +kernel
private theorem hTR_m155_211_68_68_32_5_0 : triRankChunk 155 68 68 32 80 132 0 = 894617 := by decide +kernel
private theorem hTR_m155_211_68_68_32_5_1 : triRankChunk 155 68 68 32 80 52 894617 = 7080711 := by decide +kernel
private theorem hTR_m155_211_68_68_32_5_2 : triRankChunk 155 68 68 32 52 0 7080711 = 9759173 := by decide +kernel
theorem hTR_m155_211_68_68_32_5 : triRankFastB 155 211 68 68 32 = 9759173 := by
  apply triRankFastB_of_chunk
  rw [show 211 + 1 = 80 + 132 by decide, triRankChunk_add, Nat.zero_add, hTR_m155_211_68_68_32_5_0]
  rw [show 132 = 80 + 52 by decide, triRankChunk_add, Nat.zero_add, hTR_m155_211_68_68_32_5_1]
  exact hTR_m155_211_68_68_32_5_2
private theorem hPK_m155_211_68_68_32_5_0 : pluckerChunk 211 68 68 32 279 5 34 cML_m155_211_68_68_32_5 rIL_m155_211_68_68_32_5 1221 40 307 0 0 = (1121351, 10101173) := by decide +kernel
private theorem hPK_m155_211_68_68_32_5_1 : pluckerChunk 211 68 68 32 279 5 34 cML_m155_211_68_68_32_5 rIL_m155_211_68_68_32_5 1221 40 267 1121351 10101173 = (7280501, 95236715) := by decide +kernel
private theorem hPK_m155_211_68_68_32_5_2 : pluckerChunk 211 68 68 32 279 5 34 cML_m155_211_68_68_32_5 rIL_m155_211_68_68_32_5 1221 40 227 7280501 95236715 = (14227472, 338907410) := by decide +kernel
private theorem hPK_m155_211_68_68_32_5_3 : pluckerChunk 211 68 68 32 279 5 34 cML_m155_211_68_68_32_5 rIL_m155_211_68_68_32_5 1221 40 187 14227472 338907410 = (19299927, 707728002) := by decide +kernel
private theorem hPK_m155_211_68_68_32_5_4 : pluckerChunk 211 68 68 32 279 5 34 cML_m155_211_68_68_32_5 rIL_m155_211_68_68_32_5 1221 40 147 19299927 707728002 = (22418787, 1056460142) := by decide +kernel
private theorem hPK_m155_211_68_68_32_5_5 : pluckerChunk 211 68 68 32 279 5 34 cML_m155_211_68_68_32_5 rIL_m155_211_68_68_32_5 1221 40 107 22418787 1056460142 = (23640163, 1238339052) := by decide +kernel
private theorem hPK_m155_211_68_68_32_5_6 : pluckerChunk 211 68 68 32 279 5 34 cML_m155_211_68_68_32_5 rIL_m155_211_68_68_32_5 1221 40 67 23640163 1238339052 = (23736558, 1255846359) := by decide +kernel
private theorem hPK_m155_211_68_68_32_5_7 : pluckerChunk 211 68 68 32 279 5 34 cML_m155_211_68_68_32_5 rIL_m155_211_68_68_32_5 1221 40 27 23736558 1255846359 = (23736558, 1255846359) := by decide +kernel
private theorem hPK_m155_211_68_68_32_5_8 : pluckerChunk 211 68 68 32 279 5 34 cML_m155_211_68_68_32_5 rIL_m155_211_68_68_32_5 1221 27 0 23736558 1255846359 = (23736558, 1255846359) := by decide +kernel
theorem hPK_m155_211_68_68_32_5 : pluckerUGFast 211 68 68 32 279 5 = (23736558, 1255846359) := by
  apply pluckerUGFast_of_chunk hMF_m155_211_68_68_32_5 hsB_m155_211_68_68_32_5 hML_m155_211_68_68_32_5 hRL_m155_211_68_68_32_5
  rw [show 68 + 279 = 40 + 307 by decide, pluckerChunk_add, Nat.zero_add, hPK_m155_211_68_68_32_5_0]
  rw [show 307 = 40 + 267 by decide, pluckerChunk_add, Nat.zero_add, hPK_m155_211_68_68_32_5_1]
  rw [show 267 = 40 + 227 by decide, pluckerChunk_add, Nat.zero_add, hPK_m155_211_68_68_32_5_2]
  rw [show 227 = 40 + 187 by decide, pluckerChunk_add, Nat.zero_add, hPK_m155_211_68_68_32_5_3]
  rw [show 187 = 40 + 147 by decide, pluckerChunk_add, Nat.zero_add, hPK_m155_211_68_68_32_5_4]
  rw [show 147 = 40 + 107 by decide, pluckerChunk_add, Nat.zero_add, hPK_m155_211_68_68_32_5_5]
  rw [show 107 = 40 + 67 by decide, pluckerChunk_add, Nat.zero_add, hPK_m155_211_68_68_32_5_6]
  rw [show 67 = 40 + 27 by decide, pluckerChunk_add, Nat.zero_add, hPK_m155_211_68_68_32_5_7]
  exact hPK_m155_211_68_68_32_5_8

private def cML_m148_202_64_64_32_18 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 593, 624, 654, 683, 711, 738, 764, 789, 813, 836, 858, 879, 899, 918, 936, 953, 969, 984, 998, 1011, 1023, 1034, 1044, 1053, 1061, 1068, 1074, 1079, 1083, 1086, 1088]
private def rIL_m148_202_64_64_32_18 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712, 747, 783, 819, 856, 893, 931, 969, 1008, 1047, 1087]
private theorem hMF_m148_202_64_64_32_18 : cFastB 64 64 32 266 64 64 = 1089 := by decide +kernel
private theorem hsB_m148_202_64_64_32_18 : Nat.sqrt 1089 = 33 := by decide +kernel
private theorem hML_m148_202_64_64_32_18 : buildCMid 64 64 32 266 (nmin (202 + 1) 64) 0 = cML_m148_202_64_64_32_18 := by decide +kernel
private theorem hRL_m148_202_64_64_32_18 : buildRInf 18 1089 200 1 = rIL_m148_202_64_64_32_18 := by decide +kernel
theorem hTS_m148_202_64_64_32_18 : triStatsFast 202 64 64 32 = (186219, 21688887, 7717776) := by decide +kernel
private theorem hTR_m148_202_64_64_32_18_0 : triRankChunk 148 64 64 32 80 123 0 = 810194 := by decide +kernel
private theorem hTR_m148_202_64_64_32_18_1 : triRankChunk 148 64 64 32 80 43 810194 = 6376634 := by decide +kernel
private theorem hTR_m148_202_64_64_32_18_2 : triRankChunk 148 64 64 32 43 0 6376634 = 7982139 := by decide +kernel
theorem hTR_m148_202_64_64_32_18 : triRankFastB 148 202 64 64 32 = 7982139 := by
  apply triRankFastB_of_chunk
  rw [show 202 + 1 = 80 + 123 by decide, triRankChunk_add, Nat.zero_add, hTR_m148_202_64_64_32_18_0]
  rw [show 123 = 80 + 43 by decide, triRankChunk_add, Nat.zero_add, hTR_m148_202_64_64_32_18_1]
  exact hTR_m148_202_64_64_32_18_2
private theorem hPK_m148_202_64_64_32_18_0 : pluckerChunk 202 64 64 32 266 18 33 cML_m148_202_64_64_32_18 rIL_m148_202_64_64_32_18 1089 40 290 0 0 = (990451, 21802478) := by decide +kernel
private theorem hPK_m148_202_64_64_32_18_1 : pluckerChunk 202 64 64 32 266 18 33 cML_m148_202_64_64_32_18 rIL_m148_202_64_64_32_18 1089 40 250 990451 21802478 = (6050684, 166645439) := by decide +kernel
private theorem hPK_m148_202_64_64_32_18_2 : pluckerChunk 202 64 64 32 266 18 33 cML_m148_202_64_64_32_18 rIL_m148_202_64_64_32_18 1089 40 210 6050684 166645439 = (10885123, 452571767) := by decide +kernel
private theorem hPK_m148_202_64_64_32_18_3 : pluckerChunk 202 64 64 32 266 18 33 cML_m148_202_64_64_32_18 rIL_m148_202_64_64_32_18 1089 40 170 10885123 452571767 = (13977383, 757602127) := by decide +kernel
private theorem hPK_m148_202_64_64_32_18_4 : pluckerChunk 202 64 64 32 266 18 33 cML_m148_202_64_64_32_18 rIL_m148_202_64_64_32_18 1089 40 130 13977383 757602127 = (15331339, 942978834) := by decide +kernel
private theorem hPK_m148_202_64_64_32_18_5 : pluckerChunk 202 64 64 32 266 18 33 cML_m148_202_64_64_32_18 rIL_m148_202_64_64_32_18 1089 40 90 15331339 942978834 = (15452123, 963602646) := by decide +kernel
private theorem hPK_m148_202_64_64_32_18_6 : pluckerChunk 202 64 64 32 266 18 33 cML_m148_202_64_64_32_18 rIL_m148_202_64_64_32_18 1089 40 50 15452123 963602646 = (15452123, 963602646) := by decide +kernel
private theorem hPK_m148_202_64_64_32_18_7 : pluckerChunk 202 64 64 32 266 18 33 cML_m148_202_64_64_32_18 rIL_m148_202_64_64_32_18 1089 40 10 15452123 963602646 = (15452123, 963602646) := by decide +kernel
private theorem hPK_m148_202_64_64_32_18_8 : pluckerChunk 202 64 64 32 266 18 33 cML_m148_202_64_64_32_18 rIL_m148_202_64_64_32_18 1089 10 0 15452123 963602646 = (15452123, 963602646) := by decide +kernel
theorem hPK_m148_202_64_64_32_18 : pluckerUGFast 202 64 64 32 266 18 = (15452123, 963602646) := by
  apply pluckerUGFast_of_chunk hMF_m148_202_64_64_32_18 hsB_m148_202_64_64_32_18 hML_m148_202_64_64_32_18 hRL_m148_202_64_64_32_18
  rw [show 64 + 266 = 40 + 290 by decide, pluckerChunk_add, Nat.zero_add, hPK_m148_202_64_64_32_18_0]
  rw [show 290 = 40 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_m148_202_64_64_32_18_1]
  rw [show 250 = 40 + 210 by decide, pluckerChunk_add, Nat.zero_add, hPK_m148_202_64_64_32_18_2]
  rw [show 210 = 40 + 170 by decide, pluckerChunk_add, Nat.zero_add, hPK_m148_202_64_64_32_18_3]
  rw [show 170 = 40 + 130 by decide, pluckerChunk_add, Nat.zero_add, hPK_m148_202_64_64_32_18_4]
  rw [show 130 = 40 + 90 by decide, pluckerChunk_add, Nat.zero_add, hPK_m148_202_64_64_32_18_5]
  rw [show 90 = 40 + 50 by decide, pluckerChunk_add, Nat.zero_add, hPK_m148_202_64_64_32_18_6]
  rw [show 50 = 40 + 10 by decide, pluckerChunk_add, Nat.zero_add, hPK_m148_202_64_64_32_18_7]
  exact hPK_m148_202_64_64_32_18_8

private def cML_m145_198_62_62_27_19 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 602, 630, 657, 683, 708, 732, 755, 777, 798, 818, 837, 855, 872, 888, 903, 917, 930, 942, 953, 963, 972, 980, 987, 993, 998, 1002, 1005, 1007]
private def rIL_m145_198_62_62_27_19 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586, 620, 655, 690, 726, 762, 799, 836, 874, 912, 951, 990]
private theorem hMF_m145_198_62_62_27_19 : cFastB 62 62 27 260 62 62 = 1008 := by decide +kernel
private theorem hsB_m145_198_62_62_27_19 : Nat.sqrt 1008 = 31 := by decide +kernel
private theorem hML_m145_198_62_62_27_19 : buildCMid 62 62 27 260 (nmin (198 + 1) 62) 0 = cML_m145_198_62_62_27_19 := by decide +kernel
private theorem hRL_m145_198_62_62_27_19 : buildRInf 19 1008 200 1 = rIL_m145_198_62_62_27_19 := by decide +kernel
theorem hTS_m145_198_62_62_27_19 : triStatsFast 198 62 62 27 = (169344, 19302612, 6747384) := by decide +kernel
private theorem hTR_m145_198_62_62_27_19_0 : triRankChunk 145 62 62 27 80 119 0 = 755882 := by decide +kernel
private theorem hTR_m145_198_62_62_27_19_1 : triRankChunk 145 62 62 27 80 39 755882 = 5914551 := by decide +kernel
private theorem hTR_m145_198_62_62_27_19_2 : triRankChunk 145 62 62 27 39 0 5914551 = 7124049 := by decide +kernel
theorem hTR_m145_198_62_62_27_19 : triRankFastB 145 198 62 62 27 = 7124049 := by
  apply triRankFastB_of_chunk
  rw [show 198 + 1 = 80 + 119 by decide, triRankChunk_add, Nat.zero_add, hTR_m145_198_62_62_27_19_0]
  rw [show 119 = 80 + 39 by decide, triRankChunk_add, Nat.zero_add, hTR_m145_198_62_62_27_19_1]
  exact hTR_m145_198_62_62_27_19_2
private theorem hPK_m145_198_62_62_27_19_0 : pluckerChunk 198 62 62 27 260 19 31 cML_m145_198_62_62_27_19 rIL_m145_198_62_62_27_19 1008 40 282 0 0 = (960701, 22109484) := by decide +kernel
private theorem hPK_m145_198_62_62_27_19_1 : pluckerChunk 198 62 62 27 260 19 31 cML_m145_198_62_62_27_19 rIL_m145_198_62_62_27_19 1008 40 242 960701 22109484 = (5640643, 164733631) := by decide +kernel
private theorem hPK_m145_198_62_62_27_19_2 : pluckerChunk 198 62 62 27 260 19 31 cML_m145_198_62_62_27_19 rIL_m145_198_62_62_27_19 1008 40 202 5640643 164733631 = (9856078, 428420143) := by decide +kernel
private theorem hPK_m145_198_62_62_27_19_3 : pluckerChunk 198 62 62 27 260 19 31 cML_m145_198_62_62_27_19 rIL_m145_198_62_62_27_19 1008 40 162 9856078 428420143 = (12458718, 693878983) := by decide +kernel
private theorem hPK_m145_198_62_62_27_19_4 : pluckerChunk 198 62 62 27 260 19 31 cML_m145_198_62_62_27_19 rIL_m145_198_62_62_27_19 1008 40 122 12458718 693878983 = (13460713, 833937217) := by decide +kernel
private theorem hPK_m145_198_62_62_27_19_5 : pluckerChunk 198 62 62 27 260 19 31 cML_m145_198_62_62_27_19 rIL_m145_198_62_62_27_19 1008 40 82 13460713 833937217 = (13506433, 841881247) := by decide +kernel
private theorem hPK_m145_198_62_62_27_19_6 : pluckerChunk 198 62 62 27 260 19 31 cML_m145_198_62_62_27_19 rIL_m145_198_62_62_27_19 1008 40 42 13506433 841881247 = (13506433, 841881247) := by decide +kernel
private theorem hPK_m145_198_62_62_27_19_7 : pluckerChunk 198 62 62 27 260 19 31 cML_m145_198_62_62_27_19 rIL_m145_198_62_62_27_19 1008 40 2 13506433 841881247 = (13506433, 841881247) := by decide +kernel
private theorem hPK_m145_198_62_62_27_19_8 : pluckerChunk 198 62 62 27 260 19 31 cML_m145_198_62_62_27_19 rIL_m145_198_62_62_27_19 1008 2 0 13506433 841881247 = (13506433, 841881247) := by decide +kernel
theorem hPK_m145_198_62_62_27_19 : pluckerUGFast 198 62 62 27 260 19 = (13506433, 841881247) := by
  apply pluckerUGFast_of_chunk hMF_m145_198_62_62_27_19 hsB_m145_198_62_62_27_19 hML_m145_198_62_62_27_19 hRL_m145_198_62_62_27_19
  rw [show 62 + 260 = 40 + 282 by decide, pluckerChunk_add, Nat.zero_add, hPK_m145_198_62_62_27_19_0]
  rw [show 282 = 40 + 242 by decide, pluckerChunk_add, Nat.zero_add, hPK_m145_198_62_62_27_19_1]
  rw [show 242 = 40 + 202 by decide, pluckerChunk_add, Nat.zero_add, hPK_m145_198_62_62_27_19_2]
  rw [show 202 = 40 + 162 by decide, pluckerChunk_add, Nat.zero_add, hPK_m145_198_62_62_27_19_3]
  rw [show 162 = 40 + 122 by decide, pluckerChunk_add, Nat.zero_add, hPK_m145_198_62_62_27_19_4]
  rw [show 122 = 40 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_m145_198_62_62_27_19_5]
  rw [show 82 = 40 + 42 by decide, pluckerChunk_add, Nat.zero_add, hPK_m145_198_62_62_27_19_6]
  rw [show 42 = 40 + 2 by decide, pluckerChunk_add, Nat.zero_add, hPK_m145_198_62_62_27_19_7]
  exact hPK_m145_198_62_62_27_19_8

private def cML_m138_188_58_58_23_23 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 468, 492, 516, 540, 564, 588, 611, 633, 654, 674, 693, 711, 728, 744, 759, 773, 786, 798, 809, 819, 828, 836, 843, 849, 854, 858, 861, 863]
private def rIL_m138_188_58_58_23_23 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 468, 504, 541, 578, 616, 654, 693, 732, 772, 812, 853]
private theorem hMF_m138_188_58_58_23_23 : cFastB 58 58 23 246 58 58 = 864 := by decide +kernel
private theorem hsB_m138_188_58_58_23_23 : Nat.sqrt 864 = 29 := by decide +kernel
private theorem hML_m138_188_58_58_23_23 : buildCMid 58 58 23 246 (nmin (188 + 1) 58) 0 = cML_m138_188_58_58_23_23 := by decide +kernel
private theorem hRL_m138_188_58_58_23_23 : buildRInf 23 864 200 1 = rIL_m138_188_58_58_23_23 := by decide +kernel
theorem hTS_m138_188_58_58_23_23 : triStatsFast 188 58 58 23 = (138240, 14931720, 5096080) := by decide +kernel
private theorem hTR_m138_188_58_58_23_23_0 : triRankChunk 138 58 58 23 80 109 0 = 688296 := by decide +kernel
private theorem hTR_m138_188_58_58_23_23_1 : triRankChunk 138 58 58 23 80 29 688296 = 5049345 := by decide +kernel
private theorem hTR_m138_188_58_58_23_23_2 : triRankChunk 138 58 58 23 29 0 5049345 = 5571375 := by decide +kernel
theorem hTR_m138_188_58_58_23_23 : triRankFastB 138 188 58 58 23 = 5571375 := by
  apply triRankFastB_of_chunk
  rw [show 188 + 1 = 80 + 109 by decide, triRankChunk_add, Nat.zero_add, hTR_m138_188_58_58_23_23_0]
  rw [show 109 = 80 + 29 by decide, triRankChunk_add, Nat.zero_add, hTR_m138_188_58_58_23_23_1]
  exact hTR_m138_188_58_58_23_23_2
private theorem hPK_m138_188_58_58_23_23_0 : pluckerChunk 188 58 58 23 246 23 29 cML_m138_188_58_58_23_23 rIL_m138_188_58_58_23_23 864 40 264 0 0 = (877401, 23705442) := by decide +kernel
private theorem hPK_m138_188_58_58_23_23_1 : pluckerChunk 188 58 58 23 246 23 29 cML_m138_188_58_58_23_23 rIL_m138_188_58_58_23_23 864 40 224 877401 23705442 = (4683628, 162493898) := by decide +kernel
private theorem hPK_m138_188_58_58_23_23_2 : pluckerChunk 188 58 58 23 246 23 29 cML_m138_188_58_58_23_23 rIL_m138_188_58_58_23_23 864 40 184 4683628 162493898 = (7720868, 378423578) := by decide +kernel
private theorem hPK_m138_188_58_58_23_23_3 : pluckerChunk 188 58 58 23 246 23 29 cML_m138_188_58_58_23_23 rIL_m138_188_58_58_23_23 864 40 144 7720868 378423578 = (9375708, 560852458) := by decide +kernel
private theorem hPK_m138_188_58_58_23_23_4 : pluckerChunk 188 58 58 23 246 23 29 cML_m138_188_58_58_23_23 rIL_m138_188_58_58_23_23 864 40 104 9375708 560852458 = (9741222, 614056237) := by decide +kernel
private theorem hPK_m138_188_58_58_23_23_5 : pluckerChunk 188 58 58 23 246 23 29 cML_m138_188_58_58_23_23 rIL_m138_188_58_58_23_23 864 40 64 9741222 614056237 = (9741222, 614056237) := by decide +kernel
private theorem hPK_m138_188_58_58_23_23_6 : pluckerChunk 188 58 58 23 246 23 29 cML_m138_188_58_58_23_23 rIL_m138_188_58_58_23_23 864 40 24 9741222 614056237 = (9741222, 614056237) := by decide +kernel
private theorem hPK_m138_188_58_58_23_23_7 : pluckerChunk 188 58 58 23 246 23 29 cML_m138_188_58_58_23_23 rIL_m138_188_58_58_23_23 864 24 0 9741222 614056237 = (9741222, 614056237) := by decide +kernel
theorem hPK_m138_188_58_58_23_23 : pluckerUGFast 188 58 58 23 246 23 = (9741222, 614056237) := by
  apply pluckerUGFast_of_chunk hMF_m138_188_58_58_23_23 hsB_m138_188_58_58_23_23 hML_m138_188_58_58_23_23 hRL_m138_188_58_58_23_23
  rw [show 58 + 246 = 40 + 264 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_58_58_23_23_0]
  rw [show 264 = 40 + 224 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_58_58_23_23_1]
  rw [show 224 = 40 + 184 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_58_58_23_23_2]
  rw [show 184 = 40 + 144 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_58_58_23_23_3]
  rw [show 144 = 40 + 104 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_58_58_23_23_4]
  rw [show 104 = 40 + 64 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_58_58_23_23_5]
  rw [show 64 = 40 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_m138_188_58_58_23_23_6]
  exact hPK_m138_188_58_58_23_23_7

private def cML_m134_183_56_56_25_20 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 481, 507, 532, 556, 579, 601, 622, 642, 661, 679, 696, 712, 727, 741, 754, 766, 777, 787, 796, 804, 811, 817, 822, 826, 829, 831]
private def rIL_m134_183_56_56_25_20 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630, 666, 702, 739, 776, 814]
private theorem hMF_m134_183_56_56_25_20 : cFastB 56 56 25 239 56 56 = 832 := by decide +kernel
private theorem hsB_m134_183_56_56_25_20 : Nat.sqrt 832 = 28 := by decide +kernel
private theorem hML_m134_183_56_56_25_20 : buildCMid 56 56 25 239 (nmin (183 + 1) 56) 0 = cML_m134_183_56_56_25_20 := by decide +kernel
private theorem hRL_m134_183_56_56_25_20 : buildRInf 20 832 200 1 = rIL_m134_183_56_56_25_20 := by decide +kernel
theorem hTS_m134_183_56_56_25_20 : triStatsFast 183 56 56 25 = (129792, 13634192, 4682548) := by decide +kernel
private theorem hTR_m134_183_56_56_25_20_0 : triRankChunk 134 56 56 25 80 104 0 = 669970 := by decide +kernel
private theorem hTR_m134_183_56_56_25_20_1 : triRankChunk 134 56 56 25 80 24 669970 = 4764551 := by decide +kernel
private theorem hTR_m134_183_56_56_25_20_2 : triRankChunk 134 56 56 25 24 0 4764551 = 5068101 := by decide +kernel
theorem hTR_m134_183_56_56_25_20 : triRankFastB 134 183 56 56 25 = 5068101 := by
  apply triRankFastB_of_chunk
  rw [show 183 + 1 = 80 + 104 by decide, triRankChunk_add, Nat.zero_add, hTR_m134_183_56_56_25_20_0]
  rw [show 104 = 80 + 24 by decide, triRankChunk_add, Nat.zero_add, hTR_m134_183_56_56_25_20_1]
  exact hTR_m134_183_56_56_25_20_2
private theorem hPK_m134_183_56_56_25_20_0 : pluckerChunk 183 56 56 25 239 20 28 cML_m134_183_56_56_25_20 rIL_m134_183_56_56_25_20 832 40 255 0 0 = (865501, 20787961) := by decide +kernel
private theorem hPK_m134_183_56_56_25_20_1 : pluckerChunk 183 56 56 25 239 20 28 cML_m134_183_56_56_25_20 rIL_m134_183_56_56_25_20 832 40 215 865501 20787961 = (4534760, 145380608) := by decide +kernel
private theorem hPK_m134_183_56_56_25_20_2 : pluckerChunk 183 56 56 25 239 20 28 cML_m134_183_56_56_25_20 rIL_m134_183_56_56_25_20 832 40 175 4534760 145380608 = (7387760, 342609528) := by decide +kernel
private theorem hPK_m134_183_56_56_25_20_3 : pluckerChunk 183 56 56 25 239 20 28 cML_m134_183_56_56_25_20 rIL_m134_183_56_56_25_20 832 40 135 7387760 342609528 = (8909560, 507163247) := by decide +kernel
private theorem hPK_m134_183_56_56_25_20_4 : pluckerChunk 183 56 56 25 239 20 28 cML_m134_183_56_56_25_20 rIL_m134_183_56_56_25_20 832 40 95 8909560 507163247 = (9214215, 550668584) := by decide +kernel
private theorem hPK_m134_183_56_56_25_20_5 : pluckerChunk 183 56 56 25 239 20 28 cML_m134_183_56_56_25_20 rIL_m134_183_56_56_25_20 832 40 55 9214215 550668584 = (9214215, 550668584) := by decide +kernel
private theorem hPK_m134_183_56_56_25_20_6 : pluckerChunk 183 56 56 25 239 20 28 cML_m134_183_56_56_25_20 rIL_m134_183_56_56_25_20 832 40 15 9214215 550668584 = (9214215, 550668584) := by decide +kernel
private theorem hPK_m134_183_56_56_25_20_7 : pluckerChunk 183 56 56 25 239 20 28 cML_m134_183_56_56_25_20 rIL_m134_183_56_56_25_20 832 15 0 9214215 550668584 = (9214215, 550668584) := by decide +kernel
theorem hPK_m134_183_56_56_25_20 : pluckerUGFast 183 56 56 25 239 20 = (9214215, 550668584) := by
  apply pluckerUGFast_of_chunk hMF_m134_183_56_56_25_20 hsB_m134_183_56_56_25_20 hML_m134_183_56_56_25_20 hRL_m134_183_56_56_25_20
  rw [show 56 + 239 = 40 + 255 by decide, pluckerChunk_add, Nat.zero_add, hPK_m134_183_56_56_25_20_0]
  rw [show 255 = 40 + 215 by decide, pluckerChunk_add, Nat.zero_add, hPK_m134_183_56_56_25_20_1]
  rw [show 215 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_m134_183_56_56_25_20_2]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_m134_183_56_56_25_20_3]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_m134_183_56_56_25_20_4]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_m134_183_56_56_25_20_5]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_m134_183_56_56_25_20_6]
  exact hPK_m134_183_56_56_25_20_7

private def cML_m128_175_54_54_25_27 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 377, 403, 429, 455, 480, 504, 527, 549, 570, 590, 609, 627, 644, 660, 675, 689, 702, 714, 725, 735, 744, 752, 759, 765, 770, 774, 777, 779]
private def rIL_m128_175_54_54_25_27 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 630, 672, 715, 758]
private theorem hMF_m128_175_54_54_25_27 : cFastB 54 54 25 229 54 54 = 780 := by decide +kernel
private theorem hsB_m128_175_54_54_25_27 : Nat.sqrt 780 = 27 := by decide +kernel
private theorem hML_m128_175_54_54_25_27 : buildCMid 54 54 25 229 (nmin (175 + 1) 54) 0 = cML_m128_175_54_54_25_27 := by decide +kernel
private theorem hRL_m128_175_54_54_25_27 : buildRInf 27 780 200 1 = rIL_m128_175_54_54_25_27 := by decide +kernel
theorem hTS_m128_175_54_54_25_27 : triStatsFast 175 54 54 25 = (116220, 11687065, 4052555) := by decide +kernel
private theorem hTR_m128_175_54_54_25_27_0 : triRankChunk 128 54 54 25 80 96 0 = 661933 := by decide +kernel
private theorem hTR_m128_175_54_54_25_27_1 : triRankChunk 128 54 54 25 80 16 661933 = 4227946 := by decide +kernel
private theorem hTR_m128_175_54_54_25_27_2 : triRankChunk 128 54 54 25 16 0 4227946 = 4323214 := by decide +kernel
theorem hTR_m128_175_54_54_25_27 : triRankFastB 128 175 54 54 25 = 4323214 := by
  apply triRankFastB_of_chunk
  rw [show 175 + 1 = 80 + 96 by decide, triRankChunk_add, Nat.zero_add, hTR_m128_175_54_54_25_27_0]
  rw [show 96 = 80 + 16 by decide, triRankChunk_add, Nat.zero_add, hTR_m128_175_54_54_25_27_1]
  exact hTR_m128_175_54_54_25_27_2
private theorem hPK_m128_175_54_54_25_27_0 : pluckerChunk 175 54 54 25 229 27 27 cML_m128_175_54_54_25_27 rIL_m128_175_54_54_25_27 780 40 243 0 0 = (776251, 24082133) := by decide +kernel
private theorem hPK_m128_175_54_54_25_27_1 : pluckerChunk 175 54 54 25 229 27 27 cML_m128_175_54_54_25_27 rIL_m128_175_54_54_25_27 780 40 203 776251 24082133 = (3845304, 153122376) := by decide +kernel
private theorem hPK_m128_175_54_54_25_27_2 : pluckerChunk 175 54 54 25 229 27 27 cML_m128_175_54_54_25_27 rIL_m128_175_54_54_25_27 780 40 163 3845304 153122376 = (6014344, 322493496) := by decide +kernel
private theorem hPK_m128_175_54_54_25_27_3 : pluckerChunk 175 54 54 25 229 27 27 cML_m128_175_54_54_25_27 rIL_m128_175_54_54_25_27 780 40 123 6014344 322493496 = (6936680, 429677146) := by decide +kernel
private theorem hPK_m128_175_54_54_25_27_4 : pluckerChunk 175 54 54 25 229 27 27 cML_m128_175_54_54_25_27 rIL_m128_175_54_54_25_27 780 40 83 6936680 429677146 = (6993425, 438149681) := by decide +kernel
private theorem hPK_m128_175_54_54_25_27_5 : pluckerChunk 175 54 54 25 229 27 27 cML_m128_175_54_54_25_27 rIL_m128_175_54_54_25_27 780 40 43 6993425 438149681 = (6993425, 438149681) := by decide +kernel
private theorem hPK_m128_175_54_54_25_27_6 : pluckerChunk 175 54 54 25 229 27 27 cML_m128_175_54_54_25_27 rIL_m128_175_54_54_25_27 780 40 3 6993425 438149681 = (6993425, 438149681) := by decide +kernel
private theorem hPK_m128_175_54_54_25_27_7 : pluckerChunk 175 54 54 25 229 27 27 cML_m128_175_54_54_25_27 rIL_m128_175_54_54_25_27 780 3 0 6993425 438149681 = (6993425, 438149681) := by decide +kernel
theorem hPK_m128_175_54_54_25_27 : pluckerUGFast 175 54 54 25 229 27 = (6993425, 438149681) := by
  apply pluckerUGFast_of_chunk hMF_m128_175_54_54_25_27 hsB_m128_175_54_54_25_27 hML_m128_175_54_54_25_27 hRL_m128_175_54_54_25_27
  rw [show 54 + 229 = 40 + 243 by decide, pluckerChunk_add, Nat.zero_add, hPK_m128_175_54_54_25_27_0]
  rw [show 243 = 40 + 203 by decide, pluckerChunk_add, Nat.zero_add, hPK_m128_175_54_54_25_27_1]
  rw [show 203 = 40 + 163 by decide, pluckerChunk_add, Nat.zero_add, hPK_m128_175_54_54_25_27_2]
  rw [show 163 = 40 + 123 by decide, pluckerChunk_add, Nat.zero_add, hPK_m128_175_54_54_25_27_3]
  rw [show 123 = 40 + 83 by decide, pluckerChunk_add, Nat.zero_add, hPK_m128_175_54_54_25_27_4]
  rw [show 83 = 40 + 43 by decide, pluckerChunk_add, Nat.zero_add, hPK_m128_175_54_54_25_27_5]
  rw [show 43 = 40 + 3 by decide, pluckerChunk_add, Nat.zero_add, hPK_m128_175_54_54_25_27_6]
  exact hPK_m128_175_54_54_25_27_7

private def cML_m121_165_50_50_20_20 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 378, 399, 420, 441, 461, 480, 498, 515, 531, 546, 560, 573, 585, 596, 606, 615, 623, 630, 636, 641, 645, 648, 650]
private def rIL_m121_165_50_50_20_20 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 362, 394, 426, 459, 492, 526, 560, 595, 630]
private theorem hMF_m121_165_50_50_20_20 : cFastB 50 50 20 215 50 50 = 651 := by decide +kernel
private theorem hsB_m121_165_50_50_20_20 : Nat.sqrt 651 = 25 := by decide +kernel
private theorem hML_m121_165_50_50_20_20 : buildCMid 50 50 20 215 (nmin (165 + 1) 50) 0 = cML_m121_165_50_50_20_20 := by decide +kernel
private theorem hRL_m121_165_50_50_20_20 : buildRInf 20 651 200 1 = rIL_m121_165_50_50_20_20 := by decide +kernel
theorem hTS_m121_165_50_50_20_20 : triStatsFast 165 50 50 20 = (91791, 8682170, 2919595) := by decide +kernel
private theorem hTR_m121_165_50_50_20_20_0 : triRankChunk 121 50 50 20 80 86 0 = 592556 := by decide +kernel
private theorem hTR_m121_165_50_50_20_20_1 : triRankChunk 121 50 50 20 80 6 592556 = 3245896 := by decide +kernel
private theorem hTR_m121_165_50_50_20_20_2 : triRankChunk 121 50 50 20 6 0 3245896 = 3252462 := by decide +kernel
theorem hTR_m121_165_50_50_20_20 : triRankFastB 121 165 50 50 20 = 3252462 := by
  apply triRankFastB_of_chunk
  rw [show 165 + 1 = 80 + 86 by decide, triRankChunk_add, Nat.zero_add, hTR_m121_165_50_50_20_20_0]
  rw [show 86 = 80 + 6 by decide, triRankChunk_add, Nat.zero_add, hTR_m121_165_50_50_20_20_1]
  exact hTR_m121_165_50_50_20_20_2
private theorem hPK_m121_165_50_50_20_20_0 : pluckerChunk 165 50 50 20 215 20 25 cML_m121_165_50_50_20_20 rIL_m121_165_50_50_20_20 651 40 225 0 0 = (758401, 18220459) := by decide +kernel
private theorem hPK_m121_165_50_50_20_20_1 : pluckerChunk 165 50 50 20 215 20 25 cML_m121_165_50_50_20_20 rIL_m121_165_50_50_20_20 651 40 185 758401 18220459 = (3338715, 114085754) := by decide +kernel
private theorem hPK_m121_165_50_50_20_20_2 : pluckerChunk 165 50 50 20 215 20 25 cML_m121_165_50_50_20_20 rIL_m121_165_50_50_20_20 651 40 145 3338715 114085754 = (5027535, 240052434) := by decide +kernel
private theorem hPK_m121_165_50_50_20_20_3 : pluckerChunk 165 50 50 20 215 20 25 cML_m121_165_50_50_20_20 rIL_m121_165_50_50_20_20 651 40 105 5027535 240052434 = (5677919, 312988896) := by decide +kernel
private theorem hPK_m121_165_50_50_20_20_4 : pluckerChunk 165 50 50 20 215 20 25 cML_m121_165_50_50_20_20 rIL_m121_165_50_50_20_20 651 40 65 5677919 312988896 = (5699220, 316082641) := by decide +kernel
private theorem hPK_m121_165_50_50_20_20_5 : pluckerChunk 165 50 50 20 215 20 25 cML_m121_165_50_50_20_20 rIL_m121_165_50_50_20_20 651 40 25 5699220 316082641 = (5699220, 316082641) := by decide +kernel
private theorem hPK_m121_165_50_50_20_20_6 : pluckerChunk 165 50 50 20 215 20 25 cML_m121_165_50_50_20_20 rIL_m121_165_50_50_20_20 651 25 0 5699220 316082641 = (5699220, 316082641) := by decide +kernel
theorem hPK_m121_165_50_50_20_20 : pluckerUGFast 165 50 50 20 215 20 = (5699220, 316082641) := by
  apply pluckerUGFast_of_chunk hMF_m121_165_50_50_20_20 hsB_m121_165_50_50_20_20 hML_m121_165_50_50_20_20 hRL_m121_165_50_50_20_20
  rw [show 50 + 215 = 40 + 225 by decide, pluckerChunk_add, Nat.zero_add, hPK_m121_165_50_50_20_20_0]
  rw [show 225 = 40 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_m121_165_50_50_20_20_1]
  rw [show 185 = 40 + 145 by decide, pluckerChunk_add, Nat.zero_add, hPK_m121_165_50_50_20_20_2]
  rw [show 145 = 40 + 105 by decide, pluckerChunk_add, Nat.zero_add, hPK_m121_165_50_50_20_20_3]
  rw [show 105 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_m121_165_50_50_20_20_4]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_m121_165_50_50_20_20_5]
  exact hPK_m121_165_50_50_20_20_6

private def cML_m109_149_45_45_18_18 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 361, 379, 396, 412, 427, 441, 454, 466, 477, 487, 496, 504, 511, 517, 522, 526, 529, 531]
private def rIL_m109_149_45_45_18_18 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511]
private theorem hMF_m109_149_45_45_18_18 : cFastB 45 45 18 194 45 45 = 532 := by decide +kernel
private theorem hsB_m109_149_45_45_18_18 : Nat.sqrt 532 = 23 := by decide +kernel
private theorem hML_m109_149_45_45_18_18 : buildCMid 45 45 18 194 (nmin (149 + 1) 45) 0 = cML_m109_149_45_45_18_18 := by decide +kernel
private theorem hRL_m109_149_45_45_18_18 : buildRInf 18 532 200 1 = rIL_m109_149_45_45_18_18 := by decide +kernel
theorem hTS_m109_149_45_45_18_18 : triStatsFast 149 45 45 18 = (67830, 5791086, 1940622) := by decide +kernel
private theorem hTR_m109_149_45_45_18_18_0 : triRankChunk 109 45 45 18 80 70 0 = 537336 := by decide +kernel
private theorem hTR_m109_149_45_45_18_18_1 : triRankChunk 109 45 45 18 70 0 537336 = 2161039 := by decide +kernel
theorem hTR_m109_149_45_45_18_18 : triRankFastB 109 149 45 45 18 = 2161039 := by
  apply triRankFastB_of_chunk
  rw [show 149 + 1 = 80 + 70 by decide, triRankChunk_add, Nat.zero_add, hTR_m109_149_45_45_18_18_0]
  exact hTR_m109_149_45_45_18_18_1
private theorem hPK_m109_149_45_45_18_18_0 : pluckerChunk 149 45 45 18 194 18 23 cML_m109_149_45_45_18_18 rIL_m109_149_45_45_18_18 532 40 199 0 0 = (674746, 14868757) := by decide +kernel
private theorem hPK_m109_149_45_45_18_18_1 : pluckerChunk 149 45 45 18 194 18 23 cML_m109_149_45_45_18_18 rIL_m109_149_45_45_18_18 532 40 159 674746 14868757 = (2534443, 85515766) := by decide +kernel
private theorem hPK_m109_149_45_45_18_18_2 : pluckerChunk 149 45 45 18 194 18 23 cML_m109_149_45_45_18_18 rIL_m109_149_45_45_18_18 532 40 119 2534443 85515766 = (3576083, 165063486) := by decide +kernel
private theorem hPK_m109_149_45_45_18_18_3 : pluckerChunk 149 45 45 18 194 18 23 cML_m109_149_45_45_18_18 rIL_m109_149_45_45_18_18 532 40 79 3576083 165063486 = (3810222, 190996991) := by decide +kernel
private theorem hPK_m109_149_45_45_18_18_4 : pluckerChunk 149 45 45 18 194 18 23 cML_m109_149_45_45_18_18 rIL_m109_149_45_45_18_18 532 40 39 3810222 190996991 = (3810222, 190996991) := by decide +kernel
private theorem hPK_m109_149_45_45_18_18_5 : pluckerChunk 149 45 45 18 194 18 23 cML_m109_149_45_45_18_18 rIL_m109_149_45_45_18_18 532 39 0 3810222 190996991 = (3810222, 190996991) := by decide +kernel
theorem hPK_m109_149_45_45_18_18 : pluckerUGFast 149 45 45 18 194 18 = (3810222, 190996991) := by
  apply pluckerUGFast_of_chunk hMF_m109_149_45_45_18_18 hsB_m109_149_45_45_18_18 hML_m109_149_45_45_18_18 hRL_m109_149_45_45_18_18
  rw [show 45 + 194 = 40 + 199 by decide, pluckerChunk_add, Nat.zero_add, hPK_m109_149_45_45_18_18_0]
  rw [show 199 = 40 + 159 by decide, pluckerChunk_add, Nat.zero_add, hPK_m109_149_45_45_18_18_1]
  rw [show 159 = 40 + 119 by decide, pluckerChunk_add, Nat.zero_add, hPK_m109_149_45_45_18_18_2]
  rw [show 119 = 40 + 79 by decide, pluckerChunk_add, Nat.zero_add, hPK_m109_149_45_45_18_18_3]
  rw [show 79 = 40 + 39 by decide, pluckerChunk_add, Nat.zero_add, hPK_m109_149_45_45_18_18_4]
  exact hPK_m109_149_45_45_18_18_5

private def cML_m99_135_40_40_16_14 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 289, 305, 320, 334, 347, 359, 370, 380, 389, 397, 404, 410, 415, 419, 422, 424]
private def rIL_m99_135_40_40_16_14 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414]
private theorem hMF_m99_135_40_40_16_14 : cFastB 40 40 16 175 40 40 = 425 := by decide +kernel
private theorem hsB_m99_135_40_40_16_14 : Nat.sqrt 425 = 20 := by decide +kernel
private theorem hML_m99_135_40_40_16_14 : buildCMid 40 40 16 175 (nmin (135 + 1) 40) 0 = cML_m99_135_40_40_16_14 := by decide +kernel
private theorem hRL_m99_135_40_40_16_14 : buildRInf 14 425 200 1 = rIL_m99_135_40_40_16_14 := by decide +kernel
theorem hTS_m99_135_40_40_16_14 : triStatsFast 135 40 40 16 = (49300, 3804600, 1253444) := by decide +kernel
private theorem hTR_m99_135_40_40_16_14_0 : triRankChunk 99 40 40 16 80 56 0 = 480104 := by decide +kernel
private theorem hTR_m99_135_40_40_16_14_1 : triRankChunk 99 40 40 16 56 0 480104 = 1437204 := by decide +kernel
theorem hTR_m99_135_40_40_16_14 : triRankFastB 99 135 40 40 16 = 1437204 := by
  apply triRankFastB_of_chunk
  rw [show 135 + 1 = 80 + 56 by decide, triRankChunk_add, Nat.zero_add, hTR_m99_135_40_40_16_14_0]
  exact hTR_m99_135_40_40_16_14_1
private theorem hPK_m99_135_40_40_16_14_0 : pluckerChunk 135 40 40 16 175 14 20 cML_m99_135_40_40_16_14 rIL_m99_135_40_40_16_14 425 40 175 0 0 = (611928, 11068234) := by decide +kernel
private theorem hPK_m99_135_40_40_16_14_1 : pluckerChunk 135 40 40 16 175 14 20 cML_m99_135_40_40_16_14 rIL_m99_135_40_40_16_14 425 40 135 611928 11068234 = (1924883, 60056698) := by decide +kernel
private theorem hPK_m99_135_40_40_16_14_2 : pluckerChunk 135 40 40 16 175 14 20 cML_m99_135_40_40_16_14 rIL_m99_135_40_40_16_14 425 40 95 1924883 60056698 = (2558303, 108001792) := by decide +kernel
private theorem hPK_m99_135_40_40_16_14_3 : pluckerChunk 135 40 40 16 175 14 20 cML_m99_135_40_40_16_14 rIL_m99_135_40_40_16_14 425 40 55 2558303 108001792 = (2629295, 115641554) := by decide +kernel
private theorem hPK_m99_135_40_40_16_14_4 : pluckerChunk 135 40 40 16 175 14 20 cML_m99_135_40_40_16_14 rIL_m99_135_40_40_16_14 425 40 15 2629295 115641554 = (2629295, 115641554) := by decide +kernel
private theorem hPK_m99_135_40_40_16_14_5 : pluckerChunk 135 40 40 16 175 14 20 cML_m99_135_40_40_16_14 rIL_m99_135_40_40_16_14 425 15 0 2629295 115641554 = (2629295, 115641554) := by decide +kernel
theorem hPK_m99_135_40_40_16_14 : pluckerUGFast 135 40 40 16 175 14 = (2629295, 115641554) := by
  apply pluckerUGFast_of_chunk hMF_m99_135_40_40_16_14 hsB_m99_135_40_40_16_14 hML_m99_135_40_40_16_14 hRL_m99_135_40_40_16_14
  rw [show 40 + 175 = 40 + 175 by decide, pluckerChunk_add, Nat.zero_add, hPK_m99_135_40_40_16_14_0]
  rw [show 175 = 40 + 135 by decide, pluckerChunk_add, Nat.zero_add, hPK_m99_135_40_40_16_14_1]
  rw [show 135 = 40 + 95 by decide, pluckerChunk_add, Nat.zero_add, hPK_m99_135_40_40_16_14_2]
  rw [show 95 = 40 + 55 by decide, pluckerChunk_add, Nat.zero_add, hPK_m99_135_40_40_16_14_3]
  rw [show 55 = 40 + 15 by decide, pluckerChunk_add, Nat.zero_add, hPK_m99_135_40_40_16_14_4]
  exact hPK_m99_135_40_40_16_14_5

private def cML_m91_124_37_37_15_15 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 263, 277, 290, 302, 313, 323, 332, 340, 347, 353, 358, 362, 365, 367]
private def rIL_m91_124_37_37_15_15 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342]
private theorem hMF_m91_124_37_37_15_15 : cFastB 37 37 15 161 37 37 = 368 := by decide +kernel
private theorem hsB_m91_124_37_37_15_15 : Nat.sqrt 368 = 19 := by decide +kernel
private theorem hML_m91_124_37_37_15_15 : buildCMid 37 37 15 161 (nmin (124 + 1) 37) 0 = cML_m91_124_37_37_15_15 := by decide +kernel
private theorem hRL_m91_124_37_37_15_15 : buildRInf 15 368 200 1 = rIL_m91_124_37_37_15_15 := by decide +kernel
theorem hTS_m91_124_37_37_15_15 : triStatsFast 124 37 37 15 = (39192, 2780424, 922560) := by decide +kernel
private theorem hTR_m91_124_37_37_15_15_0 : triRankChunk 91 37 37 15 80 45 0 = 456022 := by decide +kernel
private theorem hTR_m91_124_37_37_15_15_1 : triRankChunk 91 37 37 15 45 0 456022 = 1050710 := by decide +kernel
theorem hTR_m91_124_37_37_15_15 : triRankFastB 91 124 37 37 15 = 1050710 := by
  apply triRankFastB_of_chunk
  rw [show 124 + 1 = 80 + 45 by decide, triRankChunk_add, Nat.zero_add, hTR_m91_124_37_37_15_15_0]
  exact hTR_m91_124_37_37_15_15_1
private theorem hPK_m91_124_37_37_15_15_0 : pluckerChunk 124 37 37 15 161 15 19 cML_m91_124_37_37_15_15 rIL_m91_124_37_37_15_15 368 40 158 0 0 = (533083, 10271228) := by decide +kernel
private theorem hPK_m91_124_37_37_15_15_1 : pluckerChunk 124 37 37 15 161 15 19 cML_m91_124_37_37_15_15 rIL_m91_124_37_37_15_15 368 40 118 533083 10271228 = (1473833, 48642001) := by decide +kernel
private theorem hPK_m91_124_37_37_15_15_2 : pluckerChunk 124 37 37 15 161 15 19 cML_m91_124_37_37_15_15 rIL_m91_124_37_37_15_15 368 40 78 1473833 48642001 = (1826708, 76099333) := by decide +kernel
private theorem hPK_m91_124_37_37_15_15_3 : pluckerChunk 124 37 37 15 161 15 19 cML_m91_124_37_37_15_15 rIL_m91_124_37_37_15_15 368 40 38 1826708 76099333 = (1833929, 76889171) := by decide +kernel
private theorem hPK_m91_124_37_37_15_15_4 : pluckerChunk 124 37 37 15 161 15 19 cML_m91_124_37_37_15_15 rIL_m91_124_37_37_15_15 368 38 0 1833929 76889171 = (1833929, 76889171) := by decide +kernel
theorem hPK_m91_124_37_37_15_15 : pluckerUGFast 124 37 37 15 161 15 = (1833929, 76889171) := by
  apply pluckerUGFast_of_chunk hMF_m91_124_37_37_15_15 hsB_m91_124_37_37_15_15 hML_m91_124_37_37_15_15 hRL_m91_124_37_37_15_15
  rw [show 37 + 161 = 40 + 158 by decide, pluckerChunk_add, Nat.zero_add, hPK_m91_124_37_37_15_15_0]
  rw [show 158 = 40 + 118 by decide, pluckerChunk_add, Nat.zero_add, hPK_m91_124_37_37_15_15_1]
  rw [show 118 = 40 + 78 by decide, pluckerChunk_add, Nat.zero_add, hPK_m91_124_37_37_15_15_2]
  rw [show 78 = 40 + 38 by decide, pluckerChunk_add, Nat.zero_add, hPK_m91_124_37_37_15_15_3]
  exact hPK_m91_124_37_37_15_15_4

private def cML_m76_104_31_31_13_13 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_m76_104_31_31_13_13 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256]
private theorem hMF_m76_104_31_31_13_13 : cFastB 31 31 13 135 31 31 = 266 := by decide +kernel
private theorem hsB_m76_104_31_31_13_13 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem hML_m76_104_31_31_13_13 : buildCMid 31 31 13 135 (nmin (104 + 1) 31) 0 = cML_m76_104_31_31_13_13 := by decide +kernel
private theorem hRL_m76_104_31_31_13_13 : buildRInf 13 266 200 1 = rIL_m76_104_31_31_13_13 := by decide +kernel
theorem hTS_m76_104_31_31_13_13 : triStatsFast 104 31 31 13 = (23807, 1416317, 470729) := by decide +kernel
private theorem hTR_m76_104_31_31_13_13_0 : triRankChunk 76 31 31 13 80 25 0 = 379991 := by decide +kernel
private theorem hTR_m76_104_31_31_13_13_1 : triRankChunk 76 31 31 13 25 0 379991 = 531072 := by decide +kernel
theorem hTR_m76_104_31_31_13_13 : triRankFastB 76 104 31 31 13 = 531072 := by
  apply triRankFastB_of_chunk
  rw [show 104 + 1 = 80 + 25 by decide, triRankChunk_add, Nat.zero_add, hTR_m76_104_31_31_13_13_0]
  exact hTR_m76_104_31_31_13_13_1
private theorem hPK_m76_104_31_31_13_13_0 : pluckerChunk 104 31 31 13 135 13 16 cML_m76_104_31_31_13_13 rIL_m76_104_31_31_13_13 266 40 126 0 0 = (384164, 7098648) := by decide +kernel
private theorem hPK_m76_104_31_31_13_13_1 : pluckerChunk 104 31 31 13 135 13 16 cML_m76_104_31_31_13_13 rIL_m76_104_31_31_13_13 266 40 86 384164 7098648 = (848684, 27108548) := by decide +kernel
private theorem hPK_m76_104_31_31_13_13_2 : pluckerChunk 104 31 31 13 135 13 16 cML_m76_104_31_31_13_13 rIL_m76_104_31_31_13_13 266 40 46 848684 27108548 = (925884, 32919210) := by decide +kernel
private theorem hPK_m76_104_31_31_13_13_3 : pluckerChunk 104 31 31 13 135 13 16 cML_m76_104_31_31_13_13 rIL_m76_104_31_31_13_13 266 40 6 925884 32919210 = (925884, 32919210) := by decide +kernel
private theorem hPK_m76_104_31_31_13_13_4 : pluckerChunk 104 31 31 13 135 13 16 cML_m76_104_31_31_13_13 rIL_m76_104_31_31_13_13 266 6 0 925884 32919210 = (925884, 32919210) := by decide +kernel
theorem hPK_m76_104_31_31_13_13 : pluckerUGFast 104 31 31 13 135 13 = (925884, 32919210) := by
  apply pluckerUGFast_of_chunk hMF_m76_104_31_31_13_13 hsB_m76_104_31_31_13_13 hML_m76_104_31_31_13_13 hRL_m76_104_31_31_13_13
  rw [show 31 + 135 = 40 + 126 by decide, pluckerChunk_add, Nat.zero_add, hPK_m76_104_31_31_13_13_0]
  rw [show 126 = 40 + 86 by decide, pluckerChunk_add, Nat.zero_add, hPK_m76_104_31_31_13_13_1]
  rw [show 86 = 40 + 46 by decide, pluckerChunk_add, Nat.zero_add, hPK_m76_104_31_31_13_13_2]
  rw [show 46 = 40 + 6 by decide, pluckerChunk_add, Nat.zero_add, hPK_m76_104_31_31_13_13_3]
  exact hPK_m76_104_31_31_13_13_4

private def cML_m69_94_28_28_12_5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 155, 166, 176, 185, 193, 200, 206, 211, 215, 218, 220]
private def rIL_m69_94_28_28_12_5 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195, 211]
private theorem hMF_m69_94_28_28_12_5 : cFastB 28 28 12 122 28 28 = 221 := by decide +kernel
private theorem hsB_m69_94_28_28_12_5 : Nat.sqrt 221 = 14 := by decide +kernel
private theorem hML_m69_94_28_28_12_5 : buildCMid 28 28 12 122 (nmin (94 + 1) 28) 0 = cML_m69_94_28_28_12_5 := by decide +kernel
private theorem hRL_m69_94_28_28_12_5 : buildRInf 5 221 200 1 = rIL_m69_94_28_28_12_5 := by decide +kernel
theorem hTS_m69_94_28_28_12_5 : triStatsFast 94 28 28 12 = (17901, 962455, 320138) := by decide +kernel
private theorem hTR_m69_94_28_28_12_5_0 : triRankChunk 69 28 28 12 80 15 0 = 325594 := by decide +kernel
private theorem hTR_m69_94_28_28_12_5_1 : triRankChunk 69 28 28 12 15 0 325594 = 365153 := by decide +kernel
theorem hTR_m69_94_28_28_12_5 : triRankFastB 69 94 28 28 12 = 365153 := by
  apply triRankFastB_of_chunk
  rw [show 94 + 1 = 80 + 15 by decide, triRankChunk_add, Nat.zero_add, hTR_m69_94_28_28_12_5_0]
  exact hTR_m69_94_28_28_12_5_1
private theorem hPK_m69_94_28_28_12_5_0 : pluckerChunk 94 28 28 12 122 5 14 cML_m69_94_28_28_12_5 rIL_m69_94_28_28_12_5 221 40 110 0 0 = (343330, 3716237) := by decide +kernel
private theorem hPK_m69_94_28_28_12_5_1 : pluckerChunk 94 28 28 12 122 5 14 cML_m69_94_28_28_12_5 rIL_m69_94_28_28_12_5 221 40 70 343330 3716237 = (717495, 17044689) := by decide +kernel
private theorem hPK_m69_94_28_28_12_5_2 : pluckerChunk 94 28 28 12 122 5 14 cML_m69_94_28_28_12_5 rIL_m69_94_28_28_12_5 221 40 30 717495 17044689 = (775855, 20971324) := by decide +kernel
private theorem hPK_m69_94_28_28_12_5_3 : pluckerChunk 94 28 28 12 122 5 14 cML_m69_94_28_28_12_5 rIL_m69_94_28_28_12_5 221 30 0 775855 20971324 = (775855, 20971324) := by decide +kernel
theorem hPK_m69_94_28_28_12_5 : pluckerUGFast 94 28 28 12 122 5 = (775855, 20971324) := by
  apply pluckerUGFast_of_chunk hMF_m69_94_28_28_12_5 hsB_m69_94_28_28_12_5 hML_m69_94_28_28_12_5 hRL_m69_94_28_28_12_5
  rw [show 28 + 122 = 40 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_m69_94_28_28_12_5_0]
  rw [show 110 = 40 + 70 by decide, pluckerChunk_add, Nat.zero_add, hPK_m69_94_28_28_12_5_1]
  rw [show 70 = 40 + 30 by decide, pluckerChunk_add, Nat.zero_add, hPK_m69_94_28_28_12_5_2]
  exact hPK_m69_94_28_28_12_5_3

private def cML_m63_86_26_26_12_12 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 129, 140, 150, 159, 167, 174, 180, 185, 189, 192, 194]
private def rIL_m63_86_26_26_12_12 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186]
private theorem hMF_m63_86_26_26_12_12 : cFastB 26 26 12 112 26 26 = 195 := by decide +kernel
private theorem hsB_m63_86_26_26_12_12 : Nat.sqrt 195 = 13 := by decide +kernel
private theorem hML_m63_86_26_26_12_12 : buildCMid 26 26 12 112 (nmin (86 + 1) 26) 0 = cML_m63_86_26_26_12_12 := by decide +kernel
private theorem hRL_m63_86_26_26_12_12 : buildRInf 12 195 200 1 = rIL_m63_86_26_26_12_12 := by decide +kernel
theorem hTS_m63_86_26_26_12_12 : triStatsFast 86 26 26 12 = (14430, 711100, 240864) := by decide +kernel
private theorem hTR_m63_86_26_26_12_12_0 : triRankChunk 63 26 26 12 80 7 0 = 262726 := by decide +kernel
private theorem hTR_m63_86_26_26_12_12_1 : triRankChunk 63 26 26 12 7 0 262726 = 267640 := by decide +kernel
theorem hTR_m63_86_26_26_12_12 : triRankFastB 63 86 26 26 12 = 267640 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 80 + 7 by decide, triRankChunk_add, Nat.zero_add, hTR_m63_86_26_26_12_12_0]
  exact hTR_m63_86_26_26_12_12_1
private theorem hPK_m63_86_26_26_12_12_0 : pluckerChunk 86 26 26 12 112 12 13 cML_m63_86_26_26_12_12 rIL_m63_86_26_26_12_12 195 40 98 0 0 = (250100, 4734154) := by decide +kernel
private theorem hPK_m63_86_26_26_12_12_1 : pluckerChunk 86 26 26 12 112 12 13 cML_m63_86_26_26_12_12 rIL_m63_86_26_26_12_12 195 40 58 250100 4734154 = (443521, 13282674) := by decide +kernel
private theorem hPK_m63_86_26_26_12_12_2 : pluckerChunk 86 26 26 12 112 12 13 cML_m63_86_26_26_12_12 rIL_m63_86_26_26_12_12 195 40 18 443521 13282674 = (447116, 13549000) := by decide +kernel
private theorem hPK_m63_86_26_26_12_12_3 : pluckerChunk 86 26 26 12 112 12 13 cML_m63_86_26_26_12_12 rIL_m63_86_26_26_12_12 195 18 0 447116 13549000 = (447116, 13549000) := by decide +kernel
theorem hPK_m63_86_26_26_12_12 : pluckerUGFast 86 26 26 12 112 12 = (447116, 13549000) := by
  apply pluckerUGFast_of_chunk hMF_m63_86_26_26_12_12 hsB_m63_86_26_26_12_12 hML_m63_86_26_26_12_12 hRL_m63_86_26_26_12_12
  rw [show 26 + 112 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_m63_86_26_26_12_12_0]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_m63_86_26_26_12_12_1]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_m63_86_26_26_12_12_2]
  exact hPK_m63_86_26_26_12_12_3

private def cML_m48_65_20_20_9_2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_m48_65_20_20_9_2 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112]
private theorem hMF_m48_65_20_20_9_2 : cFastB 20 20 9 85 20 20 = 120 := by decide +kernel
private theorem hsB_m48_65_20_20_9_2 : Nat.sqrt 120 = 10 := by decide +kernel
private theorem hML_m48_65_20_20_9_2 : buildCMid 20 20 9 85 (nmin (65 + 1) 20) 0 = cML_m48_65_20_20_9_2 := by decide +kernel
private theorem hRL_m48_65_20_20_9_2 : buildRInf 2 120 200 1 = rIL_m48_65_20_20_9_2 := by decide +kernel
theorem hTS_m48_65_20_20_9_2 : triStatsFast 65 20 20 9 = (6720, 250790, 85780) := by decide +kernel
private theorem hTR_m48_65_20_20_9_2_0 : triRankChunk 48 20 20 9 66 0 0 = 96121 := by decide +kernel
theorem hTR_m48_65_20_20_9_2 : triRankFastB 48 65 20 20 9 = 96121 := by
  apply triRankFastB_of_chunk
  exact hTR_m48_65_20_20_9_2_0
private theorem hPK_m48_65_20_20_9_2_0 : pluckerChunk 65 20 20 9 85 2 10 cML_m48_65_20_20_9_2 rIL_m48_65_20_20_9_2 120 40 65 0 0 = (149255, 1447514) := by decide +kernel
private theorem hPK_m48_65_20_20_9_2_1 : pluckerChunk 65 20 20 9 85 2 10 cML_m48_65_20_20_9_2 rIL_m48_65_20_20_9_2 120 40 25 149255 1447514 = (219815, 3826331) := by decide +kernel
private theorem hPK_m48_65_20_20_9_2_2 : pluckerChunk 65 20 20 9 85 2 10 cML_m48_65_20_20_9_2 rIL_m48_65_20_20_9_2 120 25 0 219815 3826331 = (219815, 3826331) := by decide +kernel
theorem hPK_m48_65_20_20_9_2 : pluckerUGFast 65 20 20 9 85 2 = (219815, 3826331) := by
  apply pluckerUGFast_of_chunk hMF_m48_65_20_20_9_2 hsB_m48_65_20_20_9_2 hML_m48_65_20_20_9_2 hRL_m48_65_20_20_9_2
  rw [show 20 + 85 = 40 + 65 by decide, pluckerChunk_add, Nat.zero_add, hPK_m48_65_20_20_9_2_0]
  rw [show 65 = 40 + 25 by decide, pluckerChunk_add, Nat.zero_add, hPK_m48_65_20_20_9_2_1]
  exact hPK_m48_65_20_20_9_2_2

end Koala7039
