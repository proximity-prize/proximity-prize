import ProximityPrize.SubmissionLower.MiddleBanks7000Core

set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 27000000
set_option maxRecDepth 24000

namespace Koala7039
open Koala7000.MiddleBanks
def cell12 : WindowCert :=
  { lo := 2341, hi := 2600
    ones := ![
    ⟨216, 294, 95, 95, 44, 4, 122089⟩,
    ⟨216, 294, 95, 95, 44, 4, 122089⟩,
    ⟨216, 294, 95, 95, 44, 4, 122089⟩,
    ⟨216, 294, 95, 95, 44, 4, 122089⟩,
    ⟨216, 294, 95, 95, 44, 4, 122089⟩,
    ⟨216, 294, 95, 95, 44, 4, 122089⟩,
    ⟨274, 372, 121, 121, 55, 8, 138380⟩,
    ⟨274, 372, 121, 121, 55, 8, 138380⟩,
    ⟨273, 372, 120, 120, 56, 8, 243398⟩,
    ⟨270, 367, 119, 119, 55, 2, 1188⟩]
    h0 := ⟨62, 84, 29, 28, 13, 1, 75⟩
    h1 := ⟨62, 84, 29, 28, 13, 1, 75⟩
    mI := 0
    skI := ⟨62, 189, 60, 60, 27, 191, 2⟩
    mT := 0
    skT := ⟨62, 189, 60, 60, 27, 191, 2⟩
    mU := 0
    skU := ⟨62, 189, 60, 60, 27, 191, 2⟩
  }

private def cML_o4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1080, 1125, 1170, 1215, 1260, 1305, 1350, 1394, 1437, 1479, 1520, 1560, 1599, 1637, 1674, 1710, 1745, 1779, 1812, 1844, 1875, 1905, 1934, 1962, 1989, 2015, 2040, 2064, 2087, 2109, 2130, 2150, 2169, 2187, 2204, 2220, 2235, 2249, 2262, 2274, 2285, 2295, 2304, 2312, 2319, 2325, 2330, 2334, 2337, 2339]
private def rIL_o4 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166, 180, 195, 210, 226, 242, 259, 276, 294, 312, 331, 350, 370, 390, 411, 432, 454, 476, 499, 522, 546, 570, 595, 620, 646, 672, 699, 726, 754, 782, 811, 840, 870, 900, 931, 962, 994, 1026, 1059, 1092, 1126, 1160, 1195, 1230, 1266, 1302, 1339, 1376, 1414, 1452, 1491, 1530, 1570, 1610, 1651, 1692, 1734, 1776, 1819, 1862, 1906, 1950, 1995, 2040, 2086, 2132, 2179, 2226, 2274, 2322]
private theorem hMF_o4 : cFastB 95 95 44 389 95 95 = 2340 := by decide +kernel
private theorem hsB_o4 : Nat.sqrt 2340 = 48 := by decide +kernel
private theorem hML_o4 : buildCMid 95 95 44 389 (nmin (294 + 1) 95) 0 = cML_o4 := by decide +kernel
private theorem hRL_o4 : buildRInf 4 2340 200 1 = rIL_o4 := by decide +kernel
private theorem hTS_o4 : triStatsFast 294 95 95 44 = (579150, 98428980, 35572110) := by decide +kernel
private theorem hTR_o4_0 : triRankChunk 216 95 95 44 80 215 0 = 1211364 := by decide +kernel
private theorem hTR_o4_1 : triRankChunk 216 95 95 44 80 135 1211364 = 10060104 := by decide +kernel
private theorem hTR_o4_2 : triRankChunk 216 95 95 44 80 55 10060104 = 31069334 := by decide +kernel
private theorem hTR_o4_3 : triRankChunk 216 95 95 44 55 0 31069334 = 36166704 := by decide +kernel
private theorem hTR_o4 : triRankFastB 216 294 95 95 44 = 36166704 := by
  apply triRankFastB_of_chunk
  rw [show 294 + 1 = 80 + 215 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_0]
  rw [show 215 = 80 + 135 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_1]
  rw [show 135 = 80 + 55 by decide, triRankChunk_add, Nat.zero_add, hTR_o4_2]
  exact hTR_o4_3
private theorem hPK_o4_0 : pluckerChunk 294 95 95 44 389 4 48 cML_o4 rIL_o4 2340 40 444 0 0 = (1621151, 12964698) := by decide +kernel
private theorem hPK_o4_1 : pluckerChunk 294 95 95 44 389 4 48 cML_o4 rIL_o4 2340 40 404 1621151 12964698 = (11461591, 130676808) := by decide +kernel
private theorem hPK_o4_2 : pluckerChunk 294 95 95 44 389 4 48 cML_o4 rIL_o4 2340 40 364 11461591 130676808 = (31739440, 520967092) := by decide +kernel
private theorem hPK_o4_3 : pluckerChunk 294 95 95 44 389 4 48 cML_o4 rIL_o4 2340 40 324 31739440 520967092 = (50813762, 1346145655) := by decide +kernel
private theorem hPK_o4_4 : pluckerChunk 294 95 95 44 389 4 48 cML_o4 rIL_o4 2340 40 284 50813762 1346145655 = (66408315, 2590849479) := by decide +kernel
private theorem hPK_o4_5 : pluckerChunk 294 95 95 44 389 4 48 cML_o4 rIL_o4 2340 40 244 66408315 2590849479 = (78262955, 4006455559) := by decide +kernel
private theorem hPK_o4_6 : pluckerChunk 294 95 95 44 389 4 48 cML_o4 rIL_o4 2340 40 204 78262955 4006455559 = (86373595, 5294032839) := by decide +kernel
private theorem hPK_o4_7 : pluckerChunk 294 95 95 44 389 4 48 cML_o4 rIL_o4 2340 40 164 86373595 5294032839 = (90773310, 6161318761) := by decide +kernel
private theorem hPK_o4_8 : pluckerChunk 294 95 95 44 389 4 48 cML_o4 rIL_o4 2340 40 124 90773310 6161318761 = (92097020, 6470897242) := by decide +kernel
private theorem hPK_o4_9 : pluckerChunk 294 95 95 44 389 4 48 cML_o4 rIL_o4 2340 40 84 92097020 6470897242 = (92144894, 6483788624) := by decide +kernel
private theorem hPK_o4_10 : pluckerChunk 294 95 95 44 389 4 48 cML_o4 rIL_o4 2340 40 44 92144894 6483788624 = (92144894, 6483788624) := by decide +kernel
private theorem hPK_o4_11 : pluckerChunk 294 95 95 44 389 4 48 cML_o4 rIL_o4 2340 40 4 92144894 6483788624 = (92144894, 6483788624) := by decide +kernel
private theorem hPK_o4_12 : pluckerChunk 294 95 95 44 389 4 48 cML_o4 rIL_o4 2340 4 0 92144894 6483788624 = (92144894, 6483788624) := by decide +kernel
private theorem hPK_o4 : pluckerUGFast 294 95 95 44 389 4 = (92144894, 6483788624) := by
  apply pluckerUGFast_of_chunk hMF_o4 hsB_o4 hML_o4 hRL_o4
  rw [show 95 + 389 = 40 + 444 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_0]
  rw [show 444 = 40 + 404 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_1]
  rw [show 404 = 40 + 364 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_2]
  rw [show 364 = 40 + 324 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_3]
  rw [show 324 = 40 + 284 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_4]
  rw [show 284 = 40 + 244 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_5]
  rw [show 244 = 40 + 204 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_6]
  rw [show 204 = 40 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_7]
  rw [show 164 = 40 + 124 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_8]
  rw [show 124 = 40 + 84 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_9]
  rw [show 84 = 40 + 44 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_10]
  rw [show 44 = 40 + 4 by decide, pluckerChunk_add, Nat.zero_add, hPK_o4_11]
  exact hPK_o4_12
private theorem row_o4_ok : rowCheck cell12.lo cell12.hi 1 (cell12.ones 4) = true := by
  change rowCheck 2341 2600 1 ⟨216, 294, 95, 95, 44, 4, 122089⟩ = true
  exact rowCheck_of_vals hTS_o4 hTR_o4 hPK_o4 (by decide +kernel)

private def cML_o6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1652, 1708, 1764, 1820, 1876, 1932, 1988, 2044, 2100, 2156, 2212, 2267, 2321, 2374, 2426, 2477, 2527, 2576, 2624, 2671, 2717, 2762, 2806, 2849, 2891, 2932, 2972, 3011, 3049, 3086, 3122, 3157, 3191, 3224, 3256, 3287, 3317, 3346, 3374, 3401, 3427, 3452, 3476, 3499, 3521, 3542, 3562, 3581, 3599, 3616, 3632, 3647, 3661, 3674, 3686, 3697, 3707, 3716, 3724, 3731, 3737, 3742, 3746, 3749, 3751]
private def rIL_o6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198, 3256, 3314, 3373, 3432, 3492, 3552, 3613, 3674, 3736]
private theorem hMF_o6 : cFastB 121 121 55 493 121 121 = 3752 := by decide +kernel
private theorem hsB_o6 : Nat.sqrt 3752 = 61 := by decide +kernel
private theorem hML_o6 : buildCMid 121 121 55 493 (nmin (372 + 1) 121) 0 = cML_o6 := by decide +kernel
private theorem hRL_o6 : buildRInf 8 3752 200 1 = rIL_o6 := by decide +kernel
private theorem hTS_o6 : triStatsFast 372 121 121 55 = (1172500, 252361396, 91652792) := by decide +kernel
private theorem hTR_o6_0 : triRankChunk 274 121 121 55 50 323 0 = 421200 := by decide +kernel
private theorem hTR_o6_1 : triRankChunk 274 121 121 55 50 273 421200 = 3085325 := by decide +kernel
private theorem hTR_o6_2 : triRankChunk 274 121 121 55 50 223 3085325 = 10516320 := by decide +kernel
private theorem hTR_o6_3 : triRankChunk 274 121 121 55 50 173 10516320 = 25226732 := by decide +kernel
private theorem hTR_o6_4 : triRankChunk 274 121 121 55 50 123 25226732 = 48961058 := by decide +kernel
private theorem hTR_o6_5 : triRankChunk 274 121 121 55 50 73 48961058 = 78363158 := by decide +kernel
private theorem hTR_o6_6 : triRankChunk 274 121 121 55 50 23 78363158 = 92415412 := by decide +kernel
private theorem hTR_o6_7 : triRankChunk 274 121 121 55 23 0 92415412 = 93007662 := by decide +kernel
private theorem hTR_o6 : triRankFastB 274 372 121 121 55 = 93007662 := by
  apply triRankFastB_of_chunk
  rw [show 372 + 1 = 50 + 323 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_0]
  rw [show 323 = 50 + 273 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_1]
  rw [show 273 = 50 + 223 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_2]
  rw [show 223 = 50 + 173 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_3]
  rw [show 173 = 50 + 123 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_4]
  rw [show 123 = 50 + 73 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_5]
  rw [show 73 = 50 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_o6_6]
  exact hTR_o6_7
private theorem hPK_o6_0 : pluckerChunk 372 121 121 55 493 8 61 cML_o6 rIL_o6 3752 28 586 0 0 = (751425, 8256776) := by decide +kernel
private theorem hPK_o6_1 : pluckerChunk 372 121 121 55 493 8 61 cML_o6 rIL_o6 3752 28 558 751425 8256776 = (5369843, 71634030) := by decide +kernel
private theorem hPK_o6_2 : pluckerChunk 372 121 121 55 493 8 61 cML_o6 rIL_o6 3752 28 530 5369843 71634030 = (16991646, 267103951) := by decide +kernel
private theorem hPK_o6_3 : pluckerChunk 372 121 121 55 493 8 61 cML_o6 rIL_o6 3752 28 502 16991646 267103951 = (38189791, 692184228) := by decide +kernel
private theorem hPK_o6_4 : pluckerChunk 372 121 121 55 493 8 61 cML_o6 rIL_o6 3752 28 474 38189791 692184228 = (67705844, 1455084439) := by decide +kernel
private theorem hPK_o6_5 : pluckerChunk 372 121 121 55 493 8 61 cML_o6 rIL_o6 3752 28 446 67705844 1455084439 = (96147786, 2647209354) := by decide +kernel
private theorem hPK_o6_6 : pluckerChunk 372 121 121 55 493 8 61 cML_o6 rIL_o6 3752 28 418 96147786 2647209354 = (122218137, 4318051745) := by decide +kernel
private theorem hPK_o6_7 : pluckerChunk 372 121 121 55 493 8 61 cML_o6 rIL_o6 3752 28 390 122218137 4318051745 = (145510578, 6420764438) := by decide +kernel
private theorem hPK_o6_8 : pluckerChunk 372 121 121 55 493 8 61 cML_o6 rIL_o6 3752 28 362 145510578 6420764438 = (165872486, 8824858270) := by decide +kernel
private theorem hPK_o6_9 : pluckerChunk 372 121 121 55 493 8 61 cML_o6 rIL_o6 3752 28 334 165872486 8824858270 = (183292826, 11367615046) := by decide +kernel
private theorem hPK_o6_10 : pluckerChunk 372 121 121 55 493 8 61 cML_o6 rIL_o6 3752 28 306 183292826 11367615046 = (197771598, 13884306958) := by decide +kernel
private theorem hPK_o6_11 : pluckerChunk 372 121 121 55 493 8 61 cML_o6 rIL_o6 3752 28 278 197771598 13884306958 = (209308802, 16210206198) := by decide +kernel
private theorem hPK_o6_12 : pluckerChunk 372 121 121 55 493 8 61 cML_o6 rIL_o6 3752 28 250 209308802 16210206198 = (217904438, 18180584958) := by decide +kernel
private theorem hPK_o6_13 : pluckerChunk 372 121 121 55 493 8 61 cML_o6 rIL_o6 3752 28 222 217904438 18180584958 = (223590937, 19639514698) := by decide +kernel
private theorem hPK_o6_14 : pluckerChunk 372 121 121 55 493 8 61 cML_o6 rIL_o6 3752 28 194 223590937 19639514698 = (226673786, 20514355307) := by decide +kernel
private theorem hPK_o6_15 : pluckerChunk 372 121 121 55 493 8 61 cML_o6 rIL_o6 3752 28 166 226673786 20514355307 = (227800359, 20865549617) := by decide +kernel
private theorem hPK_o6_16 : pluckerChunk 372 121 121 55 493 8 61 cML_o6 rIL_o6 3752 28 138 227800359 20865549617 = (227924477, 20907761272) := by decide +kernel
private theorem hPK_o6_17 : pluckerChunk 372 121 121 55 493 8 61 cML_o6 rIL_o6 3752 28 110 227924477 20907761272 = (227924477, 20907761272) := by decide +kernel
private theorem hPK_o6_18 : pluckerChunk 372 121 121 55 493 8 61 cML_o6 rIL_o6 3752 28 82 227924477 20907761272 = (227924477, 20907761272) := by decide +kernel
private theorem hPK_o6_19 : pluckerChunk 372 121 121 55 493 8 61 cML_o6 rIL_o6 3752 28 54 227924477 20907761272 = (227924477, 20907761272) := by decide +kernel
private theorem hPK_o6_20 : pluckerChunk 372 121 121 55 493 8 61 cML_o6 rIL_o6 3752 28 26 227924477 20907761272 = (227924477, 20907761272) := by decide +kernel
private theorem hPK_o6_21 : pluckerChunk 372 121 121 55 493 8 61 cML_o6 rIL_o6 3752 26 0 227924477 20907761272 = (227924477, 20907761272) := by decide +kernel
private theorem hPK_o6 : pluckerUGFast 372 121 121 55 493 8 = (227924477, 20907761272) := by
  apply pluckerUGFast_of_chunk hMF_o6 hsB_o6 hML_o6 hRL_o6
  rw [show 121 + 493 = 28 + 586 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_0]
  rw [show 586 = 28 + 558 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_1]
  rw [show 558 = 28 + 530 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_2]
  rw [show 530 = 28 + 502 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_3]
  rw [show 502 = 28 + 474 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_4]
  rw [show 474 = 28 + 446 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_5]
  rw [show 446 = 28 + 418 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_6]
  rw [show 418 = 28 + 390 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_7]
  rw [show 390 = 28 + 362 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_8]
  rw [show 362 = 28 + 334 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_9]
  rw [show 334 = 28 + 306 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_10]
  rw [show 306 = 28 + 278 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_11]
  rw [show 278 = 28 + 250 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_12]
  rw [show 250 = 28 + 222 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_13]
  rw [show 222 = 28 + 194 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_14]
  rw [show 194 = 28 + 166 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_15]
  rw [show 166 = 28 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_16]
  rw [show 138 = 28 + 110 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_17]
  rw [show 110 = 28 + 82 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_18]
  rw [show 82 = 28 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_19]
  rw [show 54 = 28 + 26 by decide, pluckerChunk_add, Nat.zero_add, hPK_o6_20]
  exact hPK_o6_21
private theorem row_o6_ok : rowCheck cell12.lo cell12.hi 1 (cell12.ones 6) = true := by
  change rowCheck 2341 2600 1 ⟨274, 372, 121, 121, 55, 8, 138380⟩ = true
  exact rowCheck_of_vals hTS_o6 hTR_o6 hPK_o6 (by decide +kernel)

private def cML_o8 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1653, 1710, 1767, 1824, 1881, 1938, 1995, 2052, 2109, 2165, 2220, 2274, 2327, 2379, 2430, 2480, 2529, 2577, 2624, 2670, 2715, 2759, 2802, 2844, 2885, 2925, 2964, 3002, 3039, 3075, 3110, 3144, 3177, 3209, 3240, 3270, 3299, 3327, 3354, 3380, 3405, 3429, 3452, 3474, 3495, 3515, 3534, 3552, 3569, 3585, 3600, 3614, 3627, 3639, 3650, 3660, 3669, 3677, 3684, 3690, 3695, 3699, 3702, 3704]
private def rIL_o8 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948, 981, 1014, 1048, 1082, 1117, 1152, 1188, 1224, 1261, 1298, 1336, 1374, 1413, 1452, 1492, 1532, 1573, 1614, 1656, 1698, 1741, 1784, 1828, 1872, 1917, 1962, 2008, 2054, 2101, 2148, 2196, 2244, 2293, 2342, 2392, 2442, 2493, 2544, 2596, 2648, 2701, 2754, 2808, 2862, 2917, 2972, 3028, 3084, 3141, 3198, 3256, 3314, 3373, 3432, 3492, 3552, 3613, 3674]
private theorem hMF_o8 : cFastB 120 120 56 492 120 120 = 3705 := by decide +kernel
private theorem hsB_o8 : Nat.sqrt 3705 = 60 := by decide +kernel
private theorem hML_o8 : buildCMid 120 120 56 492 (nmin (372 + 1) 120) 0 = cML_o8 := by decide +kernel
private theorem hRL_o8 : buildRInf 8 3705 200 1 = rIL_o8 := by decide +kernel
private theorem hTS_o8 : triStatsFast 372 120 120 56 = (1159665, 249334150, 90085612) := by decide +kernel
private theorem hTR_o8_0 : triRankChunk 273 120 120 56 50 323 0 = 379148 := by decide +kernel
private theorem hTR_o8_1 : triRankChunk 273 120 120 56 50 273 379148 = 2910484 := by decide +kernel
private theorem hTR_o8_2 : triRankChunk 273 120 120 56 50 223 2910484 = 10098487 := by decide +kernel
private theorem hTR_o8_3 : triRankChunk 273 120 120 56 50 173 10098487 = 24444014 := by decide +kernel
private theorem hTR_o8_4 : triRankChunk 273 120 120 56 50 123 24444014 = 47695815 := by decide +kernel
private theorem hTR_o8_5 : triRankChunk 273 120 120 56 50 73 47695815 = 76734266 := by decide +kernel
private theorem hTR_o8_6 : triRankChunk 273 120 120 56 50 23 76734266 = 90740885 := by decide +kernel
private theorem hTR_o8_7 : triRankChunk 273 120 120 56 23 0 90740885 = 91330835 := by decide +kernel
private theorem hTR_o8 : triRankFastB 273 372 120 120 56 = 91330835 := by
  apply triRankFastB_of_chunk
  rw [show 372 + 1 = 50 + 323 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_0]
  rw [show 323 = 50 + 273 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_1]
  rw [show 273 = 50 + 223 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_2]
  rw [show 223 = 50 + 173 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_3]
  rw [show 173 = 50 + 123 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_4]
  rw [show 123 = 50 + 73 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_5]
  rw [show 73 = 50 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_o8_6]
  exact hTR_o8_7
private theorem hPK_o8_0 : pluckerChunk 372 120 120 56 492 8 60 cML_o8 rIL_o8 3705 28 584 0 0 = (751425, 8256776) := by decide +kernel
private theorem hPK_o8_1 : pluckerChunk 372 120 120 56 492 8 60 cML_o8 rIL_o8 3705 28 556 751425 8256776 = (5369843, 71634030) := by decide +kernel
private theorem hPK_o8_2 : pluckerChunk 372 120 120 56 492 8 60 cML_o8 rIL_o8 3705 28 528 5369843 71634030 = (16991646, 267103951) := by decide +kernel
private theorem hPK_o8_3 : pluckerChunk 372 120 120 56 492 8 60 cML_o8 rIL_o8 3705 28 500 16991646 267103951 = (38189791, 692184228) := by decide +kernel
private theorem hPK_o8_4 : pluckerChunk 372 120 120 56 492 8 60 cML_o8 rIL_o8 3705 28 472 38189791 692184228 = (67476124, 1454761359) := by decide +kernel
private theorem hPK_o8_5 : pluckerChunk 372 120 120 56 492 8 60 cML_o8 rIL_o8 3705 28 444 67476124 1454761359 = (95557712, 2645957628) := by decide +kernel
private theorem hPK_o8_6 : pluckerChunk 372 120 120 56 492 8 60 cML_o8 rIL_o8 3705 28 416 95557712 2645957628 = (121269036, 4314004626) := by decide +kernel
private theorem hPK_o8_7 : pluckerChunk 372 120 120 56 492 8 60 cML_o8 rIL_o8 3705 28 388 121269036 4314004626 = (144220923, 6407967310) := by decide +kernel
private theorem hPK_o8_8 : pluckerChunk 372 120 120 56 492 8 60 cML_o8 rIL_o8 3705 28 360 144220923 6407967310 = (164276413, 8795680750) := by decide +kernel
private theorem hPK_o8_9 : pluckerChunk 372 120 120 56 492 8 60 cML_o8 rIL_o8 3705 28 332 164276413 8795680750 = (181427183, 11315992110) := by decide +kernel
private theorem hPK_o8_10 : pluckerChunk 372 120 120 56 492 8 60 cML_o8 rIL_o8 3705 28 304 181427183 11315992110 = (195673233, 13806237070) := by decide +kernel
private theorem hPK_o8_11 : pluckerChunk 372 120 120 56 492 8 60 cML_o8 rIL_o8 3705 28 276 195673233 13806237070 = (207014563, 16103751310) := by decide +kernel
private theorem hPK_o8_12 : pluckerChunk 372 120 120 56 492 8 60 cML_o8 rIL_o8 3705 28 248 207014563 16103751310 = (215451173, 18045870510) := by decide +kernel
private theorem hPK_o8_13 : pluckerChunk 372 120 120 56 492 8 60 cML_o8 rIL_o8 3705 28 220 215451173 18045870510 = (221015494, 19478761698) := by decide +kernel
private theorem hPK_o8_14 : pluckerChunk 372 120 120 56 492 8 60 cML_o8 rIL_o8 3705 28 192 221015494 19478761698 = (224013013, 20332152114) := by decide +kernel
private theorem hPK_o8_15 : pluckerChunk 372 120 120 56 492 8 60 cML_o8 rIL_o8 3705 28 164 224013013 20332152114 = (225091104, 20669189892) := by decide +kernel
private theorem hPK_o8_16 : pluckerChunk 372 120 120 56 492 8 60 cML_o8 rIL_o8 3705 28 136 225091104 20669189892 = (225202963, 20707326827) := by decide +kernel
private theorem hPK_o8_17 : pluckerChunk 372 120 120 56 492 8 60 cML_o8 rIL_o8 3705 28 108 225202963 20707326827 = (225202963, 20707326827) := by decide +kernel
private theorem hPK_o8_18 : pluckerChunk 372 120 120 56 492 8 60 cML_o8 rIL_o8 3705 28 80 225202963 20707326827 = (225202963, 20707326827) := by decide +kernel
private theorem hPK_o8_19 : pluckerChunk 372 120 120 56 492 8 60 cML_o8 rIL_o8 3705 28 52 225202963 20707326827 = (225202963, 20707326827) := by decide +kernel
private theorem hPK_o8_20 : pluckerChunk 372 120 120 56 492 8 60 cML_o8 rIL_o8 3705 28 24 225202963 20707326827 = (225202963, 20707326827) := by decide +kernel
private theorem hPK_o8_21 : pluckerChunk 372 120 120 56 492 8 60 cML_o8 rIL_o8 3705 24 0 225202963 20707326827 = (225202963, 20707326827) := by decide +kernel
private theorem hPK_o8 : pluckerUGFast 372 120 120 56 492 8 = (225202963, 20707326827) := by
  apply pluckerUGFast_of_chunk hMF_o8 hsB_o8 hML_o8 hRL_o8
  rw [show 120 + 492 = 28 + 584 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_0]
  rw [show 584 = 28 + 556 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_1]
  rw [show 556 = 28 + 528 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_2]
  rw [show 528 = 28 + 500 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_3]
  rw [show 500 = 28 + 472 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_4]
  rw [show 472 = 28 + 444 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_5]
  rw [show 444 = 28 + 416 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_6]
  rw [show 416 = 28 + 388 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_7]
  rw [show 388 = 28 + 360 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_8]
  rw [show 360 = 28 + 332 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_9]
  rw [show 332 = 28 + 304 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_10]
  rw [show 304 = 28 + 276 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_11]
  rw [show 276 = 28 + 248 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_12]
  rw [show 248 = 28 + 220 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_13]
  rw [show 220 = 28 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_14]
  rw [show 192 = 28 + 164 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_15]
  rw [show 164 = 28 + 136 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_16]
  rw [show 136 = 28 + 108 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_17]
  rw [show 108 = 28 + 80 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_18]
  rw [show 80 = 28 + 52 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_19]
  rw [show 52 = 28 + 24 by decide, pluckerChunk_add, Nat.zero_add, hPK_o8_20]
  exact hPK_o8_21
private theorem row_o8_ok : rowCheck cell12.lo cell12.hi 1 (cell12.ones 8) = true := by
  change rowCheck 2341 2600 1 ⟨273, 372, 120, 120, 56, 8, 243398⟩ = true
  exact rowCheck_of_vals hTS_o8 hTR_o8 hPK_o8 (by decide +kernel)

private def cML_o9 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 435, 465, 496, 528, 561, 595, 630, 666, 703, 741, 780, 820, 861, 903, 946, 990, 1035, 1081, 1128, 1176, 1225, 1275, 1326, 1378, 1431, 1485, 1540, 1596, 1652, 1708, 1764, 1820, 1876, 1932, 1988, 2044, 2100, 2155, 2209, 2262, 2314, 2365, 2415, 2464, 2512, 2559, 2605, 2650, 2694, 2737, 2779, 2820, 2860, 2899, 2937, 2974, 3010, 3045, 3079, 3112, 3144, 3175, 3205, 3234, 3262, 3289, 3315, 3340, 3364, 3387, 3409, 3430, 3450, 3469, 3487, 3504, 3520, 3535, 3549, 3562, 3574, 3585, 3595, 3604, 3612, 3619, 3625, 3630, 3634, 3637, 3639]
private def rIL_o9 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280, 297, 315, 333, 352, 371, 391, 411, 432, 453, 475, 497, 520, 543, 567, 591, 616, 641, 667, 693, 720, 747, 775, 803, 832, 861, 891, 921, 952, 983, 1015, 1047, 1080, 1113, 1147, 1181, 1216, 1251, 1287, 1323, 1360, 1397, 1435, 1473, 1512, 1551, 1591, 1631, 1672, 1713, 1755, 1797, 1840, 1883, 1927, 1971, 2016, 2061, 2107, 2153, 2200, 2247, 2295, 2343, 2392, 2441, 2491, 2541, 2592, 2643, 2695, 2747, 2800, 2853, 2907, 2961, 3016, 3071, 3127, 3183, 3240, 3297, 3355, 3413, 3472, 3531, 3591]
private theorem hMF_o9 : cFastB 119 119 55 486 119 119 = 3640 := by decide +kernel
private theorem hsB_o9 : Nat.sqrt 3640 = 60 := by decide +kernel
private theorem hML_o9 : buildCMid 119 119 55 486 (nmin (367 + 1) 119) 0 = cML_o9 := by decide +kernel
private theorem hRL_o9 : buildRInf 2 3640 200 1 = rIL_o9 := by decide +kernel
private theorem hTS_o9 : triStatsFast 367 119 119 55 = (1122940, 238350840, 86436840) := by decide +kernel
private theorem hTR_o9_0 : triRankChunk 270 119 119 55 50 318 0 = 399704 := by decide +kernel
private theorem hTR_o9_1 : triRankChunk 270 119 119 55 50 268 399704 = 2988676 := by decide +kernel
private theorem hTR_o9_2 : triRankChunk 270 119 119 55 50 218 2988676 = 10253688 := by decide +kernel
private theorem hTR_o9_3 : triRankChunk 270 119 119 55 50 168 10253688 = 24662218 := by decide +kernel
private theorem hTR_o9_4 : triRankChunk 270 119 119 55 50 118 24662218 = 47868662 := by decide +kernel
private theorem hTR_o9_5 : triRankChunk 270 119 119 55 50 68 47868662 = 75734587 := by decide +kernel
private theorem hTR_o9_6 : triRankChunk 270 119 119 55 50 18 75734587 = 87393509 := by decide +kernel
private theorem hTR_o9_7 : triRankChunk 270 119 119 55 18 0 87393509 = 87686774 := by decide +kernel
private theorem hTR_o9 : triRankFastB 270 367 119 119 55 = 87686774 := by
  apply triRankFastB_of_chunk
  rw [show 367 + 1 = 50 + 318 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_0]
  rw [show 318 = 50 + 268 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_1]
  rw [show 268 = 50 + 218 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_2]
  rw [show 218 = 50 + 168 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_3]
  rw [show 168 = 50 + 118 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_4]
  rw [show 118 = 50 + 68 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_5]
  rw [show 68 = 50 + 18 by decide, triRankChunk_add, Nat.zero_add, hTR_o9_6]
  exact hTR_o9_7
private theorem hPK_o9_0 : pluckerChunk 367 119 119 55 486 2 60 cML_o9 rIL_o9 3640 28 577 0 0 = (753560, 3758856) := by decide +kernel
private theorem hPK_o9_1 : pluckerChunk 367 119 119 55 486 2 60 cML_o9 rIL_o9 3640 28 549 753560 3758856 = (5385677, 39530595) := by decide +kernel
private theorem hPK_o9_2 : pluckerChunk 367 119 119 55 486 2 60 cML_o9 rIL_o9 3640 28 521 5385677 39530595 = (17043719, 165655646) := by decide +kernel
private theorem hPK_o9_3 : pluckerChunk 367 119 119 55 486 2 60 cML_o9 rIL_o9 3640 28 493 17043719 165655646 = (38311619, 464502991) := by decide +kernel
private theorem hPK_o9_4 : pluckerChunk 367 119 119 55 486 2 60 cML_o9 rIL_o9 3640 28 465 38311619 464502991 = (67399846, 1033922296) := by decide +kernel
private theorem hPK_o9_5 : pluckerChunk 367 119 119 55 486 2 60 cML_o9 rIL_o9 3640 28 437 67399846 1033922296 = (95469408, 1968493729) := by decide +kernel
private theorem hPK_o9_6 : pluckerChunk 367 119 119 55 486 2 60 cML_o9 rIL_o9 3640 28 409 95469408 1968493729 = (121501802, 3343791726) := by decide +kernel
private theorem hPK_o9_7 : pluckerChunk 367 119 119 55 486 2 60 cML_o9 rIL_o9 3640 28 381 121501802 3343791726 = (144977205, 5164481014) := by decide +kernel
private theorem hPK_o9_8 : pluckerChunk 367 119 119 55 486 2 60 cML_o9 rIL_o9 3640 28 353 144977205 5164481014 = (165639818, 7333809705) := by decide +kernel
private theorem hPK_o9_9 : pluckerChunk 367 119 119 55 486 2 60 cML_o9 rIL_o9 3640 28 325 165639818 7333809705 = (183448854, 9699935621) := by decide +kernel
private theorem hPK_o9_10 : pluckerChunk 367 119 119 55 486 2 60 cML_o9 rIL_o9 3640 28 297 183448854 9699935621 = (198404130, 12103077313) := by decide +kernel
private theorem hPK_o9_11 : pluckerChunk 367 119 119 55 486 2 60 cML_o9 rIL_o9 3640 28 269 198404130 12103077313 = (210505646, 14383424221) := by decide +kernel
private theorem hPK_o9_12 : pluckerChunk 367 119 119 55 486 2 60 cML_o9 rIL_o9 3640 28 241 210505646 14383424221 = (219753402, 16381165785) := by decide +kernel
private theorem hPK_o9_13 : pluckerChunk 367 119 119 55 486 2 60 cML_o9 rIL_o9 3640 28 213 219753402 16381165785 = (226165663, 17941233577) := by decide +kernel
private theorem hPK_o9_14 : pluckerChunk 367 119 119 55 486 2 60 cML_o9 rIL_o9 3640 28 185 226165663 17941233577 = (229943297, 18962225130) := by decide +kernel
private theorem hPK_o9_15 : pluckerChunk 367 119 119 55 486 2 60 cML_o9 rIL_o9 3640 28 157 229943297 18962225130 = (231591195, 19452676060) := by decide +kernel
private theorem hPK_o9_16 : pluckerChunk 367 119 119 55 486 2 60 cML_o9 rIL_o9 3640 28 129 231591195 19452676060 = (231921581, 19560365574) := by decide +kernel
private theorem hPK_o9_17 : pluckerChunk 367 119 119 55 486 2 60 cML_o9 rIL_o9 3640 28 101 231921581 19560365574 = (231922667, 19560754284) := by decide +kernel
private theorem hPK_o9_18 : pluckerChunk 367 119 119 55 486 2 60 cML_o9 rIL_o9 3640 28 73 231922667 19560754284 = (231922667, 19560754284) := by decide +kernel
private theorem hPK_o9_19 : pluckerChunk 367 119 119 55 486 2 60 cML_o9 rIL_o9 3640 28 45 231922667 19560754284 = (231922667, 19560754284) := by decide +kernel
private theorem hPK_o9_20 : pluckerChunk 367 119 119 55 486 2 60 cML_o9 rIL_o9 3640 28 17 231922667 19560754284 = (231922667, 19560754284) := by decide +kernel
private theorem hPK_o9_21 : pluckerChunk 367 119 119 55 486 2 60 cML_o9 rIL_o9 3640 17 0 231922667 19560754284 = (231922667, 19560754284) := by decide +kernel
private theorem hPK_o9 : pluckerUGFast 367 119 119 55 486 2 = (231922667, 19560754284) := by
  apply pluckerUGFast_of_chunk hMF_o9 hsB_o9 hML_o9 hRL_o9
  rw [show 119 + 486 = 28 + 577 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_0]
  rw [show 577 = 28 + 549 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_1]
  rw [show 549 = 28 + 521 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_2]
  rw [show 521 = 28 + 493 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_3]
  rw [show 493 = 28 + 465 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_4]
  rw [show 465 = 28 + 437 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_5]
  rw [show 437 = 28 + 409 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_6]
  rw [show 409 = 28 + 381 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_7]
  rw [show 381 = 28 + 353 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_8]
  rw [show 353 = 28 + 325 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_9]
  rw [show 325 = 28 + 297 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_10]
  rw [show 297 = 28 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_11]
  rw [show 269 = 28 + 241 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_12]
  rw [show 241 = 28 + 213 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_13]
  rw [show 213 = 28 + 185 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_14]
  rw [show 185 = 28 + 157 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_15]
  rw [show 157 = 28 + 129 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_16]
  rw [show 129 = 28 + 101 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_17]
  rw [show 101 = 28 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_18]
  rw [show 73 = 28 + 45 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_19]
  rw [show 45 = 28 + 17 by decide, pluckerChunk_add, Nat.zero_add, hPK_o9_20]
  exact hPK_o9_21
private theorem row_o9_ok : rowCheck cell12.lo cell12.hi 1 (cell12.ones 9) = true := by
  change rowCheck 2341 2600 1 ⟨270, 367, 119, 119, 55, 2, 1188⟩ = true
  exact rowCheck_of_vals hTS_o9 hTR_o9 hPK_o9 (by decide +kernel)

private def cML_h0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 160, 172, 183, 193, 202, 210, 217, 223, 228, 232, 235]
private def rIL_h0 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222]
private theorem hMF_h0 : cFastB 29 28 13 113 28 29 = 237 := by decide +kernel
private theorem hsB_h0 : Nat.sqrt 237 = 15 := by decide +kernel
private theorem hML_h0 : buildCMid 29 28 13 113 (nmin (84 + 1) 28) 0 = cML_h0 := by decide +kernel
private theorem hRL_h0 : buildRInf 1 237 200 1 = rIL_h0 := by decide +kernel
private theorem hTS_h0 : triStatsFast 84 29 28 13 = (16723, 818412, 309078) := by decide +kernel
private theorem hTR_h0_0 : triRankChunk 62 29 28 13 80 5 0 = 299735 := by decide +kernel
private theorem hTR_h0_1 : triRankChunk 62 29 28 13 5 0 299735 = 301800 := by decide +kernel
private theorem hTR_h0 : triRankFastB 62 84 29 28 13 = 301800 := by
  apply triRankFastB_of_chunk
  rw [show 84 + 1 = 80 + 5 by decide, triRankChunk_add, Nat.zero_add, hTR_h0_0]
  exact hTR_h0_1
private theorem hPK_h0_0 : pluckerChunk 84 29 28 13 113 1 15 cML_h0 rIL_h0 237 40 102 0 0 = (330254, 1951238) := by decide +kernel
private theorem hPK_h0_1 : pluckerChunk 84 29 28 13 113 1 15 cML_h0 rIL_h0 237 40 62 330254 1951238 = (716589, 12208895) := by decide +kernel
private theorem hPK_h0_2 : pluckerChunk 84 29 28 13 113 1 15 cML_h0 rIL_h0 237 40 22 716589 12208895 = (774179, 15526518) := by decide +kernel
private theorem hPK_h0_3 : pluckerChunk 84 29 28 13 113 1 15 cML_h0 rIL_h0 237 22 0 774179 15526518 = (774179, 15526518) := by decide +kernel
private theorem hPK_h0 : pluckerUGFast 84 29 28 13 113 1 = (774179, 15526518) := by
  apply pluckerUGFast_of_chunk hMF_h0 hsB_h0 hML_h0 hRL_h0
  rw [show 29 + 113 = 40 + 102 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_0]
  rw [show 102 = 40 + 62 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_1]
  rw [show 62 = 40 + 22 by decide, pluckerChunk_add, Nat.zero_add, hPK_h0_2]
  exact hPK_h0_3
private theorem row_h0_ok : rowCheck cell12.lo cell12.hi 2 (cell12.h0) = true := by
  change rowCheck 2341 2600 2 ⟨62, 84, 29, 28, 13, 1, 75⟩ = true
  exact rowCheck_of_vals hTS_h0 hTR_h0 hPK_h0 (by decide +kernel)

theorem window12_ok : windowCheck cell12 = true :=
  windowCheck_of_rows (by decide) (by decide) (by decide)
    row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o4_ok row_o6_ok row_o6_ok row_o8_ok row_o9_ok
    row_h0_ok row_h0_ok

private def cML_z0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 601, 627, 652, 676, 699, 721, 742, 762, 781, 799, 816, 832, 847, 861, 874, 886, 897, 907, 916, 924, 931, 937, 942, 946, 949, 951]
private def rIL_z0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253, 272, 292, 312, 333, 354, 376, 398, 421, 444, 468, 492, 517, 542, 568, 594, 621, 648, 676, 704, 733, 762, 792, 822, 853, 884, 916, 948]
private theorem hMF_z0 : cFastB 60 60 27 249 60 60 = 952 := by decide +kernel
private theorem hsB_z0 : Nat.sqrt 952 = 30 := by decide +kernel
private theorem hML_z0 : buildCMid 60 60 27 249 (nmin (189 + 1) 60) 0 = cML_z0 := by decide +kernel
private theorem hRL_z0 : buildRInf 8 952 200 1 = rIL_z0 := by decide +kernel
private theorem hPK_z0_0 : pluckerChunk 189 60 60 27 249 8 30 cML_z0 rIL_z0 952 40 269 0 0 = (972601, 11684251) := by decide +kernel
private theorem hPK_z0_1 : pluckerChunk 189 60 60 27 249 8 30 cML_z0 rIL_z0 952 40 229 972601 11684251 = (5610058, 99640850) := by decide +kernel
private theorem hPK_z0_2 : pluckerChunk 189 60 60 27 249 8 30 cML_z0 rIL_z0 952 40 189 5610058 99640850 = (9822026, 303016662) := by decide +kernel
private theorem hPK_z0_3 : pluckerChunk 189 60 60 27 249 8 30 cML_z0 rIL_z0 952 40 149 9822026 303016662 = (12515626, 538584182) := by decide +kernel
private theorem hPK_z0_4 : pluckerChunk 189 60 60 27 249 8 30 cML_z0 rIL_z0 952 40 109 12515626 538584182 = (13693676, 686113218) := by decide +kernel
private theorem hPK_z0_5 : pluckerChunk 189 60 60 27 249 8 30 cML_z0 rIL_z0 952 40 69 13693676 686113218 = (13812596, 704899453) := by decide +kernel
private theorem hPK_z0_6 : pluckerChunk 189 60 60 27 249 8 30 cML_z0 rIL_z0 952 40 29 13812596 704899453 = (13812596, 704899453) := by decide +kernel
private theorem hPK_z0_7 : pluckerChunk 189 60 60 27 249 8 30 cML_z0 rIL_z0 952 29 0 13812596 704899453 = (13812596, 704899453) := by decide +kernel
private theorem hPK_z0 : pluckerUGFast 189 60 60 27 249 8 = (13812596, 704899453) := by
  apply pluckerUGFast_of_chunk hMF_z0 hsB_z0 hML_z0 hRL_z0
  rw [show 60 + 249 = 40 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_0]
  rw [show 269 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_1]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_2]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_3]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_4]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_5]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_z0_6]
  exact hPK_z0_7
private def cML_v0 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 546, 574, 601, 627, 652, 676, 699, 721, 742, 762, 781, 799, 816, 832, 847, 861, 874, 886, 897, 907, 916, 924, 931, 937, 942, 946, 949, 951]
private def rIL_v0 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867, 919]
private theorem hMF_v0 : cFastB 60 60 27 249 60 60 = 952 := by decide +kernel
private theorem hsB_v0 : Nat.sqrt 952 = 30 := by decide +kernel
private theorem hML_v0 : buildCMid 60 60 27 249 (nmin (189 + 1) 60) 0 = cML_v0 := by decide +kernel
private theorem hRL_v0 : buildRInf 49 952 200 1 = rIL_v0 := by decide +kernel
private theorem hTS_v0 : triStatsFast 189 60 60 27 = (152320, 16602166, 5887532) := by decide +kernel
private theorem hTR_v0_0 : triRankChunk 139 60 60 27 80 110 0 = 779068 := by decide +kernel
private theorem hTR_v0_1 : triRankChunk 139 60 60 27 80 30 779068 = 5583340 := by decide +kernel
private theorem hTR_v0_2 : triRankChunk 139 60 60 27 30 0 5583340 = 6164459 := by decide +kernel
private theorem hTR_v0 : triRankFastB 139 189 60 60 27 = 6164459 := by
  apply triRankFastB_of_chunk
  rw [show 189 + 1 = 80 + 110 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_0]
  rw [show 110 = 80 + 30 by decide, triRankChunk_add, Nat.zero_add, hTR_v0_1]
  exact hTR_v0_2
private theorem hPK_v0_0 : pluckerChunk 189 60 60 27 249 49 30 cML_v0 rIL_v0 952 40 269 0 0 = (728651, 38638143) := by decide +kernel
private theorem hPK_v0_1 : pluckerChunk 189 60 60 27 249 49 30 cML_v0 rIL_v0 952 40 229 728651 38638143 = (3979089, 238615411) := by decide +kernel
private theorem hPK_v0_2 : pluckerChunk 189 60 60 27 249 49 30 cML_v0 rIL_v0 952 40 189 3979089 238615411 = (6406649, 468921731) := by decide +kernel
private theorem hPK_v0_3 : pluckerChunk 189 60 60 27 249 49 30 cML_v0 rIL_v0 952 40 149 6406649 468921731 = (7321009, 590222726) := by decide +kernel
private theorem hPK_v0_4 : pluckerChunk 189 60 60 27 249 49 30 cML_v0 rIL_v0 952 40 109 7321009 590222726 = (7351233, 595272728) := by decide +kernel
private theorem hPK_v0_5 : pluckerChunk 189 60 60 27 249 49 30 cML_v0 rIL_v0 952 40 69 7351233 595272728 = (7351233, 595272728) := by decide +kernel
private theorem hPK_v0_6 : pluckerChunk 189 60 60 27 249 49 30 cML_v0 rIL_v0 952 40 29 7351233 595272728 = (7351233, 595272728) := by decide +kernel
private theorem hPK_v0_7 : pluckerChunk 189 60 60 27 249 49 30 cML_v0 rIL_v0 952 29 0 7351233 595272728 = (7351233, 595272728) := by decide +kernel
private theorem hPK_v0 : pluckerUGFast 189 60 60 27 249 49 = (7351233, 595272728) := by
  apply pluckerUGFast_of_chunk hMF_v0 hsB_v0 hML_v0 hRL_v0
  rw [show 60 + 249 = 40 + 269 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_0]
  rw [show 269 = 40 + 229 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_1]
  rw [show 229 = 40 + 189 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_2]
  rw [show 189 = 40 + 149 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_3]
  rw [show 149 = 40 + 109 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_4]
  rw [show 109 = 40 + 69 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_5]
  rw [show 69 = 40 + 29 by decide, pluckerChunk_add, Nat.zero_add, hPK_v0_6]
  exact hPK_v0_7

theorem proof12stage0 :
    skewCheck cell12.lo cell12.hi 25000 8 ⟨139, 189, 60, 60, 27, 49, 147⟩ = true := by
  change skewCheck 2341 2600 25000 8 ⟨139, 189, 60, 60, 27, 49, 147⟩ = true
  exact skewCheck_of_vals hTS_v0 hTR_v0 hPK_z0 hPK_v0 (by decide +kernel)

private def cML_z1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_z1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366, 391, 416, 442, 468, 495, 522, 550, 578, 607, 636, 666, 696, 727, 758, 790, 822, 855, 888]
private theorem hMF_z1 : cFastB 58 58 27 240 58 58 = 896 := by decide +kernel
private theorem hsB_z1 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem hML_z1 : buildCMid 58 58 27 240 (nmin (182 + 1) 58) 0 = cML_z1 := by decide +kernel
private theorem hRL_z1 : buildRInf 12 896 200 1 = rIL_z1 := by decide +kernel
private theorem hPK_z1_0 : pluckerChunk 182 58 58 27 240 12 29 cML_z1 rIL_z1 896 40 258 0 0 = (907151, 14529226) := by decide +kernel
private theorem hPK_z1_1 : pluckerChunk 182 58 58 27 240 12 29 cML_z1 rIL_z1 896 40 218 907151 14529226 = (5013494, 113961070) := by decide +kernel
private theorem hPK_z1_2 : pluckerChunk 182 58 58 27 240 12 29 cML_z1 rIL_z1 896 40 178 5013494 113961070 = (8457366, 309328724) := by decide +kernel
private theorem hPK_z1_3 : pluckerChunk 182 58 58 27 240 12 29 cML_z1 rIL_z1 896 40 138 8457366 309328724 = (10467806, 502086244) := by decide +kernel
private theorem hPK_z1_4 : pluckerChunk 182 58 58 27 240 12 29 cML_z1 rIL_z1 896 40 98 10467806 502086244 = (11091395, 584568240) := by decide +kernel
private theorem hPK_z1_5 : pluckerChunk 182 58 58 27 240 12 29 cML_z1 rIL_z1 896 40 58 11091395 584568240 = (11101162, 586189577) := by decide +kernel
private theorem hPK_z1_6 : pluckerChunk 182 58 58 27 240 12 29 cML_z1 rIL_z1 896 40 18 11101162 586189577 = (11101162, 586189577) := by decide +kernel
private theorem hPK_z1_7 : pluckerChunk 182 58 58 27 240 12 29 cML_z1 rIL_z1 896 18 0 11101162 586189577 = (11101162, 586189577) := by decide +kernel
private theorem hPK_z1 : pluckerUGFast 182 58 58 27 240 12 = (11101162, 586189577) := by
  apply pluckerUGFast_of_chunk hMF_z1 hsB_z1 hML_z1 hRL_z1
  rw [show 58 + 240 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_0]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_1]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_2]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_3]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_4]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_5]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_z1_6]
  exact hPK_z1_7
private def cML_v1 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 325, 351, 378, 406, 434, 462, 490, 518, 545, 571, 596, 620, 643, 665, 686, 706, 725, 743, 760, 776, 791, 805, 818, 830, 841, 851, 860, 868, 875, 881, 886, 890, 893, 895]
private def rIL_v1 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432, 469, 507, 547, 588, 631, 675, 721, 768, 817, 867]
private theorem hMF_v1 : cFastB 58 58 27 240 58 58 = 896 := by decide +kernel
private theorem hsB_v1 : Nat.sqrt 896 = 29 := by decide +kernel
private theorem hML_v1 : buildCMid 58 58 27 240 (nmin (182 + 1) 58) 0 = cML_v1 := by decide +kernel
private theorem hRL_v1 : buildRInf 36 896 200 1 = rIL_v1 := by decide +kernel
private theorem hTS_v1 : triStatsFast 182 58 58 27 = (137984, 14489888, 5166756) := by decide +kernel
private theorem hTR_v1_0 : triRankChunk 134 58 58 27 80 103 0 = 770563 := by decide +kernel
private theorem hTR_v1_1 : triRankChunk 134 58 58 27 80 23 770563 = 5118651 := by decide +kernel
private theorem hTR_v1_2 : triRankChunk 134 58 58 27 23 0 5118651 = 5388901 := by decide +kernel
private theorem hTR_v1 : triRankFastB 134 182 58 58 27 = 5388901 := by
  apply triRankFastB_of_chunk
  rw [show 182 + 1 = 80 + 103 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_0]
  rw [show 103 = 80 + 23 by decide, triRankChunk_add, Nat.zero_add, hTR_v1_1]
  exact hTR_v1_2
private theorem hPK_v1_0 : pluckerChunk 182 58 58 27 240 36 29 cML_v1 rIL_v1 896 40 258 0 0 = (764351, 30592714) := by decide +kernel
private theorem hPK_v1_1 : pluckerChunk 182 58 58 27 240 36 29 cML_v1 rIL_v1 896 40 218 764351 30592714 = (4081276, 194102176) := by decide +kernel
private theorem hPK_v1_2 : pluckerChunk 182 58 58 27 240 36 29 cML_v1 rIL_v1 896 40 178 4081276 194102176 = (6555676, 401050776) := by decide +kernel
private theorem hPK_v1_3 : pluckerChunk 182 58 58 27 240 36 29 cML_v1 rIL_v1 896 40 138 6555676 401050776 = (7598877, 528146046) := by decide +kernel
private theorem hPK_v1_4 : pluckerChunk 182 58 58 27 240 36 29 cML_v1 rIL_v1 896 40 98 7598877 528146046 = (7662797, 538081081) := by decide +kernel
private theorem hPK_v1_5 : pluckerChunk 182 58 58 27 240 36 29 cML_v1 rIL_v1 896 40 58 7662797 538081081 = (7662797, 538081081) := by decide +kernel
private theorem hPK_v1_6 : pluckerChunk 182 58 58 27 240 36 29 cML_v1 rIL_v1 896 40 18 7662797 538081081 = (7662797, 538081081) := by decide +kernel
private theorem hPK_v1_7 : pluckerChunk 182 58 58 27 240 36 29 cML_v1 rIL_v1 896 18 0 7662797 538081081 = (7662797, 538081081) := by decide +kernel
private theorem hPK_v1 : pluckerUGFast 182 58 58 27 240 36 = (7662797, 538081081) := by
  apply pluckerUGFast_of_chunk hMF_v1 hsB_v1 hML_v1 hRL_v1
  rw [show 58 + 240 = 40 + 258 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_0]
  rw [show 258 = 40 + 218 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_1]
  rw [show 218 = 40 + 178 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_2]
  rw [show 178 = 40 + 138 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_3]
  rw [show 138 = 40 + 98 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_4]
  rw [show 98 = 40 + 58 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_5]
  rw [show 58 = 40 + 18 by decide, pluckerChunk_add, Nat.zero_add, hPK_v1_6]
  exact hPK_v1_7

theorem proof12stage1 :
    skewCheck cell12.lo cell12.hi 25000 12 ⟨134, 182, 58, 58, 27, 36, 145⟩ = true := by
  change skewCheck 2341 2600 25000 12 ⟨134, 182, 58, 58, 27, 36, 145⟩ = true
  exact skewCheck_of_vals hTS_v1 hTR_v1 hPK_z1 hPK_v1 (by decide +kernel)

private def cML_z2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 467, 489, 510, 530, 549, 567, 584, 600, 615, 629, 642, 654, 665, 675, 684, 692, 699, 705, 710, 714, 717, 719]
private def rIL_z2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543, 576, 609, 643, 677, 712]
private theorem hMF_z2 : cFastB 52 52 23 220 52 52 = 720 := by decide +kernel
private theorem hsB_z2 : Nat.sqrt 720 = 26 := by decide +kernel
private theorem hML_z2 : buildCMid 52 52 23 220 (nmin (168 + 1) 52) 0 = cML_z2 := by decide +kernel
private theorem hRL_z2 : buildRInf 18 720 200 1 = rIL_z2 := by decide +kernel
private theorem hPK_z2_0 : pluckerChunk 168 52 52 23 220 18 26 cML_z2 rIL_z2 720 40 232 0 0 = (788151, 17357352) := by decide +kernel
private theorem hPK_z2_1 : pluckerChunk 168 52 52 23 220 18 26 cML_z2 rIL_z2 720 40 192 788151 17357352 = (3737372, 116875416) := by decide +kernel
private theorem hPK_z2_2 : pluckerChunk 168 52 52 23 220 18 26 cML_z2 rIL_z2 720 40 152 3737372 116875416 = (5788532, 261136656) := by decide +kernel
private theorem hPK_z2_3 : pluckerChunk 168 52 52 23 220 18 26 cML_z2 rIL_z2 720 40 112 5788532 261136656 = (6688317, 358748628) := by decide +kernel
private theorem hPK_z2_4 : pluckerChunk 168 52 52 23 220 18 26 cML_z2 rIL_z2 720 40 72 6688317 358748628 = (6755369, 368219780) := by decide +kernel
private theorem hPK_z2_5 : pluckerChunk 168 52 52 23 220 18 26 cML_z2 rIL_z2 720 40 32 6755369 368219780 = (6755369, 368219780) := by decide +kernel
private theorem hPK_z2_6 : pluckerChunk 168 52 52 23 220 18 26 cML_z2 rIL_z2 720 32 0 6755369 368219780 = (6755369, 368219780) := by decide +kernel
private theorem hPK_z2 : pluckerUGFast 168 52 52 23 220 18 = (6755369, 368219780) := by
  apply pluckerUGFast_of_chunk hMF_z2 hsB_z2 hML_z2 hRL_z2
  rw [show 52 + 220 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_0]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_1]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_2]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_3]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_4]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_z2_5]
  exact hPK_z2_6
private def cML_v2 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 253, 276, 300, 324, 348, 372, 396, 420, 444, 467, 489, 510, 530, 549, 567, 584, 600, 615, 629, 642, 654, 665, 675, 684, 692, 699, 705, 710, 714, 717, 719]
private def rIL_v2 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 396, 429, 463, 497, 532, 567, 603, 639, 676, 713]
private theorem hMF_v2 : cFastB 52 52 23 220 52 52 = 720 := by decide +kernel
private theorem hsB_v2 : Nat.sqrt 720 = 26 := by decide +kernel
private theorem hML_v2 : buildCMid 52 52 23 220 (nmin (168 + 1) 52) 0 = cML_v2 := by decide +kernel
private theorem hRL_v2 : buildRInf 21 720 200 1 = rIL_v2 := by decide +kernel
private theorem hTS_v2 : triStatsFast 168 52 52 23 = (102960, 9942900, 3443660) := by decide +kernel
private theorem hTR_v2_0 : triRankChunk 123 52 52 23 80 89 0 = 644640 := by decide +kernel
private theorem hTR_v2_1 : triRankChunk 123 52 52 23 80 9 644640 = 3665289 := by decide +kernel
private theorem hTR_v2_2 : triRankChunk 123 52 52 23 9 0 3665289 = 3684594 := by decide +kernel
private theorem hTR_v2 : triRankFastB 123 168 52 52 23 = 3684594 := by
  apply triRankFastB_of_chunk
  rw [show 168 + 1 = 80 + 89 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_0]
  rw [show 89 = 80 + 9 by decide, triRankChunk_add, Nat.zero_add, hTR_v2_1]
  exact hTR_v2_2
private theorem hPK_v2_0 : pluckerChunk 168 52 52 23 220 21 26 cML_v2 rIL_v2 720 40 232 0 0 = (770301, 19276038) := by decide +kernel
private theorem hPK_v2_1 : pluckerChunk 168 52 52 23 220 21 26 cML_v2 rIL_v2 720 40 192 770301 19276038 = (3633057, 124982344) := by decide +kernel
private theorem hPK_v2_2 : pluckerChunk 168 52 52 23 220 21 26 cML_v2 rIL_v2 720 40 152 3633057 124982344 = (5588097, 268940544) := by decide +kernel
private theorem hPK_v2_3 : pluckerChunk 168 52 52 23 220 21 26 cML_v2 rIL_v2 720 40 112 5588097 268940544 = (6392922, 358705222) := by decide +kernel
private theorem hPK_v2_4 : pluckerChunk 168 52 52 23 220 21 26 cML_v2 rIL_v2 720 40 72 6392922 358705222 = (6434062, 364648037) := by decide +kernel
private theorem hPK_v2_5 : pluckerChunk 168 52 52 23 220 21 26 cML_v2 rIL_v2 720 40 32 6434062 364648037 = (6434062, 364648037) := by decide +kernel
private theorem hPK_v2_6 : pluckerChunk 168 52 52 23 220 21 26 cML_v2 rIL_v2 720 32 0 6434062 364648037 = (6434062, 364648037) := by decide +kernel
private theorem hPK_v2 : pluckerUGFast 168 52 52 23 220 21 = (6434062, 364648037) := by
  apply pluckerUGFast_of_chunk hMF_v2 hsB_v2 hML_v2 hRL_v2
  rw [show 52 + 220 = 40 + 232 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_0]
  rw [show 232 = 40 + 192 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_1]
  rw [show 192 = 40 + 152 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_2]
  rw [show 152 = 40 + 112 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_3]
  rw [show 112 = 40 + 72 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_4]
  rw [show 72 = 40 + 32 by decide, pluckerChunk_add, Nat.zero_add, hPK_v2_5]
  exact hPK_v2_6

theorem proof12stage2 :
    skewCheck cell12.lo cell12.hi 25000 18 ⟨123, 168, 52, 52, 23, 21, 144⟩ = true := by
  change skewCheck 2341 2600 25000 18 ⟨123, 168, 52, 52, 23, 21, 144⟩ = true
  exact skewCheck_of_vals hTS_v2 hTR_v2 hPK_z2 hPK_v2 (by decide +kernel)

private def cML_z3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 377, 396, 414, 431, 447, 462, 476, 489, 501, 512, 522, 531, 539, 546, 552, 557, 561, 564, 566]
private def rIL_z3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553]
private theorem hMF_z3 : cFastB 46 46 20 195 46 46 = 567 := by decide +kernel
private theorem hsB_z3 : Nat.sqrt 567 = 23 := by decide +kernel
private theorem hML_z3 : buildCMid 46 46 20 195 (nmin (149 + 1) 46) 0 = cML_z3 := by decide +kernel
private theorem hRL_z3 : buildRInf 16 567 200 1 = rIL_z3 := by decide +kernel
private theorem hPK_z3_0 : pluckerChunk 149 46 46 20 195 16 23 cML_z3 rIL_z3 567 40 201 0 0 = (687001, 13760787) := by decide +kernel
private theorem hPK_z3_1 : pluckerChunk 149 46 46 20 195 16 23 cML_z3 rIL_z3 567 40 161 687001 13760787 = (2715760, 84707402) := by decide +kernel
private theorem hPK_z3_2 : pluckerChunk 149 46 46 20 195 16 23 cML_z3 rIL_z3 567 40 121 2715760 84707402 = (3891020, 170587922) := by decide +kernel
private theorem hPK_z3_3 : pluckerChunk 149 46 46 20 195 16 23 cML_z3 rIL_z3 567 40 81 3891020 170587922 = (4191800, 203111371) := by decide +kernel
private theorem hPK_z3_4 : pluckerChunk 149 46 46 20 195 16 23 cML_z3 rIL_z3 567 40 41 4191800 203111371 = (4191873, 203121979) := by decide +kernel
private theorem hPK_z3_5 : pluckerChunk 149 46 46 20 195 16 23 cML_z3 rIL_z3 567 40 1 4191873 203121979 = (4191873, 203121979) := by decide +kernel
private theorem hPK_z3_6 : pluckerChunk 149 46 46 20 195 16 23 cML_z3 rIL_z3 567 1 0 4191873 203121979 = (4191873, 203121979) := by decide +kernel
private theorem hPK_z3 : pluckerUGFast 149 46 46 20 195 16 = (4191873, 203121979) := by
  apply pluckerUGFast_of_chunk hMF_z3 hsB_z3 hML_z3 hRL_z3
  rw [show 46 + 195 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_0]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_1]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_2]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_3]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_4]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_z3_5]
  exact hPK_z3_6
private def cML_v3 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 231, 252, 273, 294, 315, 336, 357, 377, 396, 414, 431, 447, 462, 476, 489, 501, 512, 522, 531, 539, 546, 552, 557, 561, 564, 566]
private def rIL_v3 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511, 543]
private theorem hMF_v3 : cFastB 46 46 20 195 46 46 = 567 := by decide +kernel
private theorem hsB_v3 : Nat.sqrt 567 = 23 := by decide +kernel
private theorem hML_v3 : buildCMid 46 46 20 195 (nmin (149 + 1) 46) 0 = cML_v3 := by decide +kernel
private theorem hRL_v3 : buildRInf 18 567 200 1 = rIL_v3 := by decide +kernel
private theorem hTS_v3 : triStatsFast 149 46 46 20 = (72009, 6165180, 2125529) := by decide +kernel
private theorem hTR_v3_0 : triRankChunk 109 46 46 20 80 70 0 = 577941 := by decide +kernel
private theorem hTR_v3_1 : triRankChunk 109 46 46 20 70 0 577941 = 2284488 := by decide +kernel
private theorem hTR_v3 : triRankFastB 109 149 46 46 20 = 2284488 := by
  apply triRankFastB_of_chunk
  rw [show 149 + 1 = 80 + 70 by decide, triRankChunk_add, Nat.zero_add, hTR_v3_0]
  exact hTR_v3_1
private theorem hPK_v3_0 : pluckerChunk 149 46 46 20 195 18 23 cML_v3 rIL_v3 567 40 201 0 0 = (675101, 14873311) := by decide +kernel
private theorem hPK_v3_1 : pluckerChunk 149 46 46 20 195 18 23 cML_v3 rIL_v3 567 40 161 675101 14873311 = (2655393, 88382551) := by decide +kernel
private theorem hPK_v3_2 : pluckerChunk 149 46 46 20 195 18 23 cML_v3 rIL_v3 567 40 121 2655393 88382551 = (3779893, 173000631) := by decide +kernel
private theorem hPK_v3_3 : pluckerChunk 149 46 46 20 195 18 23 cML_v3 rIL_v3 567 40 81 3779893 173000631 = (4040903, 201664222) := by decide +kernel
private theorem hPK_v3_4 : pluckerChunk 149 46 46 20 195 18 23 cML_v3 rIL_v3 567 40 41 4040903 201664222 = (4040903, 201664222) := by decide +kernel
private theorem hPK_v3_5 : pluckerChunk 149 46 46 20 195 18 23 cML_v3 rIL_v3 567 40 1 4040903 201664222 = (4040903, 201664222) := by decide +kernel
private theorem hPK_v3_6 : pluckerChunk 149 46 46 20 195 18 23 cML_v3 rIL_v3 567 1 0 4040903 201664222 = (4040903, 201664222) := by decide +kernel
private theorem hPK_v3 : pluckerUGFast 149 46 46 20 195 18 = (4040903, 201664222) := by
  apply pluckerUGFast_of_chunk hMF_v3 hsB_v3 hML_v3 hRL_v3
  rw [show 46 + 195 = 40 + 201 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_0]
  rw [show 201 = 40 + 161 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_1]
  rw [show 161 = 40 + 121 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_2]
  rw [show 121 = 40 + 81 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_3]
  rw [show 81 = 40 + 41 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_4]
  rw [show 41 = 40 + 1 by decide, pluckerChunk_add, Nat.zero_add, hPK_v3_5]
  exact hPK_v3_6

theorem proof12stage3 :
    skewCheck cell12.lo cell12.hi 25000 16 ⟨109, 149, 46, 46, 20, 18, 146⟩ = true := by
  change skewCheck 2341 2600 25000 16 ⟨109, 149, 46, 46, 20, 18, 146⟩ = true
  exact skewCheck_of_vals hTS_v3 hTR_v3 hPK_z3 hPK_v3 (by decide +kernel)

private def cML_z4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 429, 447, 464, 480, 495, 509, 522, 534, 545, 555, 564, 572, 579, 585, 590, 594, 597, 599]
private def rIL_z4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 330, 360, 391, 422, 454, 486, 519, 552, 586]
private theorem hMF_z4 : cFastB 48 48 19 206 48 48 = 600 := by decide +kernel
private theorem hsB_z4 : Nat.sqrt 600 = 24 := by decide +kernel
private theorem hML_z4 : buildCMid 48 48 19 206 (nmin (158 + 1) 48) 0 = cML_z4 := by decide +kernel
private theorem hRL_z4 : buildRInf 19 600 200 1 = rIL_z4 := by decide +kernel
private theorem hPK_z4_0 : pluckerChunk 158 48 48 19 206 19 24 cML_z4 rIL_z4 600 40 214 0 0 = (722701, 16641924) := by decide +kernel
private theorem hPK_z4_1 : pluckerChunk 158 48 48 19 206 19 24 cML_z4 rIL_z4 600 40 174 722701 16641924 = (2987136, 100979819) := by decide +kernel
private theorem hPK_z4_2 : pluckerChunk 158 48 48 19 206 19 24 cML_z4 rIL_z4 600 40 134 2987136 100979819 = (4380936, 205719019) := by decide +kernel
private theorem hPK_z4_3 : pluckerChunk 158 48 48 19 206 19 24 cML_z4 rIL_z4 600 40 94 4380936 205719019 = (4826891, 255500894) := by decide +kernel
private theorem hPK_z4_4 : pluckerChunk 158 48 48 19 206 19 24 cML_z4 rIL_z4 600 40 54 4826891 255500894 = (4830171, 255980138) := by decide +kernel
private theorem hPK_z4_5 : pluckerChunk 158 48 48 19 206 19 24 cML_z4 rIL_z4 600 40 14 4830171 255980138 = (4830171, 255980138) := by decide +kernel
private theorem hPK_z4_6 : pluckerChunk 158 48 48 19 206 19 24 cML_z4 rIL_z4 600 14 0 4830171 255980138 = (4830171, 255980138) := by decide +kernel
private theorem hPK_z4 : pluckerUGFast 158 48 48 19 206 19 = (4830171, 255980138) := by
  apply pluckerUGFast_of_chunk hMF_z4 hsB_z4 hML_z4 hRL_z4
  rw [show 48 + 206 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_0]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_1]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_2]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_3]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_4]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_z4_5]
  exact hPK_z4_6
private def cML_v4 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 210, 230, 250, 270, 290, 310, 330, 350, 370, 390, 410, 429, 447, 464, 480, 495, 509, 522, 534, 545, 555, 564, 572, 579, 585, 590, 594, 597, 599]
private def rIL_v4 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404, 433, 462, 492, 522, 553, 584]
private theorem hMF_v4 : cFastB 48 48 19 206 48 48 = 600 := by decide +kernel
private theorem hsB_v4 : Nat.sqrt 600 = 24 := by decide +kernel
private theorem hML_v4 : buildCMid 48 48 19 206 (nmin (158 + 1) 48) 0 = cML_v4 := by decide +kernel
private theorem hRL_v4 : buildRInf 16 600 200 1 = rIL_v4 := by decide +kernel
private theorem hTS_v4 : triStatsFast 158 48 48 19 = (81000, 7338550, 2469050) := by decide +kernel
private theorem hTR_v4_0 : triRankChunk 116 48 48 19 80 79 0 = 577836 := by decide +kernel
private theorem hTR_v4_1 : triRankChunk 116 48 48 19 79 0 577836 = 2755611 := by decide +kernel
private theorem hTR_v4 : triRankFastB 116 158 48 48 19 = 2755611 := by
  apply triRankFastB_of_chunk
  rw [show 158 + 1 = 80 + 79 by decide, triRankChunk_add, Nat.zero_add, hTR_v4_0]
  exact hTR_v4_1
private theorem hPK_v4_0 : pluckerChunk 158 48 48 19 206 16 24 cML_v4 rIL_v4 600 40 214 0 0 = (740551, 14830338) := by decide +kernel
private theorem hPK_v4_1 : pluckerChunk 158 48 48 19 206 16 24 cML_v4 rIL_v4 600 40 174 740551 14830338 = (3080679, 94467815) := by decide +kernel
private theorem hPK_v4_2 : pluckerChunk 158 48 48 19 206 16 24 cML_v4 rIL_v4 600 40 134 3080679 94467815 = (4555079, 200400215) := by decide +kernel
private theorem hPK_v4_3 : pluckerChunk 158 48 48 19 206 16 24 cML_v4 rIL_v4 600 40 94 4555079 200400215 = (5076040, 257096437) := by decide +kernel
private theorem hPK_v4_4 : pluckerChunk 158 48 48 19 206 16 24 cML_v4 rIL_v4 600 40 54 5076040 257096437 = (5085859, 258490902) := by decide +kernel
private theorem hPK_v4_5 : pluckerChunk 158 48 48 19 206 16 24 cML_v4 rIL_v4 600 40 14 5085859 258490902 = (5085859, 258490902) := by decide +kernel
private theorem hPK_v4_6 : pluckerChunk 158 48 48 19 206 16 24 cML_v4 rIL_v4 600 14 0 5085859 258490902 = (5085859, 258490902) := by decide +kernel
private theorem hPK_v4 : pluckerUGFast 158 48 48 19 206 16 = (5085859, 258490902) := by
  apply pluckerUGFast_of_chunk hMF_v4 hsB_v4 hML_v4 hRL_v4
  rw [show 48 + 206 = 40 + 214 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_0]
  rw [show 214 = 40 + 174 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_1]
  rw [show 174 = 40 + 134 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_2]
  rw [show 134 = 40 + 94 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_3]
  rw [show 94 = 40 + 54 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_4]
  rw [show 54 = 40 + 14 by decide, pluckerChunk_add, Nat.zero_add, hPK_v4_5]
  exact hPK_v4_6

theorem proof12stage4 :
    skewCheck cell12.lo cell12.hi 25000 19 ⟨116, 158, 48, 48, 19, 16, 147⟩ = true := by
  change skewCheck 2341 2600 25000 19 ⟨116, 158, 48, 48, 19, 16, 147⟩ = true
  exact skewCheck_of_vals hTS_v4 hTR_v4 hPK_z4 hPK_v4 (by decide +kernel)

private def cML_z5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 360, 377, 393, 408, 422, 435, 447, 458, 468, 477, 485, 492, 498, 503, 507, 510, 512]
private def rIL_z5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 299, 328, 357, 387, 417, 448, 479, 511]
private theorem hMF_z5 : cFastB 44 44 18 189 44 44 = 513 := by decide +kernel
private theorem hsB_z5 : Nat.sqrt 513 = 22 := by decide +kernel
private theorem hML_z5 : buildCMid 44 44 18 189 (nmin (145 + 1) 44) 0 = cML_z5 := by decide +kernel
private theorem hRL_z5 : buildRInf 18 513 200 1 = rIL_z5 := by decide +kernel
private theorem hPK_z5_0 : pluckerChunk 145 44 44 18 189 18 22 cML_z5 rIL_z5 513 40 193 0 0 = (650958, 14345949) := by decide +kernel
private theorem hPK_z5_1 : pluckerChunk 145 44 44 18 189 18 22 cML_z5 rIL_z5 513 40 153 650958 14345949 = (2365609, 80474559) := by decide +kernel
private theorem hPK_z5_2 : pluckerChunk 145 44 44 18 189 18 22 cML_z5 rIL_z5 513 40 113 2365609 80474559 = (3280709, 150917339) := by decide +kernel
private theorem hPK_z5_3 : pluckerChunk 145 44 44 18 189 18 22 cML_z5 rIL_z5 513 40 73 3280709 150917339 = (3446195, 169188540) := by decide +kernel
private theorem hPK_z5_4 : pluckerChunk 145 44 44 18 189 18 22 cML_z5 rIL_z5 513 40 33 3446195 169188540 = (3446195, 169188540) := by decide +kernel
private theorem hPK_z5_5 : pluckerChunk 145 44 44 18 189 18 22 cML_z5 rIL_z5 513 33 0 3446195 169188540 = (3446195, 169188540) := by decide +kernel
private theorem hPK_z5 : pluckerUGFast 145 44 44 18 189 18 = (3446195, 169188540) := by
  apply pluckerUGFast_of_chunk hMF_z5 hsB_z5 hML_z5 hRL_z5
  rw [show 44 + 189 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_0]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_1]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_2]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_3]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_z5_4]
  exact hPK_z5_5
private def cML_v5 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 190, 209, 228, 247, 266, 285, 304, 323, 342, 360, 377, 393, 408, 422, 435, 447, 458, 468, 477, 485, 492, 498, 503, 507, 510, 512]
private def rIL_v5 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441, 469, 497]
private theorem hMF_v5 : cFastB 44 44 18 189 44 44 = 513 := by decide +kernel
private theorem hsB_v5 : Nat.sqrt 513 = 22 := by decide +kernel
private theorem hML_v5 : buildCMid 44 44 18 189 (nmin (145 + 1) 44) 0 = cML_v5 := by decide +kernel
private theorem hRL_v5 : buildRInf 14 513 200 1 = rIL_v5 := by decide +kernel
private theorem hTS_v5 : triStatsFast 145 44 44 18 = (63612, 5288346, 1784100) := by decide +kernel
private theorem hTR_v5_0 : triRankChunk 106 44 44 18 80 66 0 = 533603 := by decide +kernel
private theorem hTR_v5_1 : triRankChunk 106 44 44 18 66 0 533603 = 1967619 := by decide +kernel
private theorem hTR_v5 : triRankFastB 106 145 44 44 18 = 1967619 := by
  apply triRankFastB_of_chunk
  rw [show 145 + 1 = 80 + 66 by decide, triRankChunk_add, Nat.zero_add, hTR_v5_0]
  exact hTR_v5_1
private theorem hPK_v5_0 : pluckerChunk 145 44 44 18 189 14 22 cML_v5 rIL_v5 513 40 193 0 0 = (674746, 12169773) := by decide +kernel
private theorem hPK_v5_1 : pluckerChunk 145 44 44 18 189 14 22 cML_v5 rIL_v5 513 40 153 674746 12169773 = (2478885, 73927505) := by decide +kernel
private theorem hPK_v5_2 : pluckerChunk 145 44 44 18 189 14 22 cML_v5 rIL_v5 513 40 113 2478885 73927505 = (3486465, 147106885) := by decide +kernel
private theorem hPK_v5_3 : pluckerChunk 145 44 44 18 189 14 22 cML_v5 rIL_v5 513 40 73 3486465 147106885 = (3715630, 171619809) := by decide +kernel
private theorem hPK_v5_4 : pluckerChunk 145 44 44 18 189 14 22 cML_v5 rIL_v5 513 40 33 3715630 171619809 = (3715630, 171619809) := by decide +kernel
private theorem hPK_v5_5 : pluckerChunk 145 44 44 18 189 14 22 cML_v5 rIL_v5 513 33 0 3715630 171619809 = (3715630, 171619809) := by decide +kernel
private theorem hPK_v5 : pluckerUGFast 145 44 44 18 189 14 = (3715630, 171619809) := by
  apply pluckerUGFast_of_chunk hMF_v5 hsB_v5 hML_v5 hRL_v5
  rw [show 44 + 189 = 40 + 193 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_0]
  rw [show 193 = 40 + 153 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_1]
  rw [show 153 = 40 + 113 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_2]
  rw [show 113 = 40 + 73 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_3]
  rw [show 73 = 40 + 33 by decide, pluckerChunk_add, Nat.zero_add, hPK_v5_4]
  exact hPK_v5_5

theorem proof12stage5 :
    skewCheck cell12.lo cell12.hi 25000 18 ⟨106, 145, 44, 44, 18, 14, 147⟩ = true := by
  change skewCheck 2341 2600 25000 18 ⟨106, 145, 44, 44, 18, 14, 147⟩ = true
  exact skewCheck_of_vals hTS_v5 hTR_v5 hPK_z5 hPK_v5 (by decide +kernel)

private def cML_z6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 332, 348, 363, 377, 390, 402, 413, 423, 432, 440, 447, 453, 458, 462, 465, 467]
private def rIL_z6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270, 297, 325, 353, 382, 411, 441]
private theorem hMF_z6 : cFastB 42 42 17 181 42 42 = 468 := by decide +kernel
private theorem hsB_z6 : Nat.sqrt 468 = 21 := by decide +kernel
private theorem hML_z6 : buildCMid 42 42 17 181 (nmin (139 + 1) 42) 0 = cML_z6 := by decide +kernel
private theorem hRL_z6 : buildRInf 17 468 200 1 = rIL_z6 := by decide +kernel
private theorem hPK_z6_0 : pluckerChunk 139 42 42 17 181 17 21 cML_z6 rIL_z6 468 40 183 0 0 = (620132, 13057709) := by decide +kernel
private theorem hPK_z6_1 : pluckerChunk 139 42 42 17 181 17 21 cML_z6 rIL_z6 468 40 143 620132 13057709 = (2089747, 70273253) := by decide +kernel
private theorem hPK_z6_2 : pluckerChunk 139 42 42 17 181 17 21 cML_z6 rIL_z6 468 40 103 2089747 70273253 = (2816427, 126474292) := by decide +kernel
private theorem hPK_z6_3 : pluckerChunk 139 42 42 17 181 17 21 cML_z6 rIL_z6 468 40 63 2816427 126474292 = (2907918, 136507666) := by decide +kernel
private theorem hPK_z6_4 : pluckerChunk 139 42 42 17 181 17 21 cML_z6 rIL_z6 468 40 23 2907918 136507666 = (2907918, 136507666) := by decide +kernel
private theorem hPK_z6_5 : pluckerChunk 139 42 42 17 181 17 21 cML_z6 rIL_z6 468 23 0 2907918 136507666 = (2907918, 136507666) := by decide +kernel
private theorem hPK_z6 : pluckerUGFast 139 42 42 17 181 17 = (2907918, 136507666) := by
  apply pluckerUGFast_of_chunk hMF_z6 hsB_z6 hML_z6 hRL_z6
  rw [show 42 + 181 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_0]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_1]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_2]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_3]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_z6_4]
  exact hPK_z6_5
private def cML_v6 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 171, 189, 207, 225, 243, 261, 279, 297, 315, 332, 348, 363, 377, 390, 402, 413, 423, 432, 440, 447, 453, 458, 462, 465, 467]
private def rIL_v6 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303, 327, 352, 377, 403, 429, 456]
private theorem hMF_v6 : cFastB 42 42 17 181 42 42 = 468 := by decide +kernel
private theorem hsB_v6 : Nat.sqrt 468 = 21 := by decide +kernel
private theorem hML_v6 : buildCMid 42 42 17 181 (nmin (139 + 1) 42) 0 = cML_v6 := by decide +kernel
private theorem hRL_v6 : buildRInf 13 468 200 1 = rIL_v6 := by decide +kernel
private theorem hTS_v6 : triStatsFast 139 42 42 17 = (55692, 4435899, 1488681) := by decide +kernel
private theorem hTR_v6_0 : triRankChunk 102 42 42 17 80 60 0 = 516900 := by decide +kernel
private theorem hTR_v6_1 : triRankChunk 102 42 42 17 60 0 516900 = 1667985 := by decide +kernel
private theorem hTR_v6 : triRankFastB 102 139 42 42 17 = 1667985 := by
  apply triRankFastB_of_chunk
  rw [show 139 + 1 = 80 + 60 by decide, triRankChunk_add, Nat.zero_add, hTR_v6_0]
  exact hTR_v6_1
private theorem hPK_v6_0 : pluckerChunk 139 42 42 17 181 13 21 cML_v6 rIL_v6 468 40 183 0 0 = (643880, 10980733) := by decide +kernel
private theorem hPK_v6_1 : pluckerChunk 139 42 42 17 181 13 21 cML_v6 rIL_v6 468 40 143 643880 10980733 = (2196626, 64634498) := by decide +kernel
private theorem hPK_v6_2 : pluckerChunk 139 42 42 17 181 13 21 cML_v6 rIL_v6 468 40 103 2196626 64634498 = (3008306, 123907338) := by decide +kernel
private theorem hPK_v6_3 : pluckerChunk 139 42 42 17 181 13 21 cML_v6 rIL_v6 468 40 63 3008306 123907338 = (3146086, 138519380) := by decide +kernel
private theorem hPK_v6_4 : pluckerChunk 139 42 42 17 181 13 21 cML_v6 rIL_v6 468 40 23 3146086 138519380 = (3146086, 138519380) := by decide +kernel
private theorem hPK_v6_5 : pluckerChunk 139 42 42 17 181 13 21 cML_v6 rIL_v6 468 23 0 3146086 138519380 = (3146086, 138519380) := by decide +kernel
private theorem hPK_v6 : pluckerUGFast 139 42 42 17 181 13 = (3146086, 138519380) := by
  apply pluckerUGFast_of_chunk hMF_v6 hsB_v6 hML_v6 hRL_v6
  rw [show 42 + 181 = 40 + 183 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_0]
  rw [show 183 = 40 + 143 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_1]
  rw [show 143 = 40 + 103 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_2]
  rw [show 103 = 40 + 63 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_3]
  rw [show 63 = 40 + 23 by decide, pluckerChunk_add, Nat.zero_add, hPK_v6_4]
  exact hPK_v6_5

theorem proof12stage6 :
    skewCheck cell12.lo cell12.hi 25000 17 ⟨102, 139, 42, 42, 17, 13, 147⟩ = true := by
  change skewCheck 2341 2600 25000 17 ⟨102, 139, 42, 42, 17, 13, 147⟩ = true
  exact skewCheck_of_vals hTS_v6 hTR_v6 hPK_z6 hPK_v6 (by decide +kernel)

end Koala7039
