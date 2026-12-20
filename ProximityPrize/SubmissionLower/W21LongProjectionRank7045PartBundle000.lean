import ProximityPrize.SubmissionLower.EndProjectionRank7045PartBundle000
import ProximityPrize.SubmissionLower.ProjectionRule7039
import ProximityPrize.SubmissionLower.EndProjectionRank7045PartBundle001
import ProximityPrize.SubmissionLower.W141ProjectionRank7045PartBundle000

section BundlePiece0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w21Longstats001 : triStatsFast 136 38 38 15 = (45312, 3498400, 1093968) := endProjstats017

theorem w21Longrank001 : triRankFastB 99 136 38 38 15 = 1321440 := endProjrank017

theorem w21Longug001 : pluckerUGFast 136 38 38 15 174 23 = (2054484, 104826954) := endProjug028

theorem w21Longug002 : pluckerUGFast 136 38 38 15 174 15 = (2391507, 108789778) := endProjug029

theorem w21Longstats002 : triStatsFast 124 34 34 13 = (33264, 2336411, 715162) := by decide +kernel

private theorem w21Longrank002_0 : triRankChunk 90 34 34 13 70 55 0 = 235669 := by decide +kernel
private theorem w21Longrank002_1 : triRankChunk 90 34 34 13 55 0 235669 = 882238 := by decide +kernel
theorem w21Longrank002 : triRankFastB 90 124 34 34 13 = 882238 := by
  apply triRankFastB_of_chunk
  rw [show 124 + 1 = 70 + 55 by decide, triRankChunk_add, Nat.zero_add, w21Longrank002_0]
  exact w21Longrank002_1

private def cML_w21Longug003 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 230, 242, 253, 263, 272, 280, 287, 293, 298, 302, 305, 307]
private def rIL_w21Longug003 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300]
private theorem cMF_w21Longug003 : cFastB 34 34 13 158 34 34 = 308 := by decide +kernel
private theorem root_w21Longug003 : Nat.sqrt 308 = 17 := by decide +kernel
private theorem cm_w21Longug003 : buildCMid 34 34 13 158 (nmin (124 + 1) 34) 0 = cML_w21Longug003 := by decide +kernel
private theorem rl_w21Longug003 : buildRInf 21 308 200 1 = rIL_w21Longug003 := by decide +kernel
private theorem w21Longug003_0 : pluckerChunk 124 34 34 13 158 21 17 cML_w21Longug003 rIL_w21Longug003 308 26 166 0 0 = (158844, 3787524) := by decide +kernel
private theorem w21Longug003_1 : pluckerChunk 124 34 34 13 158 21 17 cML_w21Longug003 rIL_w21Longug003 308 26 140 158844 3787524 = (732808, 22000105) := by decide +kernel
private theorem w21Longug003_2 : pluckerChunk 124 34 34 13 158 21 17 cML_w21Longug003 rIL_w21Longug003 308 26 114 732808 22000105 = (1145246, 44985275) := by decide +kernel
private theorem w21Longug003_3 : pluckerChunk 124 34 34 13 158 21 17 cML_w21Longug003 rIL_w21Longug003 308 26 88 1145246 44985275 = (1349476, 61517297) := by decide +kernel
private theorem w21Longug003_4 : pluckerChunk 124 34 34 13 158 21 17 cML_w21Longug003 rIL_w21Longug003 308 26 62 1349476 61517297 = (1377051, 64351908) := by decide +kernel
private theorem w21Longug003_5 : pluckerChunk 124 34 34 13 158 21 17 cML_w21Longug003 rIL_w21Longug003 308 26 36 1377051 64351908 = (1377051, 64351908) := by decide +kernel
private theorem w21Longug003_6 : pluckerChunk 124 34 34 13 158 21 17 cML_w21Longug003 rIL_w21Longug003 308 26 10 1377051 64351908 = (1377051, 64351908) := by decide +kernel
private theorem w21Longug003_7 : pluckerChunk 124 34 34 13 158 21 17 cML_w21Longug003 rIL_w21Longug003 308 10 0 1377051 64351908 = (1377051, 64351908) := by decide +kernel
theorem w21Longug003 : pluckerUGFast 124 34 34 13 158 21 = (1377051, 64351908) := by
  apply pluckerUGFast_of_chunk cMF_w21Longug003 root_w21Longug003 cm_w21Longug003 rl_w21Longug003
  rw [show 34 + 158 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, w21Longug003_0]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w21Longug003_1]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w21Longug003_2]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w21Longug003_3]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w21Longug003_4]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w21Longug003_5]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w21Longug003_6]
  exact w21Longug003_7

private def cML_w21Longug004 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 230, 242, 253, 263, 272, 280, 287, 293, 298, 302, 305, 307]
private def rIL_w21Longug004 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303]
private theorem cMF_w21Longug004 : cFastB 34 34 13 158 34 34 = 308 := by decide +kernel
private theorem root_w21Longug004 : Nat.sqrt 308 = 17 := by decide +kernel
private theorem cm_w21Longug004 : buildCMid 34 34 13 158 (nmin (124 + 1) 34) 0 = cML_w21Longug004 := by decide +kernel
private theorem rl_w21Longug004 : buildRInf 13 308 200 1 = rIL_w21Longug004 := by decide +kernel
private theorem w21Longug004_0 : pluckerChunk 124 34 34 13 158 13 17 cML_w21Longug004 rIL_w21Longug004 308 26 166 0 0 = (172676, 2735508) := by decide +kernel
private theorem w21Longug004_1 : pluckerChunk 124 34 34 13 158 13 17 cML_w21Longug004 rIL_w21Longug004 308 26 140 172676 2735508 = (807625, 17744893) := by decide +kernel
private theorem w21Longug004_2 : pluckerChunk 124 34 34 13 158 13 17 cML_w21Longug004 rIL_w21Longug004 308 26 114 807625 17744893 = (1285713, 40510597) := by decide +kernel
private theorem w21Longug004_3 : pluckerChunk 124 34 34 13 158 13 17 cML_w21Longug004 rIL_w21Longug004 308 26 88 1285713 40510597 = (1555593, 60237005) := by decide +kernel
private theorem w21Longug004_4 : pluckerChunk 124 34 34 13 158 13 17 cML_w21Longug004 rIL_w21Longug004 308 26 62 1555593 60237005 = (1625375, 66956016) := by decide +kernel
private theorem w21Longug004_5 : pluckerChunk 124 34 34 13 158 13 17 cML_w21Longug004 rIL_w21Longug004 308 26 36 1625375 66956016 = (1625414, 66960741) := by decide +kernel
private theorem w21Longug004_6 : pluckerChunk 124 34 34 13 158 13 17 cML_w21Longug004 rIL_w21Longug004 308 26 10 1625414 66960741 = (1625414, 66960741) := by decide +kernel
private theorem w21Longug004_7 : pluckerChunk 124 34 34 13 158 13 17 cML_w21Longug004 rIL_w21Longug004 308 10 0 1625414 66960741 = (1625414, 66960741) := by decide +kernel
theorem w21Longug004 : pluckerUGFast 124 34 34 13 158 13 = (1625414, 66960741) := by
  apply pluckerUGFast_of_chunk cMF_w21Longug004 root_w21Longug004 cm_w21Longug004 rl_w21Longug004
  rw [show 34 + 158 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, w21Longug004_0]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, w21Longug004_1]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, w21Longug004_2]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, w21Longug004_3]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, w21Longug004_4]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, w21Longug004_5]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, w21Longug004_6]
  exact w21Longug004_7

theorem w21Longstats003 : triStatsFast 124 36 36 15 = (37664, 2663320, 866024) := by decide +kernel

private theorem w21Longrank003_0 : triRankChunk 91 36 36 15 70 55 0 = 287244 := by decide +kernel
private theorem w21Longrank003_1 : triRankChunk 91 36 36 15 55 0 287244 = 1014388 := by decide +kernel
theorem w21Longrank003 : triRankFastB 91 124 36 36 15 = 1014388 := by
  apply triRankFastB_of_chunk
  rw [show 124 + 1 = 70 + 55 by decide, triRankChunk_add, Nat.zero_add, w21Longrank003_0]
  exact w21Longrank003_1

private def cML_w21Longug005 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 247, 261, 274, 286, 297, 307, 316, 324, 331, 337, 342, 346, 349, 351]
private def rIL_w21Longug005 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335]
private theorem cMF_w21Longug005 : cFastB 36 36 15 160 36 36 = 352 := by decide +kernel
private theorem root_w21Longug005 : Nat.sqrt 352 = 18 := by decide +kernel
private theorem cm_w21Longug005 : buildCMid 36 36 15 160 (nmin (124 + 1) 36) 0 = cML_w21Longug005 := by decide +kernel
private theorem rl_w21Longug005 : buildRInf 14 352 200 1 = rIL_w21Longug005 := by decide +kernel
private theorem w21Longug005_0 : pluckerChunk 124 36 36 15 160 14 18 cML_w21Longug005 rIL_w21Longug005 352 26 170 0 0 = (170947, 2879113) := by decide +kernel
private theorem w21Longug005_1 : pluckerChunk 124 36 36 15 160 14 18 cML_w21Longug005 rIL_w21Longug005 352 26 144 170947 2879113 = (866656, 19262711) := by decide +kernel
private theorem w21Longug005_2 : pluckerChunk 124 36 36 15 160 14 18 cML_w21Longug005 rIL_w21Longug005 352 26 118 866656 19262711 = (1412526, 44747521) := by decide +kernel
private theorem w21Longug005_3 : pluckerChunk 124 36 36 15 160 14 18 cML_w21Longug005 rIL_w21Longug005 352 26 92 1412526 44747521 = (1720444, 66969955) := by decide +kernel
private theorem w21Longug005_4 : pluckerChunk 124 36 36 15 160 14 18 cML_w21Longug005 rIL_w21Longug005 352 26 66 1720444 66969955 = (1800375, 74600988) := by decide +kernel
private theorem w21Longug005_5 : pluckerChunk 124 36 36 15 160 14 18 cML_w21Longug005 rIL_w21Longug005 352 26 40 1800375 74600988 = (1800451, 74610131) := by decide +kernel
private theorem w21Longug005_6 : pluckerChunk 124 36 36 15 160 14 18 cML_w21Longug005 rIL_w21Longug005 352 26 14 1800451 74610131 = (1800451, 74610131) := by decide +kernel
private theorem w21Longug005_7 : pluckerChunk 124 36 36 15 160 14 18 cML_w21Longug005 rIL_w21Longug005 352 14 0 1800451 74610131 = (1800451, 74610131) := by decide +kernel
theorem w21Longug005 : pluckerUGFast 124 36 36 15 160 14 = (1800451, 74610131) := by
  apply pluckerUGFast_of_chunk cMF_w21Longug005 root_w21Longug005 cm_w21Longug005 rl_w21Longug005
  rw [show 36 + 160 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, w21Longug005_0]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, w21Longug005_1]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, w21Longug005_2]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, w21Longug005_3]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, w21Longug005_4]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, w21Longug005_5]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, w21Longug005_6]
  exact w21Longug005_7

private def cML_w21Longug006 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 247, 261, 274, 286, 297, 307, 316, 324, 331, 337, 342, 346, 349, 351]
private def rIL_w21Longug006 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342]
private theorem cMF_w21Longug006 : cFastB 36 36 15 160 36 36 = 352 := by decide +kernel
private theorem root_w21Longug006 : Nat.sqrt 352 = 18 := by decide +kernel
private theorem cm_w21Longug006 : buildCMid 36 36 15 160 (nmin (124 + 1) 36) 0 = cML_w21Longug006 := by decide +kernel
private theorem rl_w21Longug006 : buildRInf 12 352 200 1 = rIL_w21Longug006 := by decide +kernel
private theorem w21Longug006_0 : pluckerChunk 124 36 36 15 160 12 18 cML_w21Longug006 rIL_w21Longug006 352 26 170 0 0 = (174405, 2588445) := by decide +kernel
private theorem w21Longug006_1 : pluckerChunk 124 36 36 15 160 12 18 cML_w21Longug006 rIL_w21Longug006 352 26 144 174405 2588445 = (887774, 17874716) := by decide +kernel
private theorem w21Longug006_2 : pluckerChunk 124 36 36 15 160 12 18 cML_w21Longug006 rIL_w21Longug006 352 26 118 887774 17874716 = (1454314, 43046226) := by decide +kernel
private theorem w21Longug006_3 : pluckerChunk 124 36 36 15 160 12 18 cML_w21Longug006 rIL_w21Longug006 352 26 92 1454314 43046226 = (1782902, 66030200) := by decide +kernel
private theorem w21Longug006_4 : pluckerChunk 124 36 36 15 160 12 18 cML_w21Longug006 rIL_w21Longug006 352 26 66 1782902 66030200 = (1880064, 75126109) := by decide +kernel
private theorem w21Longug006_5 : pluckerChunk 124 36 36 15 160 12 18 cML_w21Longug006 rIL_w21Longug006 352 26 40 1880064 75126109 = (1880683, 75198399) := by decide +kernel
private theorem w21Longug006_6 : pluckerChunk 124 36 36 15 160 12 18 cML_w21Longug006 rIL_w21Longug006 352 26 14 1880683 75198399 = (1880683, 75198399) := by decide +kernel
private theorem w21Longug006_7 : pluckerChunk 124 36 36 15 160 12 18 cML_w21Longug006 rIL_w21Longug006 352 14 0 1880683 75198399 = (1880683, 75198399) := by decide +kernel
theorem w21Longug006 : pluckerUGFast 124 36 36 15 160 12 = (1880683, 75198399) := by
  apply pluckerUGFast_of_chunk cMF_w21Longug006 root_w21Longug006 cm_w21Longug006 rl_w21Longug006
  rw [show 36 + 160 = 26 + 170 by decide, pluckerChunk_add, Nat.zero_add, w21Longug006_0]
  rw [show 170 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, w21Longug006_1]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, w21Longug006_2]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, w21Longug006_3]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, w21Longug006_4]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, w21Longug006_5]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, w21Longug006_6]
  exact w21Longug006_7

theorem w21Longstats004 : triStatsFast 116 35 35 13 = (32039, 2128903, 704263) := by decide +kernel


end Koala7039.Projection

end BundlePiece0

section BundlePiece1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private theorem w21Longrank004_0 : triRankChunk 85 35 35 13 70 47 0 = 284673 := by decide +kernel
private theorem w21Longrank004_1 : triRankChunk 85 35 35 13 47 0 284673 = 800195 := by decide +kernel
theorem w21Longrank004 : triRankFastB 85 116 35 35 13 = 800195 := by
  apply triRankFastB_of_chunk
  rw [show 116 + 1 = 70 + 47 by decide, triRankChunk_add, Nat.zero_add, w21Longrank004_0]
  exact w21Longrank004_1

private def cML_w21Longug007 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 244, 256, 267, 277, 286, 294, 301, 307, 312, 316, 319, 321]
private def rIL_w21Longug007 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279, 303]
private theorem cMF_w21Longug007 : cFastB 35 35 13 151 35 35 = 322 := by decide +kernel
private theorem root_w21Longug007 : Nat.sqrt 322 = 17 := by decide +kernel
private theorem cm_w21Longug007 : buildCMid 35 35 13 151 (nmin (116 + 1) 35) 0 = cML_w21Longug007 := by decide +kernel
private theorem rl_w21Longug007 : buildRInf 13 322 200 1 = rIL_w21Longug007 := by decide +kernel
private theorem w21Longug007_0 : pluckerChunk 116 35 35 13 151 13 17 cML_w21Longug007 rIL_w21Longug007 322 26 160 0 0 = (158844, 2516772) := by decide +kernel
private theorem w21Longug007_1 : pluckerChunk 116 35 35 13 151 13 17 cML_w21Longug007 rIL_w21Longug007 322 26 134 158844 2516772 = (752955, 16278448) := by decide +kernel
private theorem w21Longug007_2 : pluckerChunk 116 35 35 13 151 13 17 cML_w21Longug007 rIL_w21Longug007 322 26 108 752955 16278448 = (1188637, 36625827) := by decide +kernel
private theorem w21Longug007_3 : pluckerChunk 116 35 35 13 151 13 17 cML_w21Longug007 rIL_w21Longug007 322 26 82 1188637 36625827 = (1406647, 52310806) := by decide +kernel
private theorem w21Longug007_4 : pluckerChunk 116 35 35 13 151 13 17 cML_w21Longug007 rIL_w21Longug007 322 26 56 1406647 52310806 = (1438256, 55281387) := by decide +kernel
private theorem w21Longug007_5 : pluckerChunk 116 35 35 13 151 13 17 cML_w21Longug007 rIL_w21Longug007 322 26 30 1438256 55281387 = (1438256, 55281387) := by decide +kernel
private theorem w21Longug007_6 : pluckerChunk 116 35 35 13 151 13 17 cML_w21Longug007 rIL_w21Longug007 322 26 4 1438256 55281387 = (1438256, 55281387) := by decide +kernel
private theorem w21Longug007_7 : pluckerChunk 116 35 35 13 151 13 17 cML_w21Longug007 rIL_w21Longug007 322 4 0 1438256 55281387 = (1438256, 55281387) := by decide +kernel
theorem w21Longug007 : pluckerUGFast 116 35 35 13 151 13 = (1438256, 55281387) := by
  apply pluckerUGFast_of_chunk cMF_w21Longug007 root_w21Longug007 cm_w21Longug007 rl_w21Longug007
  rw [show 35 + 151 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, w21Longug007_0]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, w21Longug007_1]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, w21Longug007_2]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, w21Longug007_3]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w21Longug007_4]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w21Longug007_5]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w21Longug007_6]
  exact w21Longug007_7

private def cML_w21Longug008 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 244, 256, 267, 277, 286, 294, 301, 307, 312, 316, 319, 321]
private def rIL_w21Longug008 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308]
private theorem cMF_w21Longug008 : cFastB 35 35 13 151 35 35 = 322 := by decide +kernel
private theorem root_w21Longug008 : Nat.sqrt 322 = 17 := by decide +kernel
private theorem cm_w21Longug008 : buildCMid 35 35 13 151 (nmin (116 + 1) 35) 0 = cML_w21Longug008 := by decide +kernel
private theorem rl_w21Longug008 : buildRInf 11 322 200 1 = rIL_w21Longug008 := by decide +kernel
private theorem w21Longug008_0 : pluckerChunk 116 35 35 13 151 11 17 cML_w21Longug008 rIL_w21Longug008 322 26 160 0 0 = (162302, 2246852) := by decide +kernel
private theorem w21Longug008_1 : pluckerChunk 116 35 35 13 151 11 17 cML_w21Longug008 rIL_w21Longug008 322 26 134 162302 2246852 = (773126, 15087027) := by decide +kernel
private theorem w21Longug008_2 : pluckerChunk 116 35 35 13 151 11 17 cML_w21Longug008 rIL_w21Longug008 322 26 108 773126 15087027 = (1228022, 35289638) := by decide +kernel
private theorem w21Longug008_3 : pluckerChunk 116 35 35 13 151 11 17 cML_w21Longug008 rIL_w21Longug008 322 26 82 1228022 35289638 = (1465246, 51829004) := by decide +kernel
private theorem w21Longug008_4 : pluckerChunk 116 35 35 13 151 11 17 cML_w21Longug008 rIL_w21Longug008 322 26 56 1465246 51829004 = (1507797, 55745904) := by decide +kernel
private theorem w21Longug008_5 : pluckerChunk 116 35 35 13 151 11 17 cML_w21Longug008 rIL_w21Longug008 322 26 30 1507797 55745904 = (1507797, 55745904) := by decide +kernel
private theorem w21Longug008_6 : pluckerChunk 116 35 35 13 151 11 17 cML_w21Longug008 rIL_w21Longug008 322 26 4 1507797 55745904 = (1507797, 55745904) := by decide +kernel
private theorem w21Longug008_7 : pluckerChunk 116 35 35 13 151 11 17 cML_w21Longug008 rIL_w21Longug008 322 4 0 1507797 55745904 = (1507797, 55745904) := by decide +kernel
theorem w21Longug008 : pluckerUGFast 116 35 35 13 151 11 = (1507797, 55745904) := by
  apply pluckerUGFast_of_chunk cMF_w21Longug008 root_w21Longug008 cm_w21Longug008 rl_w21Longug008
  rw [show 35 + 151 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, w21Longug008_0]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, w21Longug008_1]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, w21Longug008_2]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, w21Longug008_3]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w21Longug008_4]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w21Longug008_5]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w21Longug008_6]
  exact w21Longug008_7

theorem w21Longstats005 : triStatsFast 110 32 31 11 = (25001, 1567545, 495750) := by decide +kernel

private theorem w21Longrank005_0 : triRankChunk 80 32 31 11 70 41 0 = 236963 := by decide +kernel
private theorem w21Longrank005_1 : triRankChunk 80 32 31 11 41 0 236963 = 586653 := by decide +kernel
theorem w21Longrank005 : triRankFastB 80 110 32 31 11 = 586653 := by
  apply triRankFastB_of_chunk
  rw [show 110 + 1 = 70 + 41 by decide, triRankChunk_add, Nat.zero_add, w21Longrank005_0]
  exact w21Longrank005_1

private def cML_w21Longug009 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 198, 209, 219, 228, 236, 243, 249, 254, 258, 261]
private def rIL_w21Longug009 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245]
private theorem cMF_w21Longug009 : cFastB 32 31 11 142 31 32 = 263 := by decide +kernel
private theorem root_w21Longug009 : Nat.sqrt 263 = 16 := by decide +kernel
private theorem cm_w21Longug009 : buildCMid 32 31 11 142 (nmin (110 + 1) 31) 0 = cML_w21Longug009 := by decide +kernel
private theorem rl_w21Longug009 : buildRInf 9 263 200 1 = rIL_w21Longug009 := by decide +kernel
private theorem w21Longug009_0 : pluckerChunk 110 32 31 11 142 9 16 cML_w21Longug009 rIL_w21Longug009 263 26 148 0 0 = (155107, 1838893) := by decide +kernel
private theorem w21Longug009_1 : pluckerChunk 110 32 31 11 142 9 16 cML_w21Longug009 rIL_w21Longug009 263 26 122 155107 1838893 = (645119, 11955537) := by decide +kernel
private theorem w21Longug009_2 : pluckerChunk 110 32 31 11 142 9 16 cML_w21Longug009 rIL_w21Longug009 263 26 96 645119 11955537 = (981156, 27088785) := by decide +kernel
private theorem w21Longug009_3 : pluckerChunk 110 32 31 11 142 9 16 cML_w21Longug009 rIL_w21Longug009 263 26 70 981156 27088785 = (1139410, 38173127) := by decide +kernel
private theorem w21Longug009_4 : pluckerChunk 110 32 31 11 142 9 16 cML_w21Longug009 rIL_w21Longug009 263 26 44 1139410 38173127 = (1156254, 39713991) := by decide +kernel
private theorem w21Longug009_5 : pluckerChunk 110 32 31 11 142 9 16 cML_w21Longug009 rIL_w21Longug009 263 26 18 1156254 39713991 = (1156254, 39713991) := by decide +kernel
private theorem w21Longug009_6 : pluckerChunk 110 32 31 11 142 9 16 cML_w21Longug009 rIL_w21Longug009 263 18 0 1156254 39713991 = (1156254, 39713991) := by decide +kernel
theorem w21Longug009 : pluckerUGFast 110 32 31 11 142 9 = (1156254, 39713991) := by
  apply pluckerUGFast_of_chunk cMF_w21Longug009 root_w21Longug009 cm_w21Longug009 rl_w21Longug009
  rw [show 32 + 142 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, w21Longug009_0]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, w21Longug009_1]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w21Longug009_2]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w21Longug009_3]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w21Longug009_4]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w21Longug009_5]
  exact w21Longug009_6

private def cML_w21Longug010 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 198, 209, 219, 228, 236, 243, 249, 254, 258, 261]
private def rIL_w21Longug010 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255]
private theorem cMF_w21Longug010 : cFastB 32 31 11 142 31 32 = 263 := by decide +kernel
private theorem root_w21Longug010 : Nat.sqrt 263 = 16 := by decide +kernel
private theorem cm_w21Longug010 : buildCMid 32 31 11 142 (nmin (110 + 1) 31) 0 = cML_w21Longug010 := by decide +kernel
private theorem rl_w21Longug010 : buildRInf 10 263 200 1 = rIL_w21Longug010 := by decide +kernel
private theorem w21Longug010_0 : pluckerChunk 110 32 31 11 142 10 16 cML_w21Longug010 rIL_w21Longug010 263 26 148 0 0 = (153381, 1971865) := by decide +kernel
private theorem w21Longug010_1 : pluckerChunk 110 32 31 11 142 10 16 cML_w21Longug010 rIL_w21Longug010 263 26 122 153381 1971865 = (635920, 12474669) := by decide +kernel
private theorem w21Longug010_2 : pluckerChunk 110 32 31 11 142 10 16 cML_w21Longug010 rIL_w21Longug010 263 26 96 635920 12474669 = (963689, 27630277) := by decide +kernel
private theorem w21Longug010_3 : pluckerChunk 110 32 31 11 142 10 16 cML_w21Longug010 rIL_w21Longug010 263 26 70 963689 27630277 = (1113686, 38307889) := by decide +kernel
private theorem w21Longug010_4 : pluckerChunk 110 32 31 11 142 10 16 cML_w21Longug010 rIL_w21Longug010 263 26 44 1113686 38307889 = (1127268, 39565234) := by decide +kernel
private theorem w21Longug010_5 : pluckerChunk 110 32 31 11 142 10 16 cML_w21Longug010 rIL_w21Longug010 263 26 18 1127268 39565234 = (1127268, 39565234) := by decide +kernel
private theorem w21Longug010_6 : pluckerChunk 110 32 31 11 142 10 16 cML_w21Longug010 rIL_w21Longug010 263 18 0 1127268 39565234 = (1127268, 39565234) := by decide +kernel
theorem w21Longug010 : pluckerUGFast 110 32 31 11 142 10 = (1127268, 39565234) := by
  apply pluckerUGFast_of_chunk cMF_w21Longug010 root_w21Longug010 cm_w21Longug010 rl_w21Longug010
  rw [show 32 + 142 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, w21Longug010_0]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, w21Longug010_1]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w21Longug010_2]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w21Longug010_3]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w21Longug010_4]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w21Longug010_5]
  exact w21Longug010_6

theorem w21Longstats006 : triStatsFast 86 25 25 10 = (13112, 643016, 207570) := by decide +kernel

private theorem w21Longrank006_0 : triRankChunk 63 25 25 10 70 17 0 = 198255 := by decide +kernel
private theorem w21Longrank006_1 : triRankChunk 63 25 25 10 17 0 198255 = 244925 := by decide +kernel
theorem w21Longrank006 : triRankFastB 63 86 25 25 10 = 244925 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, w21Longrank006_0]
  exact w21Longrank006_1

private def cML_w21Longug011 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_w21Longug011 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172]
private theorem cMF_w21Longug011 : cFastB 25 25 10 111 25 25 = 176 := by decide +kernel
private theorem root_w21Longug011 : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_w21Longug011 : buildCMid 25 25 10 111 (nmin (86 + 1) 25) 0 = cML_w21Longug011 := by decide +kernel
private theorem rl_w21Longug011 : buildRInf 7 176 200 1 = rIL_w21Longug011 := by decide +kernel
private theorem w21Longug011_0 : pluckerChunk 86 25 25 10 111 7 13 cML_w21Longug011 rIL_w21Longug011 176 26 110 0 0 = (116427, 1152452) := by decide +kernel
private theorem w21Longug011_1 : pluckerChunk 86 25 25 10 111 7 13 cML_w21Longug011 rIL_w21Longug011 176 26 84 116427 1152452 = (348760, 6444167) := by decide +kernel
private theorem w21Longug011_2 : pluckerChunk 86 25 25 10 111 7 13 cML_w21Longug011 rIL_w21Longug011 176 26 58 348760 6444167 = (462328, 11859915) := by decide +kernel
private theorem w21Longug011_3 : pluckerChunk 86 25 25 10 111 7 13 cML_w21Longug011 rIL_w21Longug011 176 26 32 462328 11859915 = (476146, 12805754) := by decide +kernel
private theorem w21Longug011_4 : pluckerChunk 86 25 25 10 111 7 13 cML_w21Longug011 rIL_w21Longug011 176 26 6 476146 12805754 = (476146, 12805754) := by decide +kernel
private theorem w21Longug011_5 : pluckerChunk 86 25 25 10 111 7 13 cML_w21Longug011 rIL_w21Longug011 176 6 0 476146 12805754 = (476146, 12805754) := by decide +kernel
theorem w21Longug011 : pluckerUGFast 86 25 25 10 111 7 = (476146, 12805754) := by
  apply pluckerUGFast_of_chunk cMF_w21Longug011 root_w21Longug011 cm_w21Longug011 rl_w21Longug011
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w21Longug011_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w21Longug011_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w21Longug011_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w21Longug011_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w21Longug011_4]
  exact w21Longug011_5

private def cML_w21Longug012 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_w21Longug012 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164]
private theorem cMF_w21Longug012 : cFastB 25 25 10 111 25 25 = 176 := by decide +kernel
private theorem root_w21Longug012 : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_w21Longug012 : buildCMid 25 25 10 111 (nmin (86 + 1) 25) 0 = cML_w21Longug012 := by decide +kernel
private theorem rl_w21Longug012 : buildRInf 8 176 200 1 = rIL_w21Longug012 := by decide +kernel
private theorem w21Longug012_0 : pluckerChunk 86 25 25 10 111 8 13 cML_w21Longug012 rIL_w21Longug012 176 26 110 0 0 = (114711, 1250248) := by decide +kernel
private theorem w21Longug012_1 : pluckerChunk 86 25 25 10 111 8 13 cML_w21Longug012 rIL_w21Longug012 176 26 84 114711 1250248 = (341540, 6684621) := by decide +kernel
private theorem w21Longug012_2 : pluckerChunk 86 25 25 10 111 8 13 cML_w21Longug012 rIL_w21Longug012 176 26 58 341540 6684621 = (449492, 11957056) := by decide +kernel
private theorem w21Longug012_3 : pluckerChunk 86 25 25 10 111 8 13 cML_w21Longug012 rIL_w21Longug012 176 26 32 449492 11957056 = (460758, 12739638) := by decide +kernel
private theorem w21Longug012_4 : pluckerChunk 86 25 25 10 111 8 13 cML_w21Longug012 rIL_w21Longug012 176 26 6 460758 12739638 = (460758, 12739638) := by decide +kernel
private theorem w21Longug012_5 : pluckerChunk 86 25 25 10 111 8 13 cML_w21Longug012 rIL_w21Longug012 176 6 0 460758 12739638 = (460758, 12739638) := by decide +kernel
theorem w21Longug012 : pluckerUGFast 86 25 25 10 111 8 = (460758, 12739638) := by
  apply pluckerUGFast_of_chunk cMF_w21Longug012 root_w21Longug012 cm_w21Longug012 rl_w21Longug012
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w21Longug012_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w21Longug012_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w21Longug012_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w21Longug012_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w21Longug012_4]
  exact w21Longug012_5

theorem w21Longstats007 : triStatsFast 85 23 22 8 = (10665, 512214, 151875) := by decide +kernel

private theorem w21Longrank007_0 : triRankChunk 62 23 22 8 70 16 0 = 160410 := by decide +kernel
private theorem w21Longrank007_1 : triRankChunk 62 23 22 8 16 0 160410 = 197748 := by decide +kernel
theorem w21Longrank007 : triRankFastB 62 85 23 22 8 = 197748 := by
  apply triRankFastB_of_chunk
  rw [show 85 + 1 = 70 + 16 by decide, triRankChunk_add, Nat.zero_add, w21Longrank007_0]
  exact w21Longrank007_1


end Koala7039.Projection

end BundlePiece1

section BundlePiece2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private def cML_w21Longug013 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141]
private def rIL_w21Longug013 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138]
private theorem cMF_w21Longug013 : cFastB 23 22 8 108 22 23 = 143 := by decide +kernel
private theorem root_w21Longug013 : Nat.sqrt 143 = 11 := by decide +kernel
private theorem cm_w21Longug013 : buildCMid 23 22 8 108 (nmin (85 + 1) 22) 0 = cML_w21Longug013 := by decide +kernel
private theorem rl_w21Longug013 : buildRInf 3 143 200 1 = rIL_w21Longug013 := by decide +kernel
private theorem w21Longug013_0 : pluckerChunk 85 23 22 8 108 3 11 cML_w21Longug013 rIL_w21Longug013 143 26 105 0 0 = (115433, 710152) := by decide +kernel
private theorem w21Longug013_1 : pluckerChunk 85 23 22 8 108 3 11 cML_w21Longug013 rIL_w21Longug013 143 26 79 115433 710152 = (316885, 4633354) := by decide +kernel
private theorem w21Longug013_2 : pluckerChunk 85 23 22 8 108 3 11 cML_w21Longug013 rIL_w21Longug013 143 26 53 316885 4633354 = (422250, 9305346) := by decide +kernel
private theorem w21Longug013_3 : pluckerChunk 85 23 22 8 108 3 11 cML_w21Longug013 rIL_w21Longug013 143 26 27 422250 9305346 = (440642, 10510353) := by decide +kernel
private theorem w21Longug013_4 : pluckerChunk 85 23 22 8 108 3 11 cML_w21Longug013 rIL_w21Longug013 143 26 1 440642 10510353 = (440642, 10510353) := by decide +kernel
private theorem w21Longug013_5 : pluckerChunk 85 23 22 8 108 3 11 cML_w21Longug013 rIL_w21Longug013 143 1 0 440642 10510353 = (440642, 10510353) := by decide +kernel
theorem w21Longug013 : pluckerUGFast 85 23 22 8 108 3 = (440642, 10510353) := by
  apply pluckerUGFast_of_chunk cMF_w21Longug013 root_w21Longug013 cm_w21Longug013 rl_w21Longug013
  rw [show 23 + 108 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w21Longug013_0]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w21Longug013_1]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w21Longug013_2]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w21Longug013_3]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w21Longug013_4]
  exact w21Longug013_5

private def cML_w21Longug014 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141]
private def rIL_w21Longug014 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141]
private theorem cMF_w21Longug014 : cFastB 23 22 8 108 22 23 = 143 := by decide +kernel
private theorem root_w21Longug014 : Nat.sqrt 143 = 11 := by decide +kernel
private theorem cm_w21Longug014 : buildCMid 23 22 8 108 (nmin (85 + 1) 22) 0 = cML_w21Longug014 := by decide +kernel
private theorem rl_w21Longug014 : buildRInf 7 143 200 1 = rIL_w21Longug014 := by decide +kernel
private theorem w21Longug014_0 : pluckerChunk 85 23 22 8 108 7 11 cML_w21Longug014 rIL_w21Longug014 143 26 105 0 0 = (108802, 1111768) := by decide +kernel
private theorem w21Longug014_1 : pluckerChunk 85 23 22 8 108 7 11 cML_w21Longug014 rIL_w21Longug014 143 26 79 108802 1111768 = (289370, 5625876) := by decide +kernel
private theorem w21Longug014_2 : pluckerChunk 85 23 22 8 108 7 11 cML_w21Longug014 rIL_w21Longug014 143 26 53 289370 5625876 = (373285, 9806624) := by decide +kernel
private theorem w21Longug014_3 : pluckerChunk 85 23 22 8 108 7 11 cML_w21Longug014 rIL_w21Longug014 143 26 27 373285 9806624 = (380763, 10331341) := by decide +kernel
private theorem w21Longug014_4 : pluckerChunk 85 23 22 8 108 7 11 cML_w21Longug014 rIL_w21Longug014 143 26 1 380763 10331341 = (380763, 10331341) := by decide +kernel
private theorem w21Longug014_5 : pluckerChunk 85 23 22 8 108 7 11 cML_w21Longug014 rIL_w21Longug014 143 1 0 380763 10331341 = (380763, 10331341) := by decide +kernel
theorem w21Longug014 : pluckerUGFast 85 23 22 8 108 7 = (380763, 10331341) := by
  apply pluckerUGFast_of_chunk cMF_w21Longug014 root_w21Longug014 cm_w21Longug014 rl_w21Longug014
  rw [show 23 + 108 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w21Longug014_0]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w21Longug014_1]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w21Longug014_2]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w21Longug014_3]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w21Longug014_4]
  exact w21Longug014_5

theorem w21Longstats008 : triStatsFast 74 21 21 7 = (7740, 325580, 100072) := endProjstats025

theorem w21Longrank008 : triRankFastB 54 74 21 21 7 = 124244 := endProjrank025

private def cML_w21Longug015 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_w21Longug015 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114]
private theorem cMF_w21Longug015 : cFastB 21 21 7 95 21 21 = 120 := by decide +kernel
private theorem root_w21Longug015 : Nat.sqrt 120 = 10 := by decide +kernel
private theorem cm_w21Longug015 : buildCMid 21 21 7 95 (nmin (74 + 1) 21) 0 = cML_w21Longug015 := by decide +kernel
private theorem rl_w21Longug015 : buildRInf 3 120 200 1 = rIL_w21Longug015 := by decide +kernel
private theorem w21Longug015_0 : pluckerChunk 74 21 21 7 95 3 10 cML_w21Longug015 rIL_w21Longug015 120 26 90 0 0 = (91292, 591391) := by decide +kernel
private theorem w21Longug015_1 : pluckerChunk 74 21 21 7 95 3 10 cML_w21Longug015 rIL_w21Longug015 120 26 64 91292 591391 = (222697, 3370563) := by decide +kernel
private theorem w21Longug015_2 : pluckerChunk 74 21 21 7 95 3 10 cML_w21Longug015 rIL_w21Longug015 120 26 38 222697 3370563 = (273282, 5650906) := by decide +kernel
private theorem w21Longug015_3 : pluckerChunk 74 21 21 7 95 3 10 cML_w21Longug015 rIL_w21Longug015 120 26 12 273282 5650906 = (274792, 5748782) := by decide +kernel
private theorem w21Longug015_4 : pluckerChunk 74 21 21 7 95 3 10 cML_w21Longug015 rIL_w21Longug015 120 12 0 274792 5748782 = (274792, 5748782) := by decide +kernel
theorem w21Longug015 : pluckerUGFast 74 21 21 7 95 3 = (274792, 5748782) := by
  apply pluckerUGFast_of_chunk cMF_w21Longug015 root_w21Longug015 cm_w21Longug015 rl_w21Longug015
  rw [show 21 + 95 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w21Longug015_0]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w21Longug015_1]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w21Longug015_2]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w21Longug015_3]
  exact w21Longug015_4

theorem w21Longug016 : pluckerUGFast 74 21 21 7 95 7 = (233500, 5627388) := endProjug044

theorem w21Longstats009 : triStatsFast 132 35 35 12 = (36036, 2684032, 785486) := by decide +kernel

private theorem w21Longrank009_0 : triRankChunk 96 35 35 12 70 63 0 = 220037 := by decide +kernel
private theorem w21Longrank009_1 : triRankChunk 96 35 35 12 63 0 220037 = 1028222 := by decide +kernel
theorem w21Longrank009 : triRankFastB 96 132 35 35 12 = 1028222 := by
  apply triRankFastB_of_chunk
  rw [show 132 + 1 = 70 + 63 by decide, triRankChunk_add, Nat.zero_add, w21Longrank009_0]
  exact w21Longrank009_1

private def cML_w21Longug017 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 246, 257, 267, 276, 284, 291, 297, 302, 306, 309, 311]
private def rIL_w21Longug017 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300]
private theorem cMF_w21Longug017 : cFastB 35 35 12 167 35 35 = 312 := by decide +kernel
private theorem root_w21Longug017 : Nat.sqrt 312 = 17 := by decide +kernel
private theorem cm_w21Longug017 : buildCMid 35 35 12 167 (nmin (132 + 1) 35) 0 = cML_w21Longug017 := by decide +kernel
private theorem rl_w21Longug017 : buildRInf 23 312 200 1 = rIL_w21Longug017 := by decide +kernel
private theorem w21Longug017_0 : pluckerChunk 132 35 35 12 167 23 17 cML_w21Longug017 rIL_w21Longug017 312 26 176 0 0 = (169218, 4373004) := by decide +kernel
private theorem w21Longug017_1 : pluckerChunk 132 35 35 12 167 23 17 cML_w21Longug017 rIL_w21Longug017 312 26 150 169218 4373004 = (789678, 25159217) := by decide +kernel
private theorem w21Longug017_2 : pluckerChunk 132 35 35 12 167 23 17 cML_w21Longug017 rIL_w21Longug017 312 26 124 789678 25159217 = (1256872, 51912385) := by decide +kernel
private theorem w21Longug017_3 : pluckerChunk 132 35 35 12 167 23 17 cML_w21Longug017 rIL_w21Longug017 312 26 98 1256872 51912385 = (1513154, 73115593) := by decide +kernel
private theorem w21Longug017_4 : pluckerChunk 132 35 35 12 167 23 17 cML_w21Longug017 rIL_w21Longug017 312 26 72 1513154 73115593 = (1570679, 79193889) := by decide +kernel
private theorem w21Longug017_5 : pluckerChunk 132 35 35 12 167 23 17 cML_w21Longug017 rIL_w21Longug017 312 26 46 1570679 79193889 = (1570679, 79193889) := by decide +kernel
private theorem w21Longug017_6 : pluckerChunk 132 35 35 12 167 23 17 cML_w21Longug017 rIL_w21Longug017 312 26 20 1570679 79193889 = (1570679, 79193889) := by decide +kernel
private theorem w21Longug017_7 : pluckerChunk 132 35 35 12 167 23 17 cML_w21Longug017 rIL_w21Longug017 312 20 0 1570679 79193889 = (1570679, 79193889) := by decide +kernel
theorem w21Longug017 : pluckerUGFast 132 35 35 12 167 23 = (1570679, 79193889) := by
  apply pluckerUGFast_of_chunk cMF_w21Longug017 root_w21Longug017 cm_w21Longug017 rl_w21Longug017
  rw [show 35 + 167 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, w21Longug017_0]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, w21Longug017_1]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, w21Longug017_2]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w21Longug017_3]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w21Longug017_4]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w21Longug017_5]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w21Longug017_6]
  exact w21Longug017_7

private def cML_w21Longug018 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 246, 257, 267, 276, 284, 291, 297, 302, 306, 309, 311]
private def rIL_w21Longug018 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308]
private theorem cMF_w21Longug018 : cFastB 35 35 12 167 35 35 = 312 := by decide +kernel
private theorem root_w21Longug018 : Nat.sqrt 312 = 17 := by decide +kernel
private theorem cm_w21Longug018 : buildCMid 35 35 12 167 (nmin (132 + 1) 35) 0 = cML_w21Longug018 := by decide +kernel
private theorem rl_w21Longug018 : buildRInf 11 312 200 1 = rIL_w21Longug018 := by decide +kernel
private theorem w21Longug018_0 : pluckerChunk 132 35 35 12 167 11 17 cML_w21Longug018 rIL_w21Longug018 312 26 176 0 0 = (189966, 2628996) := by decide +kernel
private theorem w21Longug018_1 : pluckerChunk 132 35 35 12 167 11 17 cML_w21Longug018 rIL_w21Longug018 312 26 150 189966 2628996 = (902811, 17792787) := by decide +kernel
private theorem w21Longug018_2 : pluckerChunk 132 35 35 12 167 11 17 cML_w21Longug018 rIL_w21Longug018 312 26 124 902811 17792787 = (1471249, 43295381) := by decide +kernel
private theorem w21Longug018_3 : pluckerChunk 132 35 35 12 167 11 17 cML_w21Longug018 rIL_w21Longug018 312 26 98 1471249 43295381 = (1828775, 68512703) := by decide +kernel
private theorem w21Longug018_4 : pluckerChunk 132 35 35 12 167 11 17 cML_w21Longug018 rIL_w21Longug018 312 26 72 1828775 68512703 = (1975799, 82518690) := by decide +kernel
private theorem w21Longug018_5 : pluckerChunk 132 35 35 12 167 11 17 cML_w21Longug018 rIL_w21Longug018 312 26 46 1975799 82518690 = (1983750, 83449219) := by decide +kernel
private theorem w21Longug018_6 : pluckerChunk 132 35 35 12 167 11 17 cML_w21Longug018 rIL_w21Longug018 312 26 20 1983750 83449219 = (1983750, 83449219) := by decide +kernel
private theorem w21Longug018_7 : pluckerChunk 132 35 35 12 167 11 17 cML_w21Longug018 rIL_w21Longug018 312 20 0 1983750 83449219 = (1983750, 83449219) := by decide +kernel
theorem w21Longug018 : pluckerUGFast 132 35 35 12 167 11 = (1983750, 83449219) := by
  apply pluckerUGFast_of_chunk cMF_w21Longug018 root_w21Longug018 cm_w21Longug018 rl_w21Longug018
  rw [show 35 + 167 = 26 + 176 by decide, pluckerChunk_add, Nat.zero_add, w21Longug018_0]
  rw [show 176 = 26 + 150 by decide, pluckerChunk_add, Nat.zero_add, w21Longug018_1]
  rw [show 150 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, w21Longug018_2]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, w21Longug018_3]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, w21Longug018_4]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, w21Longug018_5]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, w21Longug018_6]
  exact w21Longug018_7

theorem w21Longstats010 : triStatsFast 84 25 25 10 = (12760, 612920, 201850) := by decide +kernel

private theorem w21Longrank010_0 : triRankChunk 61 25 25 10 70 15 0 = 193940 := by decide +kernel
private theorem w21Longrank010_1 : triRankChunk 61 25 25 10 15 0 193940 = 227325 := by decide +kernel
theorem w21Longrank010 : triRankFastB 61 84 25 25 10 = 227325 := by
  apply triRankFastB_of_chunk
  rw [show 84 + 1 = 70 + 15 by decide, triRankChunk_add, Nat.zero_add, w21Longrank010_0]
  exact w21Longrank010_1

private def cML_w21Longug019 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_w21Longug019 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165]
private theorem cMF_w21Longug019 : cFastB 25 25 10 109 25 25 = 176 := by decide +kernel
private theorem root_w21Longug019 : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_w21Longug019 : buildCMid 25 25 10 109 (nmin (84 + 1) 25) 0 = cML_w21Longug019 := by decide +kernel
private theorem rl_w21Longug019 : buildRInf 5 176 200 1 = rIL_w21Longug019 := by decide +kernel
private theorem w21Longug019_0 : pluckerChunk 84 25 25 10 109 5 13 cML_w21Longug019 rIL_w21Longug019 176 26 108 0 0 = (116427, 919598) := by decide +kernel
private theorem w21Longug019_1 : pluckerChunk 84 25 25 10 109 5 13 cML_w21Longug019 rIL_w21Longug019 176 26 82 116427 919598 = (351692, 5660989) := by decide +kernel
private theorem w21Longug019_2 : pluckerChunk 84 25 25 10 109 5 13 cML_w21Longug019 rIL_w21Longug019 176 26 56 351692 5660989 = (468692, 10915069) := by decide +kernel
private theorem w21Longug019_3 : pluckerChunk 84 25 25 10 109 5 13 cML_w21Longug019 rIL_w21Longug019 176 26 30 468692 10915069 = (484512, 11955155) := by decide +kernel
private theorem w21Longug019_4 : pluckerChunk 84 25 25 10 109 5 13 cML_w21Longug019 rIL_w21Longug019 176 26 4 484512 11955155 = (484512, 11955155) := by decide +kernel
private theorem w21Longug019_5 : pluckerChunk 84 25 25 10 109 5 13 cML_w21Longug019 rIL_w21Longug019 176 4 0 484512 11955155 = (484512, 11955155) := by decide +kernel
theorem w21Longug019 : pluckerUGFast 84 25 25 10 109 5 = (484512, 11955155) := by
  apply pluckerUGFast_of_chunk cMF_w21Longug019 root_w21Longug019 cm_w21Longug019 rl_w21Longug019
  rw [show 25 + 109 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, w21Longug019_0]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, w21Longug019_1]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w21Longug019_2]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w21Longug019_3]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w21Longug019_4]
  exact w21Longug019_5


end Koala7039.Projection

end BundlePiece2

section BundlePiece3

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private def cML_w21Longug020 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_w21Longug020 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164]
private theorem cMF_w21Longug020 : cFastB 25 25 10 109 25 25 = 176 := by decide +kernel
private theorem root_w21Longug020 : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_w21Longug020 : buildCMid 25 25 10 109 (nmin (84 + 1) 25) 0 = cML_w21Longug020 := by decide +kernel
private theorem rl_w21Longug020 : buildRInf 8 176 200 1 = rIL_w21Longug020 := by decide +kernel
private theorem w21Longug020_0 : pluckerChunk 84 25 25 10 109 8 13 cML_w21Longug020 rIL_w21Longug020 176 26 108 0 0 = (111279, 1212986) := by decide +kernel
private theorem w21Longug020_1 : pluckerChunk 84 25 25 10 109 8 13 cML_w21Longug020 rIL_w21Longug020 176 26 82 111279 1212986 = (328956, 6419193) := by decide +kernel
private theorem w21Longug020_2 : pluckerChunk 84 25 25 10 109 8 13 cML_w21Longug020 rIL_w21Longug020 176 26 56 328956 6419193 = (427757, 11225752) := by decide +kernel
private theorem w21Longug020_3 : pluckerChunk 84 25 25 10 109 8 13 cML_w21Longug020 rIL_w21Longug020 176 26 30 427757 11225752 = (435646, 11770842) := by decide +kernel
private theorem w21Longug020_4 : pluckerChunk 84 25 25 10 109 8 13 cML_w21Longug020 rIL_w21Longug020 176 26 4 435646 11770842 = (435646, 11770842) := by decide +kernel
private theorem w21Longug020_5 : pluckerChunk 84 25 25 10 109 8 13 cML_w21Longug020 rIL_w21Longug020 176 4 0 435646 11770842 = (435646, 11770842) := by decide +kernel
theorem w21Longug020 : pluckerUGFast 84 25 25 10 109 8 = (435646, 11770842) := by
  apply pluckerUGFast_of_chunk cMF_w21Longug020 root_w21Longug020 cm_w21Longug020 rl_w21Longug020
  rw [show 25 + 109 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, w21Longug020_0]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, w21Longug020_1]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w21Longug020_2]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w21Longug020_3]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w21Longug020_4]
  exact w21Longug020_5

theorem w21Longstats011 : triStatsFast 123 32 32 11 = (28512, 1974698, 568348) := by decide +kernel

private theorem w21Longrank011_0 : triRankChunk 89 32 32 11 70 54 0 = 198440 := by decide +kernel
private theorem w21Longrank011_1 : triRankChunk 89 32 32 11 54 0 198440 = 752070 := by decide +kernel
theorem w21Longrank011 : triRankFastB 89 123 32 32 11 = 752070 := by
  apply triRankFastB_of_chunk
  rw [show 123 + 1 = 70 + 54 by decide, triRankChunk_add, Nat.zero_add, w21Longrank011_0]
  exact w21Longrank011_1

private def cML_w21Longug021 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 198, 209, 219, 228, 236, 243, 249, 254, 258, 261, 263]
private def rIL_w21Longug021 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261]
private theorem cMF_w21Longug021 : cFastB 32 32 11 155 32 32 = 264 := by decide +kernel
private theorem root_w21Longug021 : Nat.sqrt 264 = 16 := by decide +kernel
private theorem cm_w21Longug021 : buildCMid 32 32 11 155 (nmin (123 + 1) 32) 0 = cML_w21Longug021 := by decide +kernel
private theorem rl_w21Longug021 : buildRInf 14 264 200 1 = rIL_w21Longug021 := by decide +kernel
private theorem w21Longug021_0 : pluckerChunk 123 32 32 11 155 14 16 cML_w21Longug021 rIL_w21Longug021 264 26 161 0 0 = (168915, 2846740) := by decide +kernel
private theorem w21Longug021_1 : pluckerChunk 123 32 32 11 155 14 16 cML_w21Longug021 rIL_w21Longug021 264 26 135 168915 2846740 = (710666, 16945858) := by decide +kernel
private theorem w21Longug021_2 : pluckerChunk 123 32 32 11 155 14 16 cML_w21Longug021 rIL_w21Longug021 264 26 109 710666 16945858 = (1098820, 36640026) := by decide +kernel
private theorem w21Longug021_3 : pluckerChunk 123 32 32 11 155 14 16 cML_w21Longug021 rIL_w21Longug021 264 26 83 1098820 36640026 = (1308510, 52604026) := by decide +kernel
private theorem w21Longug021_4 : pluckerChunk 123 32 32 11 155 14 16 cML_w21Longug021 rIL_w21Longug021 264 26 57 1308510 52604026 = (1351800, 56871990) := by decide +kernel
private theorem w21Longug021_5 : pluckerChunk 123 32 32 11 155 14 16 cML_w21Longug021 rIL_w21Longug021 264 26 31 1351800 56871990 = (1351800, 56871990) := by decide +kernel
private theorem w21Longug021_6 : pluckerChunk 123 32 32 11 155 14 16 cML_w21Longug021 rIL_w21Longug021 264 26 5 1351800 56871990 = (1351800, 56871990) := by decide +kernel
private theorem w21Longug021_7 : pluckerChunk 123 32 32 11 155 14 16 cML_w21Longug021 rIL_w21Longug021 264 5 0 1351800 56871990 = (1351800, 56871990) := by decide +kernel
theorem w21Longug021 : pluckerUGFast 123 32 32 11 155 14 = (1351800, 56871990) := by
  apply pluckerUGFast_of_chunk cMF_w21Longug021 root_w21Longug021 cm_w21Longug021 rl_w21Longug021
  rw [show 32 + 155 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, w21Longug021_0]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, w21Longug021_1]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, w21Longug021_2]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, w21Longug021_3]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, w21Longug021_4]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w21Longug021_5]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w21Longug021_6]
  exact w21Longug021_7

private def cML_w21Longug022 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 198, 209, 219, 228, 236, 243, 249, 254, 258, 261, 263]
private def rIL_w21Longug022 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255]
private theorem cMF_w21Longug022 : cFastB 32 32 11 155 32 32 = 264 := by decide +kernel
private theorem root_w21Longug022 : Nat.sqrt 264 = 16 := by decide +kernel
private theorem cm_w21Longug022 : buildCMid 32 32 11 155 (nmin (123 + 1) 32) 0 = cML_w21Longug022 := by decide +kernel
private theorem rl_w21Longug022 : buildRInf 10 264 200 1 = rIL_w21Longug022 := by decide +kernel
private theorem w21Longug022_0 : pluckerChunk 123 32 32 11 155 10 16 cML_w21Longug022 rIL_w21Longug022 264 26 161 0 0 = (175819, 2259620) := by decide +kernel
private theorem w21Longug022_1 : pluckerChunk 123 32 32 11 155 10 16 cML_w21Longug022 rIL_w21Longug022 264 26 135 175819 2259620 = (745839, 14672922) := by decide +kernel
private theorem w21Longug022_2 : pluckerChunk 123 32 32 11 155 10 16 cML_w21Longug022 rIL_w21Longug022 264 26 109 745839 14672922 = (1164283, 34065438) := by decide +kernel
private theorem w21Longug022_3 : pluckerChunk 123 32 32 11 155 10 16 cML_w21Longug022 rIL_w21Longug022 264 26 83 1164283 34065438 = (1404263, 51302866) := by decide +kernel
private theorem w21Longug022_4 : pluckerChunk 123 32 32 11 155 10 16 cML_w21Longug022 rIL_w21Longug022 264 26 57 1404263 51302866 = (1470929, 57646400) := by decide +kernel
private theorem w21Longug022_5 : pluckerChunk 123 32 32 11 155 10 16 cML_w21Longug022 rIL_w21Longug022 264 26 31 1470929 57646400 = (1471063, 57662294) := by decide +kernel
private theorem w21Longug022_6 : pluckerChunk 123 32 32 11 155 10 16 cML_w21Longug022 rIL_w21Longug022 264 26 5 1471063 57662294 = (1471063, 57662294) := by decide +kernel
private theorem w21Longug022_7 : pluckerChunk 123 32 32 11 155 10 16 cML_w21Longug022 rIL_w21Longug022 264 5 0 1471063 57662294 = (1471063, 57662294) := by decide +kernel
theorem w21Longug022 : pluckerUGFast 123 32 32 11 155 10 = (1471063, 57662294) := by
  apply pluckerUGFast_of_chunk cMF_w21Longug022 root_w21Longug022 cm_w21Longug022 rl_w21Longug022
  rw [show 32 + 155 = 26 + 161 by decide, pluckerChunk_add, Nat.zero_add, w21Longug022_0]
  rw [show 161 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, w21Longug022_1]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, w21Longug022_2]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, w21Longug022_3]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, w21Longug022_4]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, w21Longug022_5]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, w21Longug022_6]
  exact w21Longug022_7

theorem w21Longstats012 : triStatsFast 96 28 27 10 = (17278, 945627, 301041) := by decide +kernel

private theorem w21Longrank012_0 : triRankChunk 70 28 27 10 70 27 0 = 216232 := by decide +kernel
private theorem w21Longrank012_1 : triRankChunk 70 28 27 10 27 0 216232 = 356305 := by decide +kernel
theorem w21Longrank012 : triRankFastB 70 96 28 27 10 = 356305 := by
  apply triRankFastB_of_chunk
  rw [show 96 + 1 = 70 + 27 by decide, triRankChunk_add, Nat.zero_add, w21Longrank012_0]
  exact w21Longrank012_1

private def cML_w21Longug023 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 164, 173, 181, 188, 194, 199, 203, 206]
private def rIL_w21Longug023 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207]
private theorem cMF_w21Longug023 : cFastB 28 27 10 124 27 28 = 208 := by decide +kernel
private theorem root_w21Longug023 : Nat.sqrt 208 = 14 := by decide +kernel
private theorem cm_w21Longug023 : buildCMid 28 27 10 124 (nmin (96 + 1) 27) 0 = cML_w21Longug023 := by decide +kernel
private theorem rl_w21Longug023 : buildRInf 9 208 200 1 = rIL_w21Longug023 := by decide +kernel
private theorem w21Longug023_0 : pluckerChunk 96 28 27 10 124 9 14 cML_w21Longug023 rIL_w21Longug023 208 26 126 0 0 = (130155, 1548082) := by decide +kernel
private theorem w21Longug023_1 : pluckerChunk 96 28 27 10 124 9 14 cML_w21Longug023 rIL_w21Longug023 208 26 100 130155 1548082 = (449055, 8909480) := by decide +kernel
private theorem w21Longug023_2 : pluckerChunk 96 28 27 10 124 9 14 cML_w21Longug023 rIL_w21Longug023 208 26 74 449055 8909480 = (630015, 17637602) := by decide +kernel
private theorem w21Longug023_3 : pluckerChunk 96 28 27 10 124 9 14 cML_w21Longug023 rIL_w21Longug023 208 26 48 630015 17637602 = (675461, 20860722) := by decide +kernel
private theorem w21Longug023_4 : pluckerChunk 96 28 27 10 124 9 14 cML_w21Longug023 rIL_w21Longug023 208 26 22 675461 20860722 = (675462, 20860818) := by decide +kernel
private theorem w21Longug023_5 : pluckerChunk 96 28 27 10 124 9 14 cML_w21Longug023 rIL_w21Longug023 208 22 0 675462 20860818 = (675462, 20860818) := by decide +kernel
theorem w21Longug023 : pluckerUGFast 96 28 27 10 124 9 = (675462, 20860818) := by
  apply pluckerUGFast_of_chunk cMF_w21Longug023 root_w21Longug023 cm_w21Longug023 rl_w21Longug023
  rw [show 28 + 124 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, w21Longug023_0]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, w21Longug023_1]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, w21Longug023_2]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, w21Longug023_3]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, w21Longug023_4]
  exact w21Longug023_5

theorem w21Longstats013 : triStatsFast 73 20 20 6 = (6720, 277690, 81396) := endProjstats030

theorem w21Longrank013 : triRankFastB 53 73 20 20 6 = 105924 := endProjrank030

theorem w21Longug024 : pluckerUGFast 73 20 20 6 93 2 = (245536, 4912501) := endProjug053

theorem w21Longug025 : pluckerUGFast 73 20 20 6 93 6 = (206552, 4815676) := endProjug054

theorem w21Longstats014 : triStatsFast 66 18 18 6 = (5278, 197106, 58450) := endProjstats031


end Koala7039.Projection

end BundlePiece3

section BundlePiece4

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w21Longrank014 : triRankFastB 48 66 18 18 6 = 75607 := endProjrank031

theorem w21Longug026 : pluckerUGFast 66 18 18 6 84 2 = (172922, 3163994) := endProjug055

theorem w21Longug027 : pluckerUGFast 66 18 18 6 84 6 = (143552, 3093699) := endProjug056

theorem w21Longstats015 : triStatsFast 62 17 17 6 = (4578, 160706, 48258) := endProjstats079

theorem w21Longrank015 : triRankFastB 45 62 17 17 6 = 61306 := endProjrank079

theorem w21Longug028 : pluckerUGFast 62 17 17 6 79 1 = (149274, 2437113) := endProjug155

theorem w21Longug029 : pluckerUGFast 62 17 17 6 79 6 = (115287, 2364827) := endProjug156

theorem w21Longstats016 : triStatsFast 66 18 18 5 = (4872, 181895, 52388) := endProjstats033

theorem w21Longrank016 : triRankFastB 48 66 18 18 5 = 69930 := endProjrank033

theorem w21Longug030 : pluckerUGFast 66 18 18 5 84 1 = (168621, 2937339) := endProjug059

theorem w21Longug031 : pluckerUGFast 66 18 18 5 84 5 = (137912, 2876355) := endProjug060

theorem w21Longstats017 : triStatsFast 85 24 24 8 = (11322, 546771, 167580) := endProjstats035

theorem w21Longrank017 : triRankFastB 62 85 24 24 8 = 208305 := endProjrank035


end Koala7039.Projection

end BundlePiece4

section BundlePiece5

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w21Longug032 : pluckerUGFast 85 24 24 8 109 10 = (368609, 10703291) := endProjug064

theorem w21Longug033 : pluckerUGFast 85 24 24 8 109 8 = (392046, 10821735) := endProjug065

theorem w21Longstats018 : triStatsFast 65 17 17 5 = (4485, 164164, 46003) := endProjstats034

theorem w21Longrank018 : triRankFastB 47 65 17 17 5 = 62958 := endProjrank034

theorem w21Longug034 : pluckerUGFast 65 17 17 5 82 1 = (152341, 2640486) := endProjug061

theorem w21Longug035 : pluckerUGFast 65 17 17 5 82 5 = (124594, 2587152) := endProjug062

theorem w21Longstats019 : triStatsFast 140 39 39 16 = (49572, 3938696, 1234744) := endProjstats043

theorem w21Longrank019 : triRankFastB 102 140 39 39 16 = 1491308 := endProjrank043

theorem w21Longug036 : pluckerUGFast 140 39 39 16 179 23 = (2341584, 121936171) := endProjug080

theorem w21Longug037 : pluckerUGFast 140 39 39 16 179 16 = (2663592, 125824325) := endProjug081

theorem w21Longstats020 : triStatsFast 132 36 36 14 = (39675, 2964815, 905855) := endProjstats018

theorem w21Longrank020 : triRankFastB 96 132 36 36 14 = 1125675 := endProjrank018

theorem w21Longug038 : pluckerUGFast 132 36 36 14 168 22 = (1759734, 87123054) := endProjug030


end Koala7039.Projection

end BundlePiece5

section BundlePiece6

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w21Longug039 : pluckerUGFast 132 36 36 14 168 14 = (2055893, 90417343) := endProjug031

theorem w21Longstats021 : triStatsFast 99 31 31 13 = (22477, 1280657, 443744) := endProjstats036

theorem w21Longrank021 : triRankFastB 73 99 31 31 13 = 483574 := endProjrank036

theorem w21Longug040 : pluckerUGFast 99 31 31 13 130 10 = (888970, 28281203) := endProjug066

theorem w21Longug041 : pluckerUGFast 99 31 31 13 130 2 = (1167354, 29254706) := endProjug067

theorem w21Longstats022 : triStatsFast 71 22 22 9 = (8540, 348425, 118875) := endProjstats037

theorem w21Longrank022 : triRankFastB 52 71 22 22 9 = 130596 := endProjrank037

private def cML_w21Longug042 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_w21Longug042 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139]
private theorem cMF_w21Longug042 : cFastB 22 22 9 93 22 22 = 140 := by decide +kernel
private theorem root_w21Longug042 : Nat.sqrt 140 = 11 := by decide +kernel
private theorem cm_w21Longug042 : buildCMid 22 22 9 93 (nmin (71 + 1) 22) 0 = cML_w21Longug042 := by decide +kernel
private theorem rl_w21Longug042 : buildRInf 4 140 200 1 = rIL_w21Longug042 := by decide +kernel
private theorem w21Longug042_0 : pluckerChunk 71 22 22 9 93 4 11 cML_w21Longug042 rIL_w21Longug042 140 26 89 0 0 = (91436, 657277) := by decide +kernel
private theorem w21Longug042_1 : pluckerChunk 71 22 22 9 93 4 11 cML_w21Longug042 rIL_w21Longug042 140 26 63 91436 657277 = (231465, 3623168) := by decide +kernel
private theorem w21Longug042_2 : pluckerChunk 71 22 22 9 93 4 11 cML_w21Longug042 rIL_w21Longug042 140 26 37 231465 3623168 = (277888, 5688185) := by decide +kernel
private theorem w21Longug042_3 : pluckerChunk 71 22 22 9 93 4 11 cML_w21Longug042 rIL_w21Longug042 140 26 11 277888 5688185 = (278340, 5717399) := by decide +kernel
private theorem w21Longug042_4 : pluckerChunk 71 22 22 9 93 4 11 cML_w21Longug042 rIL_w21Longug042 140 11 0 278340 5717399 = (278340, 5717399) := by decide +kernel
theorem w21Longug042 : pluckerUGFast 71 22 22 9 93 4 = (278340, 5717399) := by
  apply pluckerUGFast_of_chunk cMF_w21Longug042 root_w21Longug042 cm_w21Longug042 rl_w21Longug042
  rw [show 22 + 93 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w21Longug042_0]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w21Longug042_1]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w21Longug042_2]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w21Longug042_3]
  exact w21Longug042_4

theorem w21Longug043 : pluckerUGFast 71 22 22 9 93 1 = (326533, 5805474) := endProjug069

theorem w21Longstats023 : triStatsFast 56 16 16 6 = (3773, 120197, 37681) := endProjstats040

theorem w21Longrank023 : triRankFastB 41 56 16 16 6 = 46312 := endProjrank040

theorem w21Longug044 : pluckerUGFast 56 16 16 6 72 2 = (103679, 1624767) := endProjug073

theorem w21Longug045 : pluckerUGFast 56 16 16 6 72 1 = (110986, 1634177) := endProjug074


end Koala7039.Projection

end BundlePiece6

section BundlePiece7

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w21Longstats024 : triStatsFast 48 14 14 6 = (2646, 72429, 23436) := endProjstats044

theorem w21Longrank024 : triRankFastB 35 48 14 14 6 = 27566 := endProjrank044

theorem w21Longug046 : pluckerUGFast 48 14 14 6 62 1 = (66238, 844996) := endProjug084

theorem w21Longstats025 : triStatsFast 96 27 27 10 = (16533, 901527, 280181) := endProjstats039

theorem w21Longrank025 : triRankFastB 70 96 27 27 10 = 342650 := endProjrank039

theorem w21Longug047 : pluckerUGFast 96 27 27 10 123 18 = (506162, 18906440) := endProjug071

theorem w21Longug048 : pluckerUGFast 96 27 27 10 123 2 = (819195, 20639793) := endProjug072

theorem w21Longstats026 : triStatsFast 59 17 17 7 = (4532, 152284, 48716) := w141stats057

theorem w21Longrank026 : triRankFastB 43 59 17 17 7 = 57832 := w141rank057

theorem w21Longug049 : pluckerUGFast 59 17 17 7 76 1 = (141200, 2169628) := w141ug115

theorem w21Longug050 : pluckerUGFast 71 22 22 9 93 10 = (218457, 5474791) := endProjug075

private def cML_w21Longug051 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_w21Longug051 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126]
private theorem cMF_w21Longug051 : cFastB 22 22 9 93 22 22 = 140 := by decide +kernel
private theorem root_w21Longug051 : Nat.sqrt 140 = 11 := by decide +kernel
private theorem cm_w21Longug051 : buildCMid 22 22 9 93 (nmin (71 + 1) 22) 0 = cML_w21Longug051 := by decide +kernel
private theorem rl_w21Longug051 : buildRInf 7 140 200 1 = rIL_w21Longug051 := by decide +kernel
private theorem w21Longug051_0 : pluckerChunk 71 22 22 9 93 7 11 cML_w21Longug051 rIL_w21Longug051 140 26 89 0 0 = (86392, 886947) := by decide +kernel
private theorem w21Longug051_1 : pluckerChunk 71 22 22 9 93 7 11 cML_w21Longug051 rIL_w21Longug051 140 26 63 86392 886947 = (211785, 4032817) := by decide +kernel
private theorem w21Longug051_2 : pluckerChunk 71 22 22 9 93 7 11 cML_w21Longug051 rIL_w21Longug051 140 26 37 211785 4032817 = (244874, 5607666) := by decide +kernel
private theorem w21Longug051_3 : pluckerChunk 71 22 22 9 93 7 11 cML_w21Longug051 rIL_w21Longug051 140 26 11 244874 5607666 = (244874, 5607666) := by decide +kernel
private theorem w21Longug051_4 : pluckerChunk 71 22 22 9 93 7 11 cML_w21Longug051 rIL_w21Longug051 140 11 0 244874 5607666 = (244874, 5607666) := by decide +kernel
theorem w21Longug051 : pluckerUGFast 71 22 22 9 93 7 = (244874, 5607666) := by
  apply pluckerUGFast_of_chunk cMF_w21Longug051 root_w21Longug051 cm_w21Longug051 rl_w21Longug051
  rw [show 22 + 93 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, w21Longug051_0]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, w21Longug051_1]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, w21Longug051_2]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, w21Longug051_3]
  exact w21Longug051_4

theorem w21Longstats027 : triStatsFast 111 32 32 13 = (26880, 1699950, 547260) := endProjstats042


end Koala7039.Projection

end BundlePiece7

section BundlePiece8

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w21Longrank027 : triRankFastB 81 111 32 32 13 = 641164 := endProjrank042

theorem w21Longug052 : pluckerUGFast 111 32 32 13 143 22 = (920445, 40270701) := endProjug078

theorem w21Longug053 : pluckerUGFast 111 32 32 13 143 3 = (1506334, 44387958) := endProjug079

theorem w21Longstats028 : triStatsFast 104 32 32 14 = (25365, 1514965, 519685) := by decide +kernel

private theorem w21Longrank028_0 : triRankChunk 76 32 32 14 70 35 0 = 279555 := by decide +kernel
private theorem w21Longrank028_1 : triRankChunk 76 32 32 14 35 0 279555 = 562655 := by decide +kernel
theorem w21Longrank028 : triRankFastB 76 104 32 32 14 = 562655 := by
  apply triRankFastB_of_chunk
  rw [show 104 + 1 = 70 + 35 by decide, triRankChunk_add, Nat.zero_add, w21Longrank028_0]
  exact w21Longrank028_1

private def cML_w21Longug054 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_w21Longug054 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261]
private theorem cMF_w21Longug054 : cFastB 32 32 14 136 32 32 = 285 := by decide +kernel
private theorem root_w21Longug054 : Nat.sqrt 285 = 16 := by decide +kernel
private theorem cm_w21Longug054 : buildCMid 32 32 14 136 (nmin (104 + 1) 32) 0 = cML_w21Longug054 := by decide +kernel
private theorem rl_w21Longug054 : buildRInf 14 285 200 1 = rIL_w21Longug054 := by decide +kernel
private theorem w21Longug054_0 : pluckerChunk 104 32 32 14 136 14 16 cML_w21Longug054 rIL_w21Longug054 285 26 142 0 0 = (136367, 2297693) := by decide +kernel
private theorem w21Longug054_1 : pluckerChunk 104 32 32 14 136 14 16 cML_w21Longug054 rIL_w21Longug054 285 26 116 136367 2297693 = (585957, 13740767) := by decide +kernel
private theorem w21Longug054_2 : pluckerChunk 104 32 32 14 136 14 16 cML_w21Longug054 rIL_w21Longug054 285 26 90 585957 13740767 = (867992, 27788177) := by decide +kernel
private theorem w21Longug054_3 : pluckerChunk 104 32 32 14 136 14 16 cML_w21Longug054 rIL_w21Longug054 285 26 64 867992 27788177 = (959768, 34545240) := by decide +kernel
private theorem w21Longug054_4 : pluckerChunk 104 32 32 14 136 14 16 cML_w21Longug054 rIL_w21Longug054 285 26 38 959768 34545240 = (960597, 34624903) := by decide +kernel
private theorem w21Longug054_5 : pluckerChunk 104 32 32 14 136 14 16 cML_w21Longug054 rIL_w21Longug054 285 26 12 960597 34624903 = (960597, 34624903) := by decide +kernel
private theorem w21Longug054_6 : pluckerChunk 104 32 32 14 136 14 16 cML_w21Longug054 rIL_w21Longug054 285 12 0 960597 34624903 = (960597, 34624903) := by decide +kernel
theorem w21Longug054 : pluckerUGFast 104 32 32 14 136 14 = (960597, 34624903) := by
  apply pluckerUGFast_of_chunk cMF_w21Longug054 root_w21Longug054 cm_w21Longug054 rl_w21Longug054
  rw [show 32 + 136 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, w21Longug054_0]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w21Longug054_1]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w21Longug054_2]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w21Longug054_3]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w21Longug054_4]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w21Longug054_5]
  exact w21Longug054_6

private def cML_w21Longug055 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_w21Longug055 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247, 263, 280]
private theorem cMF_w21Longug055 : cFastB 32 32 14 136 32 32 = 285 := by decide +kernel
private theorem root_w21Longug055 : Nat.sqrt 285 = 16 := by decide +kernel
private theorem cm_w21Longug055 : buildCMid 32 32 14 136 (nmin (104 + 1) 32) 0 = cML_w21Longug055 := by decide +kernel
private theorem rl_w21Longug055 : buildRInf 2 285 200 1 = rIL_w21Longug055 := by decide +kernel
private theorem w21Longug055_0 : pluckerChunk 104 32 32 14 136 2 16 cML_w21Longug055 rIL_w21Longug055 285 26 142 0 0 = (157115, 761165) := by decide +kernel
private theorem w21Longug055_1 : pluckerChunk 104 32 32 14 136 2 16 cML_w21Longug055 rIL_w21Longug055 285 26 116 157115 761165 = (710904, 6888849) := by decide +kernel
private theorem w21Longug055_2 : pluckerChunk 104 32 32 14 136 2 16 cML_w21Longug055 rIL_w21Longug055 285 26 90 710904 6888849 = (1121835, 20232251) := by decide +kernel
private theorem w21Longug055_3 : pluckerChunk 104 32 32 14 136 2 16 cML_w21Longug055 rIL_w21Longug055 285 26 64 1121835 20232251 = (1340197, 32788114) := by decide +kernel
private theorem w21Longug055_4 : pluckerChunk 104 32 32 14 136 2 16 cML_w21Longug055 rIL_w21Longug055 285 26 38 1340197 32788114 = (1386763, 36490673) := by decide +kernel
private theorem w21Longug055_5 : pluckerChunk 104 32 32 14 136 2 16 cML_w21Longug055 rIL_w21Longug055 285 26 12 1386763 36490673 = (1386768, 36491188) := by decide +kernel
private theorem w21Longug055_6 : pluckerChunk 104 32 32 14 136 2 16 cML_w21Longug055 rIL_w21Longug055 285 12 0 1386768 36491188 = (1386768, 36491188) := by decide +kernel
theorem w21Longug055 : pluckerUGFast 104 32 32 14 136 2 = (1386768, 36491188) := by
  apply pluckerUGFast_of_chunk cMF_w21Longug055 root_w21Longug055 cm_w21Longug055 rl_w21Longug055
  rw [show 32 + 136 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, w21Longug055_0]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w21Longug055_1]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w21Longug055_2]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w21Longug055_3]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w21Longug055_4]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w21Longug055_5]
  exact w21Longug055_6

theorem w21Longstats029 : triStatsFast 71 21 21 9 = (7995, 324350, 106885) := endProjstats081

theorem w21Longrank029 : triRankFastB 52 71 21 21 9 = 123194 := endProjrank081

private def cML_w21Longug056 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_w21Longug056 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124]
private theorem cMF_w21Longug056 : cFastB 21 21 9 92 21 21 = 130 := by decide +kernel
private theorem root_w21Longug056 : Nat.sqrt 130 = 11 := by decide +kernel
private theorem cm_w21Longug056 : buildCMid 21 21 9 92 (nmin (71 + 1) 21) 0 = cML_w21Longug056 := by decide +kernel
private theorem rl_w21Longug056 : buildRInf 5 130 200 1 = rIL_w21Longug056 := by decide +kernel
private theorem w21Longug056_0 : pluckerChunk 71 21 21 9 92 5 11 cML_w21Longug056 rIL_w21Longug056 130 26 87 0 0 = (87584, 734826) := by decide +kernel
private theorem w21Longug056_1 : pluckerChunk 71 21 21 9 92 5 11 cML_w21Longug056 rIL_w21Longug056 130 26 61 87584 734826 = (211262, 3638600) := by decide +kernel
private theorem w21Longug056_2 : pluckerChunk 71 21 21 9 92 5 11 cML_w21Longug056 rIL_w21Longug056 130 26 35 211262 3638600 = (248316, 5358558) := by decide +kernel
private theorem w21Longug056_3 : pluckerChunk 71 21 21 9 92 5 11 cML_w21Longug056 rIL_w21Longug056 130 26 9 248316 5358558 = (248403, 5364416) := by decide +kernel
private theorem w21Longug056_4 : pluckerChunk 71 21 21 9 92 5 11 cML_w21Longug056 rIL_w21Longug056 130 9 0 248403 5364416 = (248403, 5364416) := by decide +kernel
theorem w21Longug056 : pluckerUGFast 71 21 21 9 92 5 = (248403, 5364416) := by
  apply pluckerUGFast_of_chunk cMF_w21Longug056 root_w21Longug056 cm_w21Longug056 rl_w21Longug056
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w21Longug056_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w21Longug056_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w21Longug056_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w21Longug056_3]
  exact w21Longug056_4

theorem w21Longug057 : pluckerUGFast 71 21 21 9 92 1 = (304105, 5475618) := endProjug162

theorem w21Longstats030 : triStatsFast 52 15 15 6 = (3185, 94325, 30037) := endProjstats064

theorem w21Longrank030 : triRankFastB 38 52 15 15 6 = 36134 := endProjrank064


end Koala7039.Projection

end BundlePiece8

section BundlePiece9

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w21Longug058 : pluckerUGFast 52 15 15 6 67 1 = (86716, 1191345) := endProjug163

theorem w21Longug059 : pluckerUGFast 52 15 15 6 67 0 = (94281, 1196578) := endProjug124

theorem w21Longstats031 : triStatsFast 41 12 12 5 = (1728, 40412, 13036) := endProjstats045

theorem w21Longrank031 : triRankFastB 30 41 12 12 5 = 15555 := endProjrank045

theorem w21Longug060 : pluckerUGFast 41 12 12 5 53 0 = (40412, 408578) := endProjug086

theorem w21Longstats032 : triStatsFast 85 24 24 9 = (11840, 571880, 178430) := endProjstats046

theorem w21Longrank032 : triRankFastB 62 85 24 24 9 = 217615 := endProjrank046

theorem w21Longug061 : pluckerUGFast 85 24 24 9 109 16 = (320797, 10637052) := endProjug087

theorem w21Longug062 : pluckerUGFast 85 24 24 9 109 1 = (540620, 11651825) := endProjug088

theorem w21Longug063 : pluckerUGFast 48 14 14 6 62 0 = (72429, 849039) := endProjug085

theorem w21Longstats033 : triStatsFast 63 19 19 7 = (5668, 204464, 67104) := endProjstats047

theorem w21Longrank033 : triRankFastB 46 63 19 19 7 = 76935 := endProjrank047

theorem w21Longug064 : pluckerUGFast 63 19 19 7 82 8 = (133910, 2919481) := endProjug089


end Koala7039.Projection

end BundlePiece9

section BundlePiece10

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w21Longug065 : pluckerUGFast 63 19 19 7 82 1 = (190095, 3064835) := endProjug090

theorem w21Longstats034 : triStatsFast 53 16 16 6 = (3542, 107492, 35308) := endProjstats038

theorem w21Longrank034 : triRankFastB 39 53 16 16 6 = 41306 := endProjrank038

theorem w21Longug066 : pluckerUGFast 53 16 16 6 69 5 = (77077, 1323375) := endProjug091

theorem w21Longug067 : pluckerUGFast 53 16 16 6 69 0 = (107360, 1371795) := endProjug092

theorem w21Longstats035 : triStatsFast 105 31 31 12 = (23530, 1411540, 460668) := endProjstats048

theorem w21Longrank035 : triRankFastB 77 105 31 31 12 = 535310 := endProjrank048

theorem w21Longug068 : pluckerUGFast 105 31 31 12 136 21 = (758632, 31403293) := endProjug093

theorem w21Longug069 : pluckerUGFast 105 31 31 12 136 2 = (1291921, 34768914) := endProjug094

theorem w21Longstats036 : triStatsFast 102 32 32 14 = (24795, 1455970, 507695) := endProjstats049

theorem w21Longrank036 : triRankFastB 75 102 32 32 14 = 545544 := endProjrank049

theorem w21Longug070 : pluckerUGFast 102 32 32 14 134 16 = (868230, 31963687) := endProjug095

theorem w21Longug071 : pluckerUGFast 102 32 32 14 134 1 = (1389513, 34288188) := endProjug096


end Koala7039.Projection

end BundlePiece10

section BundlePiece11

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w21Longstats037 : triStatsFast 68 21 21 9 = (7605, 297050, 101530) := w141stats046

theorem w21Longrank037 : triRankFastB 50 68 21 21 9 = 112531 := w141rank046

private def cML_w21Longug072 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_w21Longug072 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119]
private theorem cMF_w21Longug072 : cFastB 21 21 9 89 21 21 = 130 := by decide +kernel
private theorem root_w21Longug072 : Nat.sqrt 130 = 11 := by decide +kernel
private theorem cm_w21Longug072 : buildCMid 21 21 9 89 (nmin (68 + 1) 21) 0 = cML_w21Longug072 := by decide +kernel
private theorem rl_w21Longug072 : buildRInf 6 130 200 1 = rIL_w21Longug072 := by decide +kernel
private theorem w21Longug072_0 : pluckerChunk 68 21 21 9 89 6 11 cML_w21Longug072 rIL_w21Longug072 130 26 84 0 0 = (81134, 765016) := by decide +kernel
private theorem w21Longug072_1 : pluckerChunk 68 21 21 9 89 6 11 cML_w21Longug072 rIL_w21Longug072 130 26 58 81134 765016 = (190225, 3451292) := by decide +kernel
private theorem w21Longug072_2 : pluckerChunk 68 21 21 9 89 6 11 cML_w21Longug072 rIL_w21Longug072 130 26 32 190225 3451292 = (215204, 4613417) := by decide +kernel
private theorem w21Longug072_3 : pluckerChunk 68 21 21 9 89 6 11 cML_w21Longug072 rIL_w21Longug072 130 26 6 215204 4613417 = (215204, 4613417) := by decide +kernel
private theorem w21Longug072_4 : pluckerChunk 68 21 21 9 89 6 11 cML_w21Longug072 rIL_w21Longug072 130 6 0 215204 4613417 = (215204, 4613417) := by decide +kernel
theorem w21Longug072 : pluckerUGFast 68 21 21 9 89 6 = (215204, 4613417) := by
  apply pluckerUGFast_of_chunk cMF_w21Longug072 root_w21Longug072 cm_w21Longug072 rl_w21Longug072
  rw [show 21 + 89 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w21Longug072_0]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w21Longug072_1]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w21Longug072_2]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w21Longug072_3]
  exact w21Longug072_4

theorem w21Longug073 : pluckerUGFast 68 21 21 9 89 0 = (296993, 4764680) := w141ug091

theorem w21Longstats038 : triStatsFast 49 15 15 6 = (2975, 83615, 28000) := by decide +kernel

private theorem w21Longrank038_0 : triRankChunk 36 15 15 6 50 0 0 = 31933 := by decide +kernel
theorem w21Longrank038 : triRankFastB 36 49 15 15 6 = 31933 := by
  apply triRankFastB_of_chunk
  exact w21Longrank038_0

private def cML_w21Longug074 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_w21Longug074 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem cMF_w21Longug074 : cFastB 15 15 6 64 15 15 = 70 := by decide +kernel
private theorem root_w21Longug074 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_w21Longug074 : buildCMid 15 15 6 64 (nmin (49 + 1) 15) 0 = cML_w21Longug074 := by decide +kernel
private theorem rl_w21Longug074 : buildRInf 1 70 200 1 = rIL_w21Longug074 := by decide +kernel
private theorem w21Longug074_0 : pluckerChunk 49 15 15 6 64 1 8 cML_w21Longug074 rIL_w21Longug074 70 26 53 0 0 = (42855, 233986) := by decide +kernel
private theorem w21Longug074_1 : pluckerChunk 49 15 15 6 64 1 8 cML_w21Longug074 rIL_w21Longug074 70 26 27 42855 233986 = (75265, 931360) := by decide +kernel
private theorem w21Longug074_2 : pluckerChunk 49 15 15 6 64 1 8 cML_w21Longug074 rIL_w21Longug074 70 26 1 75265 931360 = (76510, 981611) := by decide +kernel
private theorem w21Longug074_3 : pluckerChunk 49 15 15 6 64 1 8 cML_w21Longug074 rIL_w21Longug074 70 1 0 76510 981611 = (76510, 981611) := by decide +kernel
theorem w21Longug074 : pluckerUGFast 49 15 15 6 64 1 = (76510, 981611) := by
  apply pluckerUGFast_of_chunk cMF_w21Longug074 root_w21Longug074 cm_w21Longug074 rl_w21Longug074
  rw [show 15 + 64 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w21Longug074_0]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w21Longug074_1]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w21Longug074_2]
  exact w21Longug074_3

private def cML_w21Longug075 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_w21Longug075 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_w21Longug075 : cFastB 15 15 6 64 15 15 = 70 := by decide +kernel
private theorem root_w21Longug075 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_w21Longug075 : buildCMid 15 15 6 64 (nmin (49 + 1) 15) 0 = cML_w21Longug075 := by decide +kernel
private theorem rl_w21Longug075 : buildRInf 0 70 200 1 = rIL_w21Longug075 := by decide +kernel
private theorem w21Longug075_0 : pluckerChunk 49 15 15 6 64 0 8 cML_w21Longug075 rIL_w21Longug075 70 26 53 0 0 = (44507, 181936) := by decide +kernel
private theorem w21Longug075_1 : pluckerChunk 49 15 15 6 64 0 8 cML_w21Longug075 rIL_w21Longug075 70 26 27 44507 181936 = (81238, 896705) := by decide +kernel
private theorem w21Longug075_2 : pluckerChunk 49 15 15 6 64 0 8 cML_w21Longug075 rIL_w21Longug075 70 26 1 81238 896705 = (83574, 986505) := by decide +kernel
private theorem w21Longug075_3 : pluckerChunk 49 15 15 6 64 0 8 cML_w21Longug075 rIL_w21Longug075 70 1 0 83574 986505 = (83574, 986505) := by decide +kernel
theorem w21Longug075 : pluckerUGFast 49 15 15 6 64 0 = (83574, 986505) := by
  apply pluckerUGFast_of_chunk cMF_w21Longug075 root_w21Longug075 cm_w21Longug075 rl_w21Longug075
  rw [show 15 + 64 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w21Longug075_0]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w21Longug075_1]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w21Longug075_2]
  exact w21Longug075_3

theorem w21Longstats039 : triStatsFast 37 10 10 4 = (1155, 24150, 7215) := endProjstats056

theorem w21Longrank039 : triRankFastB 27 37 10 10 4 = 9470 := endProjrank056

theorem w21Longug076 : pluckerUGFast 37 10 10 4 47 0 = (24150, 226866) := endProjug107

theorem w21Longstats040 : triStatsFast 81 23 23 8 = (10152, 467520, 144876) := endProjstats053

theorem w21Longrank040 : triRankFastB 59 81 23 23 8 = 177300 := endProjrank053


end Koala7039.Projection

end BundlePiece11

section BundlePiece12

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w21Longug077 : pluckerUGFast 81 23 23 8 104 15 = (264553, 8316519) := endProjug102

theorem w21Longug078 : pluckerUGFast 81 23 23 8 104 1 = (440330, 9081902) := endProjug103

theorem w21Longstats041 : triStatsFast 45 13 13 5 = (2133, 54666, 17297) := endProjstats054

theorem w21Longrank041 : triRankFastB 33 45 13 13 5 = 21180 := endProjrank054

theorem w21Longug079 : pluckerUGFast 45 13 13 5 58 1 = (49719, 601944) := endProjug117

theorem w21Longug080 : pluckerUGFast 45 13 13 5 58 0 = (54628, 605457) := endProjug104

theorem w21Longstats042 : triStatsFast 55 16 16 6 = (3696, 115885, 36890) := endProjstats055

theorem w21Longrank042 : triRankFastB 40 55 16 16 6 = 43771 := endProjrank055

theorem w21Longug081 : pluckerUGFast 55 16 16 6 71 7 = (76411, 1470056) := endProjug105

theorem w21Longug082 : pluckerUGFast 55 16 16 6 71 0 = (115747, 1547490) := endProjug106

theorem w21Longstats043 : triStatsFast 49 14 14 5 = (2580, 71905, 22335) := endProjstats051

theorem w21Longrank043 : triRankFastB 36 49 14 14 5 = 28020 := endProjrank051

theorem w21Longug083 : pluckerUGFast 49 14 14 5 63 4 = (53761, 840811) := endProjug108


end Koala7039.Projection

end BundlePiece12

section BundlePiece13

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w21Longug084 : pluckerUGFast 49 14 14 5 63 0 = (71782, 865907) := endProjug100

theorem w21Longstats044 : triStatsFast 93 27 27 10 = (15939, 845097, 269852) := endProjstats057

theorem w21Longrank044 : triRankFastB 68 93 27 27 10 = 320473 := endProjrank057

theorem w21Longug085 : pluckerUGFast 93 27 27 10 120 18 = (464621, 16918208) := endProjug109

theorem w21Longug086 : pluckerUGFast 93 27 27 10 120 1 = (801967, 18640133) := endProjug110

theorem w21Longstats045 : triStatsFast 83 26 26 11 = (13632, 651152, 225518) := endProjstats082

theorem w21Longrank045 : triRankFastB 61 83 26 26 11 = 244562 := endProjrank082

theorem w21Longug087 : pluckerUGFast 83 26 26 11 109 10 = (429264, 11993508) := endProjug164

theorem w21Longug088 : pluckerUGFast 83 26 26 11 109 0 = (650945, 12594044) := endProjug165

theorem w21Longstats046 : triStatsFast 64 20 20 8 = (6435, 236886, 81072) := endProjstats060

theorem w21Longrank046 : triRankFastB 47 64 20 20 8 = 89312 := endProjrank060

private def cML_w21Longug089 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_w21Longug089 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111]
private theorem cMF_w21Longug089 : cFastB 20 20 8 84 20 20 = 117 := by decide +kernel
private theorem root_w21Longug089 : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_w21Longug089 : buildCMid 20 20 8 84 (nmin (64 + 1) 20) 0 = cML_w21Longug089 := by decide +kernel
private theorem rl_w21Longug089 : buildRInf 5 117 200 1 = rIL_w21Longug089 := by decide +kernel
private theorem w21Longug089_0 : pluckerChunk 64 20 20 8 84 5 10 cML_w21Longug089 rIL_w21Longug089 117 26 78 0 0 = (72973, 631684) := by decide +kernel
private theorem w21Longug089_1 : pluckerChunk 64 20 20 8 84 5 10 cML_w21Longug089 rIL_w21Longug089 117 26 52 72973 631684 = (161199, 2766030) := by decide +kernel
private theorem w21Longug089_2 : pluckerChunk 64 20 20 8 84 5 10 cML_w21Longug089 rIL_w21Longug089 117 26 26 161199 2766030 = (176914, 3477587) := by decide +kernel
private theorem w21Longug089_3 : pluckerChunk 64 20 20 8 84 5 10 cML_w21Longug089 rIL_w21Longug089 117 26 0 176914 3477587 = (176914, 3477587) := by decide +kernel
theorem w21Longug089 : pluckerUGFast 64 20 20 8 84 5 = (176914, 3477587) := by
  apply pluckerUGFast_of_chunk cMF_w21Longug089 root_w21Longug089 cm_w21Longug089 rl_w21Longug089
  rw [show 20 + 84 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w21Longug089_0]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w21Longug089_1]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w21Longug089_2]
  exact w21Longug089_3

theorem w21Longug090 : pluckerUGFast 64 20 20 8 84 0 = (236727, 3576883) := endProjug116


end Koala7039.Projection

end BundlePiece13

section BundlePiece14

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private def cML_w21Longug091 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_w21Longug091 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63]
private theorem cMF_w21Longug091 : cFastB 15 15 6 67 15 15 = 70 := by decide +kernel
private theorem root_w21Longug091 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_w21Longug091 : buildCMid 15 15 6 67 (nmin (52 + 1) 15) 0 = cML_w21Longug091 := by decide +kernel
private theorem rl_w21Longug091 : buildRInf 2 70 200 1 = rIL_w21Longug091 := by decide +kernel
private theorem w21Longug091_0 : pluckerChunk 52 15 15 6 67 2 8 cML_w21Longug091 rIL_w21Longug091 70 26 56 0 0 = (44735, 302915) := by decide +kernel
private theorem w21Longug091_1 : pluckerChunk 52 15 15 6 67 2 8 cML_w21Longug091 rIL_w21Longug091 70 26 30 44735 302915 = (79082, 1116377) := by decide +kernel
private theorem w21Longug091_2 : pluckerChunk 52 15 15 6 67 2 8 cML_w21Longug091 rIL_w21Longug091 70 26 4 79082 1116377 = (80657, 1183604) := by decide +kernel
private theorem w21Longug091_3 : pluckerChunk 52 15 15 6 67 2 8 cML_w21Longug091 rIL_w21Longug091 70 4 0 80657 1183604 = (80657, 1183604) := by decide +kernel
theorem w21Longug091 : pluckerUGFast 52 15 15 6 67 2 = (80657, 1183604) := by
  apply pluckerUGFast_of_chunk cMF_w21Longug091 root_w21Longug091 cm_w21Longug091 rl_w21Longug091
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w21Longug091_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w21Longug091_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w21Longug091_2]
  exact w21Longug091_3

theorem w21Longstats047 : triStatsFast 40 11 11 4 = (1420, 32160, 9650) := endProjstats009

theorem w21Longrank047 : triRankFastB 29 40 11 11 4 = 12350 := endProjrank009

theorem w21Longug092 : pluckerUGFast 40 11 11 4 51 0 = (32126, 323562) := endProjug017

theorem w21Longstats048 : triStatsFast 40 10 10 3 = (1152, 25816, 6920) := endProjstats061

theorem w21Longrank048 : triRankFastB 29 40 10 10 3 = 10180 := endProjrank061

theorem w21Longug093 : pluckerUGFast 40 10 10 3 50 0 = (25714, 266691) := endProjug118

theorem w21Longstats049 : triStatsFast 74 21 21 8 = (8127, 341922, 107214) := endProjstats062

theorem w21Longrank049 : triRankFastB 54 74 21 21 8 = 130311 := endProjrank062

theorem w21Longug094 : pluckerUGFast 74 21 21 8 95 14 = (191461, 5546578) := endProjug119

theorem w21Longug095 : pluckerUGFast 74 21 21 8 95 0 = (341491, 6099219) := endProjug120

theorem w21Longug096 : pluckerUGFast 49 14 14 5 63 1 = (65757, 861247) := endProjug099

theorem w21Longstats050 : triStatsFast 63 18 18 7 = (5280, 189256, 59732) := w141stats044


end Koala7039.Projection

end BundlePiece14

section BundlePiece15

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w21Longrank050 : triRankFastB 46 63 18 18 7 = 72280 := w141rank044

private def cML_w21Longug097 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_w21Longug097 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88]
private theorem cMF_w21Longug097 : cFastB 18 18 7 81 18 18 = 96 := by decide +kernel
private theorem root_w21Longug097 : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_w21Longug097 : buildCMid 18 18 7 81 (nmin (63 + 1) 18) 0 = cML_w21Longug097 := by decide +kernel
private theorem rl_w21Longug097 : buildRInf 8 96 200 1 = rIL_w21Longug097 := by decide +kernel
private theorem w21Longug097_0 : pluckerChunk 63 18 18 7 81 8 9 cML_w21Longug097 rIL_w21Longug097 96 26 73 0 0 = (60239, 745960) := by decide +kernel
private theorem w21Longug097_1 : pluckerChunk 63 18 18 7 81 8 9 cML_w21Longug097 rIL_w21Longug097 96 26 47 60239 745960 = (119077, 2466588) := by decide +kernel
private theorem w21Longug097_2 : pluckerChunk 63 18 18 7 81 8 9 cML_w21Longug097 rIL_w21Longug097 96 26 21 119077 2466588 = (124793, 2747711) := by decide +kernel
private theorem w21Longug097_3 : pluckerChunk 63 18 18 7 81 8 9 cML_w21Longug097 rIL_w21Longug097 96 21 0 124793 2747711 = (124793, 2747711) := by decide +kernel
theorem w21Longug097 : pluckerUGFast 63 18 18 7 81 8 = (124793, 2747711) := by
  apply pluckerUGFast_of_chunk cMF_w21Longug097 root_w21Longug097 cm_w21Longug097 rl_w21Longug097
  rw [show 18 + 81 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, w21Longug097_0]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, w21Longug097_1]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, w21Longug097_2]
  exact w21Longug097_3

theorem w21Longug098 : pluckerUGFast 63 18 18 7 81 0 = (189097, 2888295) := w141ug088

theorem w21Longstats051 : triStatsFast 144 46 46 20 = (69174, 5748435, 2039674) := endProjstats058

theorem w21Longrank051 : triRankFastB 106 144 46 46 20 = 2139837 := endProjrank058

theorem w21Longug099 : pluckerUGFast 144 46 46 20 190 30 = (2959815, 167801326) := endProjug111

theorem w21Longug100 : pluckerUGFast 144 46 46 20 190 0 = (5746897, 188652840) := endProjug112

theorem w21Longstats052 : triStatsFast 93 29 29 12 = (18603, 995124, 342849) := endProjstats065

theorem w21Longrank052 : triRankFastB 68 93 29 29 12 = 369255 := endProjrank065

theorem w21Longug101 : pluckerUGFast 93 29 29 12 122 11 = (659540, 20525513) := endProjug126

theorem w21Longug102 : pluckerUGFast 93 29 29 12 122 0 = (994588, 21510846) := endProjug127

theorem w21Longstats053 : triStatsFast 78 24 24 10 = (11055, 495110, 168465) := endProjstats066

theorem w21Longrank053 : triRankFastB 57 78 24 24 10 = 184686 := endProjrank066


end Koala7039.Projection

end BundlePiece15

section BundlePiece16

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w21Longug103 : pluckerUGFast 78 24 24 10 102 10 = (320829, 8602902) := endProjug128

theorem w21Longug104 : pluckerUGFast 78 24 24 10 102 0 = (494915, 9068902) := endProjug129

theorem w21Longug105 : pluckerUGFast 71 22 22 9 93 8 = (235602, 5567824) := endProjug166

theorem w21Longug106 : pluckerUGFast 71 22 22 9 93 0 = (348248, 5821264) := endProjug167

theorem w21Longstats054 : triStatsFast 71 21 21 8 = (7749, 314328, 102093) := endProjstats050

theorem w21Longrank054 : triRankFastB 52 71 21 21 8 = 119474 := endProjrank050

private def cML_w21Longug107 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w21Longug107 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112]
private theorem cMF_w21Longug107 : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_w21Longug107 : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w21Longug107 : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_w21Longug107 := by decide +kernel
private theorem rl_w21Longug107 : buildRInf 7 126 200 1 = rIL_w21Longug107 := by decide +kernel
private theorem w21Longug107_0 : pluckerChunk 71 21 21 8 92 7 11 cML_w21Longug107 rIL_w21Longug107 126 26 87 0 0 = (82832, 872008) := by decide +kernel
private theorem w21Longug107_1 : pluckerChunk 71 21 21 8 92 7 11 cML_w21Longug107 rIL_w21Longug107 126 26 61 82832 872008 = (193852, 3772269) := by decide +kernel
private theorem w21Longug107_2 : pluckerChunk 71 21 21 8 92 7 11 cML_w21Longug107 rIL_w21Longug107 126 26 35 193852 3772269 = (222027, 5137194) := by decide +kernel
private theorem w21Longug107_3 : pluckerChunk 71 21 21 8 92 7 11 cML_w21Longug107 rIL_w21Longug107 126 26 9 222027 5137194 = (222027, 5137194) := by decide +kernel
private theorem w21Longug107_4 : pluckerChunk 71 21 21 8 92 7 11 cML_w21Longug107 rIL_w21Longug107 126 9 0 222027 5137194 = (222027, 5137194) := by decide +kernel
theorem w21Longug107 : pluckerUGFast 71 21 21 8 92 7 = (222027, 5137194) := by
  apply pluckerUGFast_of_chunk cMF_w21Longug107 root_w21Longug107 cm_w21Longug107 rl_w21Longug107
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w21Longug107_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w21Longug107_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w21Longug107_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w21Longug107_3]
  exact w21Longug107_4

theorem w21Longug108 : pluckerUGFast 71 21 21 8 92 0 = (313918, 5326452) := endProjug098

private def cML_w21Longug109 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 83, 89, 94, 98, 101, 103]
private def rIL_w21Longug109 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99]
private theorem cMF_w21Longug109 : cFastB 19 19 7 82 19 19 = 104 := by decide +kernel
private theorem root_w21Longug109 : Nat.sqrt 104 = 10 := by decide +kernel
private theorem cm_w21Longug109 : buildCMid 19 19 7 82 (nmin (63 + 1) 19) 0 = cML_w21Longug109 := by decide +kernel
private theorem rl_w21Longug109 : buildRInf 5 104 200 1 = rIL_w21Longug109 := by decide +kernel
private theorem w21Longug109_0 : pluckerChunk 63 19 19 7 82 5 10 cML_w21Longug109 rIL_w21Longug109 104 26 75 0 0 = (67239, 603854) := by decide +kernel
private theorem w21Longug109_1 : pluckerChunk 63 19 19 7 82 5 10 cML_w21Longug109 rIL_w21Longug109 104 26 49 67239 603854 = (141287, 2470628) := by decide +kernel
private theorem w21Longug109_2 : pluckerChunk 63 19 19 7 82 5 10 cML_w21Longug109 rIL_w21Longug109 104 26 23 141287 2470628 = (152598, 2989892) := by decide +kernel
private theorem w21Longug109_3 : pluckerChunk 63 19 19 7 82 5 10 cML_w21Longug109 rIL_w21Longug109 104 23 0 152598 2989892 = (152598, 2989892) := by decide +kernel
theorem w21Longug109 : pluckerUGFast 63 19 19 7 82 5 = (152598, 2989892) := by
  apply pluckerUGFast_of_chunk cMF_w21Longug109 root_w21Longug109 cm_w21Longug109 rl_w21Longug109
  rw [show 19 + 82 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w21Longug109_0]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w21Longug109_1]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w21Longug109_2]
  exact w21Longug109_3

private def cML_w21Longug110 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 83, 89, 94, 98, 101, 103]
private def rIL_w21Longug110 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100]
private theorem cMF_w21Longug110 : cFastB 19 19 7 82 19 19 = 104 := by decide +kernel
private theorem root_w21Longug110 : Nat.sqrt 104 = 10 := by decide +kernel
private theorem cm_w21Longug110 : buildCMid 19 19 7 82 (nmin (63 + 1) 19) 0 = cML_w21Longug110 := by decide +kernel
private theorem rl_w21Longug110 : buildRInf 0 104 200 1 = rIL_w21Longug110 := by decide +kernel
private theorem w21Longug110_0 : pluckerChunk 63 19 19 7 82 0 10 cML_w21Longug110 rIL_w21Longug110 104 26 75 0 0 = (75402, 254623) := by decide +kernel
private theorem w21Longug110_1 : pluckerChunk 63 19 19 7 82 0 10 cML_w21Longug110 rIL_w21Longug110 104 26 49 75402 254623 = (173893, 1890281) := by decide +kernel
private theorem w21Longug110_2 : pluckerChunk 63 19 19 7 82 0 10 cML_w21Longug110 rIL_w21Longug110 104 26 23 173893 1890281 = (203967, 3066849) := by decide +kernel
private theorem w21Longug110_3 : pluckerChunk 63 19 19 7 82 0 10 cML_w21Longug110 rIL_w21Longug110 104 23 0 203967 3066849 = (204103, 3074839) := by decide +kernel
theorem w21Longug110 : pluckerUGFast 63 19 19 7 82 0 = (204103, 3074839) := by
  apply pluckerUGFast_of_chunk cMF_w21Longug110 root_w21Longug110 cm_w21Longug110 rl_w21Longug110
  rw [show 19 + 82 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, w21Longug110_0]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, w21Longug110_1]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, w21Longug110_2]
  exact w21Longug110_3

theorem w21Longstats055 : triStatsFast 59 17 17 6 = (4326, 145334, 45528) := endProjstats083

theorem w21Longrank055 : triRankFastB 43 59 17 17 6 = 55258 := endProjrank083

theorem w21Longug111 : pluckerUGFast 59 17 17 6 76 4 = (112724, 2034622) := endProjug168


end Koala7039.Projection

end BundlePiece16

section BundlePiece17

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w21Longug112 : pluckerUGFast 59 17 17 6 76 0 = (144994, 2080789) := endProjug169

theorem w21Longstats056 : triStatsFast 58 16 16 5 = (3672, 120642, 35703) := w141stats063

theorem w21Longrank056 : triRankFastB 42 58 16 16 5 = 45825 := w141rank063

private def cML_w21Longug113 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 57, 62, 66, 69, 71]
private def rIL_w21Longug113 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63]
private theorem cMF_w21Longug113 : cFastB 16 16 5 74 16 16 = 72 := by decide +kernel
private theorem root_w21Longug113 : Nat.sqrt 72 = 8 := by decide +kernel
private theorem cm_w21Longug113 : buildCMid 16 16 5 74 (nmin (58 + 1) 16) 0 = cML_w21Longug113 := by decide +kernel
private theorem rl_w21Longug113 : buildRInf 3 72 200 1 = rIL_w21Longug113 := by decide +kernel
private theorem w21Longug113_0 : pluckerChunk 58 16 16 5 74 3 8 cML_w21Longug113 rIL_w21Longug113 72 26 64 0 0 = (50477, 396142) := by decide +kernel
private theorem w21Longug113_1 : pluckerChunk 58 16 16 5 74 3 8 cML_w21Longug113 rIL_w21Longug113 72 26 38 50477 396142 = (94235, 1504990) := by decide +kernel
private theorem w21Longug113_2 : pluckerChunk 58 16 16 5 74 3 8 cML_w21Longug113 rIL_w21Longug113 72 26 12 94235 1504990 = (98426, 1693997) := by decide +kernel
private theorem w21Longug113_3 : pluckerChunk 58 16 16 5 74 3 8 cML_w21Longug113 rIL_w21Longug113 72 12 0 98426 1693997 = (98426, 1693997) := by decide +kernel
theorem w21Longug113 : pluckerUGFast 58 16 16 5 74 3 = (98426, 1693997) := by
  apply pluckerUGFast_of_chunk cMF_w21Longug113 root_w21Longug113 cm_w21Longug113 rl_w21Longug113
  rw [show 16 + 74 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w21Longug113_0]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w21Longug113_1]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w21Longug113_2]
  exact w21Longug113_3

theorem w21Longug114 : pluckerUGFast 58 16 16 5 74 0 = (120027, 1721140) := w141ug124

theorem w21Longstats057 : triStatsFast 48 14 14 5 = (2520, 68965, 21800) := by decide +kernel

private theorem w21Longrank057_0 : triRankChunk 35 14 14 5 49 0 0 = 26280 := by decide +kernel
theorem w21Longrank057 : triRankFastB 35 48 14 14 5 = 26280 := by
  apply triRankFastB_of_chunk
  exact w21Longrank057_0

private def cML_w21Longug115 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_w21Longug115 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55]
private theorem cMF_w21Longug115 : cFastB 14 14 5 62 14 14 = 60 := by decide +kernel
private theorem root_w21Longug115 : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_w21Longug115 : buildCMid 14 14 5 62 (nmin (48 + 1) 14) 0 = cML_w21Longug115 := by decide +kernel
private theorem rl_w21Longug115 : buildRInf 2 60 200 1 = rIL_w21Longug115 := by decide +kernel
private theorem w21Longug115_0 : pluckerChunk 48 14 14 5 62 2 7 cML_w21Longug115 rIL_w21Longug115 60 26 50 0 0 = (35957, 258295) := by decide +kernel
private theorem w21Longug115_1 : pluckerChunk 48 14 14 5 62 2 7 cML_w21Longug115 rIL_w21Longug115 60 26 24 35957 258295 = (58107, 789865) := by decide +kernel
private theorem w21Longug115_2 : pluckerChunk 48 14 14 5 62 2 7 cML_w21Longug115 rIL_w21Longug115 60 24 0 58107 789865 = (58331, 799497) := by decide +kernel
theorem w21Longug115 : pluckerUGFast 48 14 14 5 62 2 = (58331, 799497) := by
  apply pluckerUGFast_of_chunk cMF_w21Longug115 root_w21Longug115 cm_w21Longug115 rl_w21Longug115
  rw [show 14 + 62 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w21Longug115_0]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w21Longug115_1]
  exact w21Longug115_2

private def cML_w21Longug116 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_w21Longug116 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem cMF_w21Longug116 : cFastB 14 14 5 62 14 14 = 60 := by decide +kernel
private theorem root_w21Longug116 : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_w21Longug116 : buildCMid 14 14 5 62 (nmin (48 + 1) 14) 0 = cML_w21Longug116 := by decide +kernel
private theorem rl_w21Longug116 : buildRInf 0 60 200 1 = rIL_w21Longug116 := by decide +kernel
private theorem w21Longug116_0 : pluckerChunk 48 14 14 5 62 0 7 cML_w21Longug116 rIL_w21Longug116 60 26 50 0 0 = (38938, 173030) := by decide +kernel
private theorem w21Longug116_1 : pluckerChunk 48 14 14 5 62 0 7 cML_w21Longug116 rIL_w21Longug116 60 26 24 38938 173030 = (67600, 761086) := by decide +kernel
private theorem w21Longug116_2 : pluckerChunk 48 14 14 5 62 0 7 cML_w21Longug116 rIL_w21Longug116 60 24 0 67600 761086 = (68845, 809997) := by decide +kernel
theorem w21Longug116 : pluckerUGFast 48 14 14 5 62 0 = (68845, 809997) := by
  apply pluckerUGFast_of_chunk cMF_w21Longug116 root_w21Longug116 cm_w21Longug116 rl_w21Longug116
  rw [show 14 + 62 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, w21Longug116_0]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, w21Longug116_1]
  exact w21Longug116_2

theorem w21Longstats058 : triStatsFast 44 12 12 5 = (1872, 46604, 14155) := endProjstats084

theorem w21Longrank058 : triRankFastB 32 44 12 12 5 = 18003 := endProjrank084

theorem w21Longug117 : pluckerUGFast 44 12 12 5 56 1 = (42374, 510185) := endProjug170

theorem w21Longug118 : pluckerUGFast 44 12 12 5 56 0 = (46604, 512957) := endProjug171


end Koala7039.Projection

end BundlePiece17

section BundlePiece18

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w21Longstats059 : triStatsFast 44 12 12 4 = (1755, 43680, 12870) := endProjstats013

theorem w21Longrank059 : triRankFastB 32 44 12 12 4 = 16900 := endProjrank013

private def cML_w21Longug119 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_w21Longug119 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39]
private theorem cMF_w21Longug119 : cFastB 12 12 4 56 12 12 = 45 := by decide +kernel
private theorem root_w21Longug119 : Nat.sqrt 45 = 6 := by decide +kernel
private theorem cm_w21Longug119 : buildCMid 12 12 4 56 (nmin (44 + 1) 12) 0 = cML_w21Longug119 := by decide +kernel
private theorem rl_w21Longug119 : buildRInf 1 45 200 1 = rIL_w21Longug119 := by decide +kernel
private theorem w21Longug119_0 : pluckerChunk 44 12 12 4 56 1 6 cML_w21Longug119 rIL_w21Longug119 45 26 42 0 0 = (26788, 178097) := by decide +kernel
private theorem w21Longug119_1 : pluckerChunk 44 12 12 4 56 1 6 cML_w21Longug119 rIL_w21Longug119 45 26 16 26788 178097 = (39617, 478533) := by decide +kernel
private theorem w21Longug119_2 : pluckerChunk 44 12 12 4 56 1 6 cML_w21Longug119 rIL_w21Longug119 45 16 0 39617 478533 = (39623, 478790) := by decide +kernel
theorem w21Longug119 : pluckerUGFast 44 12 12 4 56 1 = (39623, 478790) := by
  apply pluckerUGFast_of_chunk cMF_w21Longug119 root_w21Longug119 cm_w21Longug119 rl_w21Longug119
  rw [show 12 + 56 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, w21Longug119_0]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, w21Longug119_1]
  exact w21Longug119_2

theorem w21Longug120 : pluckerUGFast 44 12 12 4 56 0 = (43569, 481753) := endProjug024

theorem w21Longstats060 : triStatsFast 39 11 11 4 = (1380, 30560, 9370) := endProjstats072

theorem w21Longrank060 : triRankFastB 29 39 11 11 4 = 12350 := endProjrank072

theorem w21Longug121 : pluckerUGFast 39 11 11 4 50 0 = (30527, 298317) := endProjug140

theorem w21Longstats061 : triStatsFast 44 11 11 3 = (1422, 35052, 9274) := endProjstats085

theorem w21Longrank061 : triRankFastB 32 44 11 11 3 = 13900 := endProjrank085

theorem w21Longug122 : pluckerUGFast 44 11 11 3 55 0 = (34796, 395750) := endProjug172

theorem w21Longstats062 : triStatsFast 37 9 9 3 = (938, 19390, 5146) := endProjstats070

theorem w21Longrank062 : triRankFastB 27 37 9 9 3 = 7820 := endProjrank070

theorem w21Longug123 : pluckerUGFast 37 9 9 3 46 0 = (19358, 187447) := endProjug137


end Koala7039.Projection

end BundlePiece18

section BundlePiece19

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w21Longstats063 : triStatsFast 57 17 17 6 = (4158, 135506, 43708) := by decide +kernel

private theorem w21Longrank063_0 : triRankChunk 42 17 17 6 58 0 0 = 52359 := by decide +kernel
theorem w21Longrank063 : triRankFastB 42 57 17 17 6 = 52359 := by
  apply triRankFastB_of_chunk
  exact w21Longrank063_0

private def cML_w21Longug124 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_w21Longug124 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82]
private theorem cMF_w21Longug124 : cFastB 17 17 6 74 17 17 = 84 := by decide +kernel
private theorem root_w21Longug124 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_w21Longug124 : buildCMid 17 17 6 74 (nmin (57 + 1) 17) 0 = cML_w21Longug124 := by decide +kernel
private theorem rl_w21Longug124 : buildRInf 3 84 200 1 = rIL_w21Longug124 := by decide +kernel
private theorem w21Longug124_0 : pluckerChunk 57 17 17 6 74 3 9 cML_w21Longug124 rIL_w21Longug124 84 26 65 0 0 = (54759, 405191) := by decide +kernel
private theorem w21Longug124_1 : pluckerChunk 57 17 17 6 74 3 9 cML_w21Longug124 rIL_w21Longug124 84 26 39 54759 405191 = (105277, 1619495) := by decide +kernel
private theorem w21Longug124_2 : pluckerChunk 57 17 17 6 74 3 9 cML_w21Longug124 rIL_w21Longug124 84 26 13 105277 1619495 = (110047, 1828447) := by decide +kernel
private theorem w21Longug124_3 : pluckerChunk 57 17 17 6 74 3 9 cML_w21Longug124 rIL_w21Longug124 84 13 0 110047 1828447 = (110047, 1828447) := by decide +kernel
theorem w21Longug124 : pluckerUGFast 57 17 17 6 74 3 = (110047, 1828447) := by
  apply pluckerUGFast_of_chunk cMF_w21Longug124 root_w21Longug124 cm_w21Longug124 rl_w21Longug124
  rw [show 17 + 74 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w21Longug124_0]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w21Longug124_1]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w21Longug124_2]
  exact w21Longug124_3

private def cML_w21Longug125 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 69, 74, 78, 81, 83]
private def rIL_w21Longug125 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81]
private theorem cMF_w21Longug125 : cFastB 17 17 6 74 17 17 = 84 := by decide +kernel
private theorem root_w21Longug125 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_w21Longug125 : buildCMid 17 17 6 74 (nmin (57 + 1) 17) 0 = cML_w21Longug125 := by decide +kernel
private theorem rl_w21Longug125 : buildRInf 0 84 200 1 = rIL_w21Longug125 := by decide +kernel
private theorem w21Longug125_0 : pluckerChunk 57 17 17 6 74 0 9 cML_w21Longug125 rIL_w21Longug125 84 26 65 0 0 = (59556, 222760) := by decide +kernel
private theorem w21Longug125_1 : pluckerChunk 57 17 17 6 74 0 9 cML_w21Longug125 rIL_w21Longug125 84 26 39 59556 222760 = (123318, 1394597) := by decide +kernel
private theorem w21Longug125_2 : pluckerChunk 57 17 17 6 74 0 9 cML_w21Longug125 rIL_w21Longug125 84 26 13 123318 1394597 = (135180, 1859713) := by decide +kernel
private theorem w21Longug125_3 : pluckerChunk 57 17 17 6 74 0 9 cML_w21Longug125 rIL_w21Longug125 84 13 0 135180 1859713 = (135180, 1859713) := by decide +kernel
theorem w21Longug125 : pluckerUGFast 57 17 17 6 74 0 = (135180, 1859713) := by
  apply pluckerUGFast_of_chunk cMF_w21Longug125 root_w21Longug125 cm_w21Longug125 rl_w21Longug125
  rw [show 17 + 74 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w21Longug125_0]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w21Longug125_1]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w21Longug125_2]
  exact w21Longug125_3

theorem w21Longstats064 : triStatsFast 48 13 13 4 = (2125, 57650, 16700) := by decide +kernel

private theorem w21Longrank064_0 : triRankChunk 35 13 13 4 49 0 0 = 22450 := by decide +kernel
theorem w21Longrank064 : triRankFastB 35 48 13 13 4 = 22450 := by
  apply triRankFastB_of_chunk
  exact w21Longrank064_0

private def cML_w21Longug126 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 40, 44, 47, 49]
private def rIL_w21Longug126 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46]
private theorem cMF_w21Longug126 : cFastB 13 13 4 61 13 13 = 50 := by decide +kernel
private theorem root_w21Longug126 : Nat.sqrt 50 = 7 := by decide +kernel
private theorem cm_w21Longug126 : buildCMid 13 13 4 61 (nmin (48 + 1) 13) 0 = cML_w21Longug126 := by decide +kernel
private theorem rl_w21Longug126 : buildRInf 1 50 200 1 = rIL_w21Longug126 := by decide +kernel
private theorem w21Longug126_0 : pluckerChunk 48 13 13 4 61 1 7 cML_w21Longug126 rIL_w21Longug126 50 26 48 0 0 = (32488, 206939) := by decide +kernel
private theorem w21Longug126_1 : pluckerChunk 48 13 13 4 61 1 7 cML_w21Longug126 rIL_w21Longug126 50 26 22 32488 206939 = (52256, 674965) := by decide +kernel
private theorem w21Longug126_2 : pluckerChunk 48 13 13 4 61 1 7 cML_w21Longug126 rIL_w21Longug126 50 22 0 52256 674965 = (52561, 687916) := by decide +kernel
theorem w21Longug126 : pluckerUGFast 48 13 13 4 61 1 = (52561, 687916) := by
  apply pluckerUGFast_of_chunk cMF_w21Longug126 root_w21Longug126 cm_w21Longug126 rl_w21Longug126
  rw [show 13 + 61 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, w21Longug126_0]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, w21Longug126_1]
  exact w21Longug126_2

private def cML_w21Longug127 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 40, 44, 47, 49]
private def rIL_w21Longug127 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_w21Longug127 : cFastB 13 13 4 61 13 13 = 50 := by decide +kernel
private theorem root_w21Longug127 : Nat.sqrt 50 = 7 := by decide +kernel
private theorem cm_w21Longug127 : buildCMid 13 13 4 61 (nmin (48 + 1) 13) 0 = cML_w21Longug127 := by decide +kernel
private theorem rl_w21Longug127 : buildRInf 0 50 200 1 = rIL_w21Longug127 := by decide +kernel
private theorem w21Longug127_0 : pluckerChunk 48 13 13 4 61 0 7 cML_w21Longug127 rIL_w21Longug127 50 26 48 0 0 = (33909, 165766) := by decide +kernel
private theorem w21Longug127_1 : pluckerChunk 48 13 13 4 61 0 7 cML_w21Longug127 rIL_w21Longug127 50 26 22 33909 165766 = (56618, 660768) := by decide +kernel
private theorem w21Longug127_2 : pluckerChunk 48 13 13 4 61 0 7 cML_w21Longug127 rIL_w21Longug127 50 22 0 56618 660768 = (57373, 691329) := by decide +kernel
theorem w21Longug127 : pluckerUGFast 48 13 13 4 61 0 = (57373, 691329) := by
  apply pluckerUGFast_of_chunk cMF_w21Longug127 root_w21Longug127 cm_w21Longug127 rl_w21Longug127
  rw [show 13 + 61 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, w21Longug127_0]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, w21Longug127_1]
  exact w21Longug127_2

theorem w21Longstats065 : triStatsFast 55 15 15 5 = (3201, 99605, 29460) := endProjstats073

theorem w21Longrank065 : triRankFastB 40 55 15 15 5 = 38340 := endProjrank073

theorem w21Longug128 : pluckerUGFast 55 15 15 5 70 6 = (69413, 1302718) := endProjug141

theorem w21Longug129 : pluckerUGFast 55 15 15 5 70 0 = (99286, 1355110) := endProjug142

theorem w21Longstats066 : triStatsFast 42 12 12 4 = (1665, 39765, 12190) := endProjstats069


end Koala7039.Projection

end BundlePiece19

section BundlePiece20

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w21Longrank066 : triRankFastB 31 42 12 12 4 = 15730 := endProjrank069

theorem w21Longug130 : pluckerUGFast 42 12 12 4 54 0 = (39660, 414787) := endProjug136

theorem w21Longstats067 : triStatsFast 48 13 13 5 = (2295, 62280, 18650) := endProjstats068

theorem w21Longrank067 : triRankFastB 35 48 13 13 5 = 24204 := endProjrank068

theorem w21Longug131 : pluckerUGFast 48 13 13 5 61 4 = (46591, 724972) := endProjug143

theorem w21Longug132 : pluckerUGFast 48 13 13 5 61 0 = (62239, 745707) := endProjug134


end Koala7039.Projection

end BundlePiece20
