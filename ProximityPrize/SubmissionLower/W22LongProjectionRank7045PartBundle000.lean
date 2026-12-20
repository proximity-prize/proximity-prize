import ProximityPrize.SubmissionLower.EndProjectionRank7045PartBundle000
import ProximityPrize.SubmissionLower.W21LongProjectionRank7045PartBundle000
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

theorem w22Longstats001 : triStatsFast 132 36 36 14 = (39675, 2964815, 905855) := w21Longstats020

theorem w22Longrank001 : triRankFastB 96 132 36 36 14 = 1125675 := w21Longrank020

theorem w22Longug001 : pluckerUGFast 132 36 36 14 168 22 = (1759734, 87123054) := w21Longug038

theorem w22Longug002 : pluckerUGFast 132 36 36 14 168 14 = (2055893, 90417343) := w21Longug039

theorem w22Longstats002 : triStatsFast 124 33 33 13 = (31899, 2233126, 668752) := endProjstats026

theorem w22Longrank002 : triRankFastB 90 124 33 33 13 = 850199 := endProjrank026

theorem w22Longug003 : pluckerUGFast 124 33 33 13 157 20 = (1349495, 62439441) := endProjug045

theorem w22Longug004 : pluckerUGFast 124 33 33 13 157 13 = (1558453, 64570157) := endProjug046

theorem w22Longstats003 : triStatsFast 120 35 35 14 = (34155, 2338435, 759395) := by decide +kernel

private theorem w22Longrank003_0 : triRankChunk 88 35 35 14 70 51 0 = 278991 := by decide +kernel
private theorem w22Longrank003_1 : triRankChunk 88 35 35 14 51 0 278991 = 888446 := by decide +kernel
theorem w22Longrank003 : triRankFastB 88 120 35 35 14 = 888446 := by
  apply triRankFastB_of_chunk
  rw [show 120 + 1 = 70 + 51 by decide, triRankChunk_add, Nat.zero_add, w22Longrank003_0]
  exact w22Longrank003_1

private def cML_w22Longug005 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 239, 252, 264, 275, 285, 294, 302, 309, 315, 320, 324, 327, 329]
private def rIL_w22Longug005 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318]
private theorem cMF_w22Longug005 : cFastB 35 35 14 155 35 35 = 330 := by decide +kernel
private theorem root_w22Longug005 : Nat.sqrt 330 = 18 := by decide +kernel
private theorem cm_w22Longug005 : buildCMid 35 35 14 155 (nmin (120 + 1) 35) 0 = cML_w22Longug005 := by decide +kernel
private theorem rl_w22Longug005 : buildRInf 12 330 200 1 = rIL_w22Longug005 := by decide +kernel
private theorem w22Longug005_0 : pluckerChunk 120 35 35 14 155 12 18 cML_w22Longug005 rIL_w22Longug005 330 26 164 0 0 = (167489, 2485993) := by decide +kernel
private theorem w22Longug005_1 : pluckerChunk 120 35 35 14 155 12 18 cML_w22Longug005 rIL_w22Longug005 330 26 138 167489 2485993 = (815344, 16715609) := by decide +kernel
private theorem w22Longug005_2 : pluckerChunk 120 35 35 14 155 12 18 cML_w22Longug005 rIL_w22Longug005 330 26 112 815344 16715609 = (1307550, 39068654) := by decide +kernel
private theorem w22Longug005_3 : pluckerChunk 120 35 35 14 155 12 18 cML_w22Longug005 rIL_w22Longug005 330 26 86 1307550 39068654 = (1576676, 58127551) := by decide +kernel
private theorem w22Longug005_4 : pluckerChunk 120 35 35 14 155 12 18 cML_w22Longug005 rIL_w22Longug005 330 26 60 1576676 58127551 = (1637033, 63778327) := by decide +kernel
private theorem w22Longug005_5 : pluckerChunk 120 35 35 14 155 12 18 cML_w22Longug005 rIL_w22Longug005 330 26 34 1637033 63778327 = (1637033, 63778327) := by decide +kernel
private theorem w22Longug005_6 : pluckerChunk 120 35 35 14 155 12 18 cML_w22Longug005 rIL_w22Longug005 330 26 8 1637033 63778327 = (1637033, 63778327) := by decide +kernel
private theorem w22Longug005_7 : pluckerChunk 120 35 35 14 155 12 18 cML_w22Longug005 rIL_w22Longug005 330 8 0 1637033 63778327 = (1637033, 63778327) := by decide +kernel
theorem w22Longug005 : pluckerUGFast 120 35 35 14 155 12 = (1637033, 63778327) := by
  apply pluckerUGFast_of_chunk cMF_w22Longug005 root_w22Longug005 cm_w22Longug005 rl_w22Longug005
  rw [show 35 + 155 = 26 + 164 by decide, pluckerChunk_add, Nat.zero_add, w22Longug005_0]
  rw [show 164 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, w22Longug005_1]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, w22Longug005_2]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, w22Longug005_3]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, w22Longug005_4]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, w22Longug005_5]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, w22Longug005_6]
  exact w22Longug005_7

private def cML_w22Longug006 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 239, 252, 264, 275, 285, 294, 302, 309, 315, 320, 324, 327, 329]
private def rIL_w22Longug006 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308]
private theorem cMF_w22Longug006 : cFastB 35 35 14 155 35 35 = 330 := by decide +kernel
private theorem root_w22Longug006 : Nat.sqrt 330 = 18 := by decide +kernel
private theorem cm_w22Longug006 : buildCMid 35 35 14 155 (nmin (120 + 1) 35) 0 = cML_w22Longug006 := by decide +kernel
private theorem rl_w22Longug006 : buildRInf 11 330 200 1 = rIL_w22Longug006 := by decide +kernel
private theorem w22Longug006_0 : pluckerChunk 120 35 35 14 155 11 18 cML_w22Longug006 rIL_w22Longug006 330 26 164 0 0 = (169218, 2342388) := by decide +kernel
private theorem w22Longug006_1 : pluckerChunk 120 35 35 14 155 11 18 cML_w22Longug006 rIL_w22Longug006 330 26 138 169218 2342388 = (825694, 16051031) := by decide +kernel
private theorem w22Longug006_2 : pluckerChunk 120 35 35 14 155 11 18 cML_w22Longug006 rIL_w22Longug006 330 26 112 825694 16051031 = (1327910, 38273374) := by decide +kernel
private theorem w22Longug006_3 : pluckerChunk 120 35 35 14 155 11 18 cML_w22Longug006 rIL_w22Longug006 330 26 86 1327910 38273374 = (1607046, 57722089) := by decide +kernel
private theorem w22Longug006_4 : pluckerChunk 120 35 35 14 155 11 18 cML_w22Longug006 rIL_w22Longug006 330 26 60 1607046 57722089 = (1674927, 64014419) := by decide +kernel
private theorem w22Longug006_5 : pluckerChunk 120 35 35 14 155 11 18 cML_w22Longug006 rIL_w22Longug006 330 26 34 1674927 64014419 = (1674949, 64017006) := by decide +kernel
private theorem w22Longug006_6 : pluckerChunk 120 35 35 14 155 11 18 cML_w22Longug006 rIL_w22Longug006 330 26 8 1674949 64017006 = (1674949, 64017006) := by decide +kernel
private theorem w22Longug006_7 : pluckerChunk 120 35 35 14 155 11 18 cML_w22Longug006 rIL_w22Longug006 330 8 0 1674949 64017006 = (1674949, 64017006) := by decide +kernel
theorem w22Longug006 : pluckerUGFast 120 35 35 14 155 11 = (1674949, 64017006) := by
  apply pluckerUGFast_of_chunk cMF_w22Longug006 root_w22Longug006 cm_w22Longug006 rl_w22Longug006
  rw [show 35 + 155 = 26 + 164 by decide, pluckerChunk_add, Nat.zero_add, w22Longug006_0]
  rw [show 164 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, w22Longug006_1]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, w22Longug006_2]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, w22Longug006_3]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, w22Longug006_4]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, w22Longug006_5]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, w22Longug006_6]
  exact w22Longug006_7

theorem w22Longstats004 : triStatsFast 117 33 33 12 = (29029, 1929928, 600691) := by decide +kernel


end Koala7039.Projection

end BundlePiece0

section BundlePiece1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private theorem w22Longrank004_0 : triRankChunk 85 33 33 12 70 48 0 = 237731 := by decide +kernel
private theorem w22Longrank004_1 : triRankChunk 85 33 33 12 48 0 237731 = 725218 := by decide +kernel
theorem w22Longrank004 : triRankFastB 85 117 33 33 12 = 725218 := by
  apply triRankFastB_of_chunk
  rw [show 117 + 1 = 70 + 48 by decide, triRankChunk_add, Nat.zero_add, w22Longrank004_0]
  exact w22Longrank004_1

private def cML_w22Longug007 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 220, 231, 241, 250, 258, 265, 271, 276, 280, 283, 285]
private def rIL_w22Longug007 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264]
private theorem cMF_w22Longug007 : cFastB 33 33 12 150 33 33 = 286 := by decide +kernel
private theorem root_w22Longug007 : Nat.sqrt 286 = 16 := by decide +kernel
private theorem cm_w22Longug007 : buildCMid 33 33 12 150 (nmin (117 + 1) 33) 0 = cML_w22Longug007 := by decide +kernel
private theorem rl_w22Longug007 : buildRInf 11 286 200 1 = rIL_w22Longug007 := by decide +kernel
private theorem w22Longug007_0 : pluckerChunk 117 33 33 12 150 11 16 cML_w22Longug007 rIL_w22Longug007 286 26 157 0 0 = (164031, 2270736) := by decide +kernel
private theorem w22Longug007_1 : pluckerChunk 117 33 33 12 150 11 16 cML_w22Longug007 rIL_w22Longug007 286 26 131 164031 2270736 = (725978, 14706176) := by decide +kernel
private theorem w22Longug007_2 : pluckerChunk 117 33 33 12 150 11 16 cML_w22Longug007 rIL_w22Longug007 286 26 105 725978 14706176 = (1130382, 33449615) := by decide +kernel
private theorem w22Longug007_3 : pluckerChunk 117 33 33 12 150 11 16 cML_w22Longug007 rIL_w22Longug007 286 26 79 1130382 33449615 = (1341450, 48571722) := by decide +kernel
private theorem w22Longug007_4 : pluckerChunk 117 33 33 12 150 11 16 cML_w22Longug007 rIL_w22Longug007 286 26 53 1341450 48571722 = (1378828, 52077751) := by decide +kernel
private theorem w22Longug007_5 : pluckerChunk 117 33 33 12 150 11 16 cML_w22Longug007 rIL_w22Longug007 286 26 27 1378828 52077751 = (1378828, 52077751) := by decide +kernel
private theorem w22Longug007_6 : pluckerChunk 117 33 33 12 150 11 16 cML_w22Longug007 rIL_w22Longug007 286 26 1 1378828 52077751 = (1378828, 52077751) := by decide +kernel
private theorem w22Longug007_7 : pluckerChunk 117 33 33 12 150 11 16 cML_w22Longug007 rIL_w22Longug007 286 1 0 1378828 52077751 = (1378828, 52077751) := by decide +kernel
theorem w22Longug007 : pluckerUGFast 117 33 33 12 150 11 = (1378828, 52077751) := by
  apply pluckerUGFast_of_chunk cMF_w22Longug007 root_w22Longug007 cm_w22Longug007 rl_w22Longug007
  rw [show 33 + 150 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, w22Longug007_0]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, w22Longug007_1]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, w22Longug007_2]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, w22Longug007_3]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, w22Longug007_4]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, w22Longug007_5]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, w22Longug007_6]
  exact w22Longug007_7

theorem w22Longstats005 : triStatsFast 96 28 27 11 = (17859, 977568, 315538) := by decide +kernel

private theorem w22Longrank005_0 : triRankChunk 70 28 27 11 70 27 0 = 223379 := by decide +kernel
private theorem w22Longrank005_1 : triRankChunk 70 28 27 11 27 0 223379 = 368016 := by decide +kernel
theorem w22Longrank005 : triRankFastB 70 96 28 27 11 = 368016 := by
  apply triRankFastB_of_chunk
  rw [show 96 + 1 = 70 + 27 by decide, triRankChunk_add, Nat.zero_add, w22Longrank005_0]
  exact w22Longrank005_1

private def cML_w22Longug008 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 161, 171, 180, 188, 195, 201, 206, 210, 213]
private def rIL_w22Longug008 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198]
private theorem cMF_w22Longug008 : cFastB 28 27 11 124 27 28 = 215 := by decide +kernel
private theorem root_w22Longug008 : Nat.sqrt 215 = 14 := by decide +kernel
private theorem cm_w22Longug008 : buildCMid 28 27 11 124 (nmin (96 + 1) 27) 0 = cML_w22Longug008 := by decide +kernel
private theorem rl_w22Longug008 : buildRInf 8 215 200 1 = rIL_w22Longug008 := by decide +kernel
private theorem w22Longug008_0 : pluckerChunk 96 28 27 11 124 8 14 cML_w22Longug008 rIL_w22Longug008 215 26 126 0 0 = (132669, 1440907) := by decide +kernel
private theorem w22Longug008_1 : pluckerChunk 96 28 27 11 124 8 14 cML_w22Longug008 rIL_w22Longug008 215 26 100 132669 1440907 = (469866, 8759901) := by decide +kernel
private theorem w22Longug008_2 : pluckerChunk 96 28 27 11 124 8 14 cML_w22Longug008 rIL_w22Longug008 215 26 74 469866 8759901 = (664957, 17889203) := by decide +kernel
private theorem w22Longug008_3 : pluckerChunk 96 28 27 11 124 8 14 cML_w22Longug008 rIL_w22Longug008 215 26 48 664957 17889203 = (718678, 21636884) := by decide +kernel
private theorem w22Longug008_4 : pluckerChunk 96 28 27 11 124 8 14 cML_w22Longug008 rIL_w22Longug008 215 26 22 718678 21636884 = (718746, 21643174) := by decide +kernel
private theorem w22Longug008_5 : pluckerChunk 96 28 27 11 124 8 14 cML_w22Longug008 rIL_w22Longug008 215 22 0 718746 21643174 = (718746, 21643174) := by decide +kernel
theorem w22Longug008 : pluckerUGFast 96 28 27 11 124 8 = (718746, 21643174) := by
  apply pluckerUGFast_of_chunk cMF_w22Longug008 root_w22Longug008 cm_w22Longug008 rl_w22Longug008
  rw [show 28 + 124 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, w22Longug008_0]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, w22Longug008_1]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, w22Longug008_2]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, w22Longug008_3]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, w22Longug008_4]
  exact w22Longug008_5

private def cML_w22Longug009 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 161, 171, 180, 188, 195, 201, 206, 210, 213]
private def rIL_w22Longug009 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207]
private theorem cMF_w22Longug009 : cFastB 28 27 11 124 27 28 = 215 := by decide +kernel
private theorem root_w22Longug009 : Nat.sqrt 215 = 14 := by decide +kernel
private theorem cm_w22Longug009 : buildCMid 28 27 11 124 (nmin (96 + 1) 27) 0 = cML_w22Longug009 := by decide +kernel
private theorem rl_w22Longug009 : buildRInf 9 215 200 1 = rIL_w22Longug009 := by decide +kernel
private theorem w22Longug009_0 : pluckerChunk 96 28 27 11 124 9 14 cML_w22Longug009 rIL_w22Longug009 215 26 126 0 0 = (130943, 1553167) := by decide +kernel
private theorem w22Longug009_1 : pluckerChunk 96 28 27 11 124 9 14 cML_w22Longug009 rIL_w22Longug009 215 26 100 130943 1553167 = (461660, 9111500) := by decide +kernel
private theorem w22Longug009_2 : pluckerChunk 96 28 27 11 124 9 14 cML_w22Longug009 rIL_w22Longug009 215 26 74 461660 9111500 = (649991, 18147410) := by decide +kernel
private theorem w22Longug009_3 : pluckerChunk 96 28 27 11 124 9 14 cML_w22Longug009 rIL_w22Longug009 215 26 48 649991 18147410 = (698076, 21546377) := by decide +kernel
private theorem w22Longug009_4 : pluckerChunk 96 28 27 11 124 9 14 cML_w22Longug009 rIL_w22Longug009 215 26 22 698076 21546377 = (698084, 21547134) := by decide +kernel
private theorem w22Longug009_5 : pluckerChunk 96 28 27 11 124 9 14 cML_w22Longug009 rIL_w22Longug009 215 22 0 698084 21547134 = (698084, 21547134) := by decide +kernel
theorem w22Longug009 : pluckerUGFast 96 28 27 11 124 9 = (698084, 21547134) := by
  apply pluckerUGFast_of_chunk cMF_w22Longug009 root_w22Longug009 cm_w22Longug009 rl_w22Longug009
  rw [show 28 + 124 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, w22Longug009_0]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, w22Longug009_1]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, w22Longug009_2]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, w22Longug009_3]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, w22Longug009_4]
  exact w22Longug009_5

theorem w22Longstats006 : triStatsFast 84 24 24 9 = (11680, 558280, 175955) := by decide +kernel

private theorem w22Longrank006_0 : triRankChunk 61 24 24 9 70 15 0 = 176955 := by decide +kernel
private theorem w22Longrank006_1 : triRankChunk 61 24 24 9 15 0 176955 = 209615 := by decide +kernel
theorem w22Longrank006 : triRankFastB 61 84 24 24 9 = 209615 := by
  apply triRankFastB_of_chunk
  rw [show 84 + 1 = 70 + 15 by decide, triRankChunk_add, Nat.zero_add, w22Longrank006_0]
  exact w22Longrank006_1

private def cML_w22Longug010 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_w22Longug010 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151]
private theorem cMF_w22Longug010 : cFastB 24 24 9 108 24 24 = 160 := by decide +kernel
private theorem root_w22Longug010 : Nat.sqrt 160 = 12 := by decide +kernel
private theorem cm_w22Longug010 : buildCMid 24 24 9 108 (nmin (84 + 1) 24) 0 = cML_w22Longug010 := by decide +kernel
private theorem rl_w22Longug010 : buildRInf 5 160 200 1 = rIL_w22Longug010 := by decide +kernel
private theorem w22Longug010_0 : pluckerChunk 84 24 24 9 108 5 12 cML_w22Longug010 rIL_w22Longug010 160 26 106 0 0 = (114300, 914716) := by decide +kernel
private theorem w22Longug010_1 : pluckerChunk 84 24 24 9 108 5 12 cML_w22Longug010 rIL_w22Longug010 160 26 80 114300 914716 = (325704, 5399798) := by decide +kernel
private theorem w22Longug010_2 : pluckerChunk 84 24 24 9 108 5 12 cML_w22Longug010 rIL_w22Longug010 160 26 54 325704 5399798 = (429314, 10169238) := by decide +kernel
private theorem w22Longug010_3 : pluckerChunk 84 24 24 9 108 5 12 cML_w22Longug010 rIL_w22Longug010 160 26 28 429314 10169238 = (442189, 11028163) := by decide +kernel
private theorem w22Longug010_4 : pluckerChunk 84 24 24 9 108 5 12 cML_w22Longug010 rIL_w22Longug010 160 26 2 442189 11028163 = (442189, 11028163) := by decide +kernel
private theorem w22Longug010_5 : pluckerChunk 84 24 24 9 108 5 12 cML_w22Longug010 rIL_w22Longug010 160 2 0 442189 11028163 = (442189, 11028163) := by decide +kernel
theorem w22Longug010 : pluckerUGFast 84 24 24 9 108 5 = (442189, 11028163) := by
  apply pluckerUGFast_of_chunk cMF_w22Longug010 root_w22Longug010 cm_w22Longug010 rl_w22Longug010
  rw [show 24 + 108 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w22Longug010_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w22Longug010_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w22Longug010_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w22Longug010_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w22Longug010_4]
  exact w22Longug010_5

private def cML_w22Longug011 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_w22Longug011 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148]
private theorem cMF_w22Longug011 : cFastB 24 24 9 108 24 24 = 160 := by decide +kernel
private theorem root_w22Longug011 : Nat.sqrt 160 = 12 := by decide +kernel
private theorem cm_w22Longug011 : buildCMid 24 24 9 108 (nmin (84 + 1) 24) 0 = cML_w22Longug011 := by decide +kernel
private theorem rl_w22Longug011 : buildRInf 8 160 200 1 = rIL_w22Longug011 := by decide +kernel
private theorem w22Longug011_0 : pluckerChunk 84 24 24 9 108 8 12 cML_w22Longug011 rIL_w22Longug011 160 26 106 0 0 = (109221, 1203363) := by decide +kernel
private theorem w22Longug011_1 : pluckerChunk 84 24 24 9 108 8 12 cML_w22Longug011 rIL_w22Longug011 160 26 80 109221 1203363 = (304814, 6083575) := by decide +kernel
private theorem w22Longug011_2 : pluckerChunk 84 24 24 9 108 8 12 cML_w22Longug011 rIL_w22Longug011 160 26 54 304814 6083575 = (392279, 10426919) := by decide +kernel
private theorem w22Longug011_3 : pluckerChunk 84 24 24 9 108 8 12 cML_w22Longug011 rIL_w22Longug011 160 26 28 392279 10426919 = (398544, 10865494) := by decide +kernel
private theorem w22Longug011_4 : pluckerChunk 84 24 24 9 108 8 12 cML_w22Longug011 rIL_w22Longug011 160 26 2 398544 10865494 = (398544, 10865494) := by decide +kernel
private theorem w22Longug011_5 : pluckerChunk 84 24 24 9 108 8 12 cML_w22Longug011 rIL_w22Longug011 160 2 0 398544 10865494 = (398544, 10865494) := by decide +kernel
theorem w22Longug011 : pluckerUGFast 84 24 24 9 108 8 = (398544, 10865494) := by
  apply pluckerUGFast_of_chunk cMF_w22Longug011 root_w22Longug011 cm_w22Longug011 rl_w22Longug011
  rw [show 24 + 108 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, w22Longug011_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, w22Longug011_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, w22Longug011_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, w22Longug011_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, w22Longug011_4]
  exact w22Longug011_5

theorem w22Longstats007 : triStatsFast 78 22 22 8 = (9180, 406800, 126120) := endProjstats003

private theorem w22Longrank007_0 : triRankChunk 56 22 22 8 70 9 0 = 141285 := by decide +kernel
private theorem w22Longrank007_1 : triRankChunk 56 22 22 8 9 0 141285 = 149535 := by decide +kernel
theorem w22Longrank007 : triRankFastB 56 78 22 22 8 = 149535 := by
  apply triRankFastB_of_chunk
  rw [show 78 + 1 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, w22Longrank007_0]
  exact w22Longrank007_1

theorem w22Longug012 : pluckerUGFast 78 22 22 8 100 3 = (346078, 7570185) := endProjug005


end Koala7039.Projection

end BundlePiece1

section BundlePiece2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private def cML_w22Longug013 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 107, 114, 120, 125, 129, 132, 134]
private def rIL_w22Longug013 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126]
private theorem cMF_w22Longug013 : cFastB 22 22 8 100 22 22 = 135 := by decide +kernel
private theorem root_w22Longug013 : Nat.sqrt 135 = 11 := by decide +kernel
private theorem cm_w22Longug013 : buildCMid 22 22 8 100 (nmin (78 + 1) 22) 0 = cML_w22Longug013 := by decide +kernel
private theorem rl_w22Longug013 : buildRInf 7 135 200 1 = rIL_w22Longug013 := by decide +kernel
private theorem w22Longug013_0 : pluckerChunk 78 22 22 8 100 7 11 cML_w22Longug013 rIL_w22Longug013 135 26 96 0 0 = (95966, 992785) := by decide +kernel
private theorem w22Longug013_1 : pluckerChunk 78 22 22 8 100 7 11 cML_w22Longug013 rIL_w22Longug013 135 26 70 95966 992785 = (240794, 4690449) := by decide +kernel
private theorem w22Longug013_2 : pluckerChunk 78 22 22 8 100 7 11 cML_w22Longug013 rIL_w22Longug013 135 26 44 240794 4690449 = (294517, 7349880) := by decide +kernel
private theorem w22Longug013_3 : pluckerChunk 78 22 22 8 100 7 11 cML_w22Longug013 rIL_w22Longug013 135 26 18 294517 7349880 = (295529, 7420544) := by decide +kernel
private theorem w22Longug013_4 : pluckerChunk 78 22 22 8 100 7 11 cML_w22Longug013 rIL_w22Longug013 135 18 0 295529 7420544 = (295529, 7420544) := by decide +kernel
theorem w22Longug013 : pluckerUGFast 78 22 22 8 100 7 = (295529, 7420544) := by
  apply pluckerUGFast_of_chunk cMF_w22Longug013 root_w22Longug013 cm_w22Longug013 rl_w22Longug013
  rw [show 22 + 100 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, w22Longug013_0]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w22Longug013_1]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w22Longug013_2]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w22Longug013_3]
  exact w22Longug013_4

theorem w22Longstats008 : triStatsFast 77 21 21 6 = (7560, 329336, 95452) := by decide +kernel

private theorem w22Longrank008_0 : triRankChunk 56 21 21 6 70 8 0 = 120211 := by decide +kernel
private theorem w22Longrank008_1 : triRankChunk 56 21 21 6 8 0 120211 = 126252 := by decide +kernel
theorem w22Longrank008 : triRankFastB 56 77 21 21 6 = 126252 := by
  apply triRankFastB_of_chunk
  rw [show 77 + 1 = 70 + 8 by decide, triRankChunk_add, Nat.zero_add, w22Longrank008_0]
  exact w22Longrank008_1

private def cML_w22Longug014 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 77, 84, 91, 97, 102, 106, 109, 111]
private def rIL_w22Longug014 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103]
private theorem cMF_w22Longug014 : cFastB 21 21 6 98 21 21 = 112 := by decide +kernel
private theorem root_w22Longug014 : Nat.sqrt 112 = 10 := by decide +kernel
private theorem cm_w22Longug014 : buildCMid 21 21 6 98 (nmin (77 + 1) 21) 0 = cML_w22Longug014 := by decide +kernel
private theorem rl_w22Longug014 : buildRInf 3 112 200 1 = rIL_w22Longug014 := by decide +kernel
private theorem w22Longug014_0 : pluckerChunk 77 21 21 6 98 3 10 cML_w22Longug014 rIL_w22Longug014 112 26 93 0 0 = (91424, 607800) := by decide +kernel
private theorem w22Longug014_1 : pluckerChunk 77 21 21 6 98 3 10 cML_w22Longug014 rIL_w22Longug014 112 26 67 91424 607800 = (221577, 3427788) := by decide +kernel
private theorem w22Longug014_2 : pluckerChunk 77 21 21 6 98 3 10 cML_w22Longug014 rIL_w22Longug014 112 26 41 221577 3427788 = (276141, 5937958) := by decide +kernel
private theorem w22Longug014_3 : pluckerChunk 77 21 21 6 98 3 10 cML_w22Longug014 rIL_w22Longug014 112 26 15 276141 5937958 = (278860, 6117183) := by decide +kernel
private theorem w22Longug014_4 : pluckerChunk 77 21 21 6 98 3 10 cML_w22Longug014 rIL_w22Longug014 112 15 0 278860 6117183 = (278860, 6117183) := by decide +kernel
theorem w22Longug014 : pluckerUGFast 77 21 21 6 98 3 = (278860, 6117183) := by
  apply pluckerUGFast_of_chunk cMF_w22Longug014 root_w22Longug014 cm_w22Longug014 rl_w22Longug014
  rw [show 21 + 98 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, w22Longug014_0]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, w22Longug014_1]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w22Longug014_2]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w22Longug014_3]
  exact w22Longug014_4

private def cML_w22Longug015 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 77, 84, 91, 97, 102, 106, 109, 111]
private def rIL_w22Longug015 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106]
private theorem cMF_w22Longug015 : cFastB 21 21 6 98 21 21 = 112 := by decide +kernel
private theorem root_w22Longug015 : Nat.sqrt 112 = 10 := by decide +kernel
private theorem cm_w22Longug015 : buildCMid 21 21 6 98 (nmin (77 + 1) 21) 0 = cML_w22Longug015 := by decide +kernel
private theorem rl_w22Longug015 : buildRInf 6 112 200 1 = rIL_w22Longug015 := by decide +kernel
private theorem w22Longug015_0 : pluckerChunk 77 21 21 6 98 6 10 cML_w22Longug015 rIL_w22Longug015 112 26 93 0 0 = (86850, 848984) := by decide +kernel
private theorem w22Longug015_1 : pluckerChunk 77 21 21 6 98 6 10 cML_w22Longug015 rIL_w22Longug015 112 26 67 86850 848984 = (204785, 3890429) := by decide +kernel
private theorem w22Longug015_2 : pluckerChunk 77 21 21 6 98 6 10 cML_w22Longug015 rIL_w22Longug015 112 26 41 204785 3890429 = (247159, 5994478) := by decide +kernel
private theorem w22Longug015_3 : pluckerChunk 77 21 21 6 98 6 10 cML_w22Longug015 rIL_w22Longug015 112 26 15 247159 5994478 = (247716, 6033578) := by decide +kernel
private theorem w22Longug015_4 : pluckerChunk 77 21 21 6 98 6 10 cML_w22Longug015 rIL_w22Longug015 112 15 0 247716 6033578 = (247716, 6033578) := by decide +kernel
theorem w22Longug015 : pluckerUGFast 77 21 21 6 98 6 = (247716, 6033578) := by
  apply pluckerUGFast_of_chunk cMF_w22Longug015 root_w22Longug015 cm_w22Longug015 rl_w22Longug015
  rw [show 21 + 98 = 26 + 93 by decide, pluckerChunk_add, Nat.zero_add, w22Longug015_0]
  rw [show 93 = 26 + 67 by decide, pluckerChunk_add, Nat.zero_add, w22Longug015_1]
  rw [show 67 = 26 + 41 by decide, pluckerChunk_add, Nat.zero_add, w22Longug015_2]
  rw [show 41 = 26 + 15 by decide, pluckerChunk_add, Nat.zero_add, w22Longug015_3]
  exact w22Longug015_4

theorem w22Longstats009 : triStatsFast 129 35 35 12 = (35100, 2561416, 764582) := by decide +kernel

private theorem w22Longrank009_0 : triRankChunk 94 35 35 12 70 60 0 = 230646 := by decide +kernel
private theorem w22Longrank009_1 : triRankChunk 94 35 35 12 60 0 230646 = 979550 := by decide +kernel
theorem w22Longrank009 : triRankFastB 94 129 35 35 12 = 979550 := by
  apply triRankFastB_of_chunk
  rw [show 129 + 1 = 70 + 60 by decide, triRankChunk_add, Nat.zero_add, w22Longrank009_0]
  exact w22Longrank009_1

private def cML_w22Longug016 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 246, 257, 267, 276, 284, 291, 297, 302, 306, 309, 311]
private def rIL_w22Longug016 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300]
private theorem cMF_w22Longug016 : cFastB 35 35 12 164 35 35 = 312 := by decide +kernel
private theorem root_w22Longug016 : Nat.sqrt 312 = 17 := by decide +kernel
private theorem cm_w22Longug016 : buildCMid 35 35 12 164 (nmin (129 + 1) 35) 0 = cML_w22Longug016 := by decide +kernel
private theorem rl_w22Longug016 : buildRInf 23 312 200 1 = rIL_w22Longug016 := by decide +kernel
private theorem w22Longug016_0 : pluckerChunk 129 35 35 12 164 23 17 cML_w22Longug016 rIL_w22Longug016 312 26 173 0 0 = (164031, 4239108) := by decide +kernel
private theorem w22Longug016_1 : pluckerChunk 129 35 35 12 164 23 17 cML_w22Longug016 rIL_w22Longug016 312 26 147 164031 4239108 = (761910, 24263093) := by decide +kernel
private theorem w22Longug016_2 : pluckerChunk 129 35 35 12 164 23 17 cML_w22Longug016 rIL_w22Longug016 312 26 121 761910 24263093 = (1204768, 49607035) := by decide +kernel
private theorem w22Longug016_3 : pluckerChunk 129 35 35 12 164 23 17 cML_w22Longug016 rIL_w22Longug016 312 26 95 1204768 49607035 = (1436714, 68768280) := by decide +kernel
private theorem w22Longug016_4 : pluckerChunk 129 35 35 12 164 23 17 cML_w22Longug016 rIL_w22Longug016 312 26 69 1436714 68768280 = (1478240, 73130250) := by decide +kernel
private theorem w22Longug016_5 : pluckerChunk 129 35 35 12 164 23 17 cML_w22Longug016 rIL_w22Longug016 312 26 43 1478240 73130250 = (1478240, 73130250) := by decide +kernel
private theorem w22Longug016_6 : pluckerChunk 129 35 35 12 164 23 17 cML_w22Longug016 rIL_w22Longug016 312 26 17 1478240 73130250 = (1478240, 73130250) := by decide +kernel
private theorem w22Longug016_7 : pluckerChunk 129 35 35 12 164 23 17 cML_w22Longug016 rIL_w22Longug016 312 17 0 1478240 73130250 = (1478240, 73130250) := by decide +kernel
theorem w22Longug016 : pluckerUGFast 129 35 35 12 164 23 = (1478240, 73130250) := by
  apply pluckerUGFast_of_chunk cMF_w22Longug016 root_w22Longug016 cm_w22Longug016 rl_w22Longug016
  rw [show 35 + 164 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, w22Longug016_0]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, w22Longug016_1]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, w22Longug016_2]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w22Longug016_3]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w22Longug016_4]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w22Longug016_5]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w22Longug016_6]
  exact w22Longug016_7

private def cML_w22Longug017 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 246, 257, 267, 276, 284, 291, 297, 302, 306, 309, 311]
private def rIL_w22Longug017 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243, 264, 286, 308]
private theorem cMF_w22Longug017 : cFastB 35 35 12 164 35 35 = 312 := by decide +kernel
private theorem root_w22Longug017 : Nat.sqrt 312 = 17 := by decide +kernel
private theorem cm_w22Longug017 : buildCMid 35 35 12 164 (nmin (129 + 1) 35) 0 = cML_w22Longug017 := by decide +kernel
private theorem rl_w22Longug017 : buildRInf 11 312 200 1 = rIL_w22Longug017 := by decide +kernel
private theorem w22Longug017_0 : pluckerChunk 129 35 35 12 164 11 17 cML_w22Longug017 rIL_w22Longug017 312 26 173 0 0 = (184779, 2557344) := by decide +kernel
private theorem w22Longug017_1 : pluckerChunk 129 35 35 12 164 11 17 cML_w22Longug017 rIL_w22Longug017 312 26 147 184779 2557344 = (875043, 17236062) := by decide +kernel
private theorem w22Longug017_2 : pluckerChunk 129 35 35 12 164 11 17 cML_w22Longug017 rIL_w22Longug017 312 26 121 875043 17236062 = (1419145, 41633162) := by decide +kernel
private theorem w22Longug017_3 : pluckerChunk 129 35 35 12 164 11 17 cML_w22Longug017 rIL_w22Longug017 312 26 95 1419145 41633162 = (1752335, 65112254) := by decide +kernel
private theorem w22Longug017_4 : pluckerChunk 129 35 35 12 164 11 17 cML_w22Longug017 rIL_w22Longug017 312 26 69 1752335 65112254 = (1875909, 76838286) := by decide +kernel
private theorem w22Longug017_5 : pluckerChunk 129 35 35 12 164 11 17 cML_w22Longug017 rIL_w22Longug017 312 26 43 1875909 76838286 = (1879629, 77273194) := by decide +kernel
private theorem w22Longug017_6 : pluckerChunk 129 35 35 12 164 11 17 cML_w22Longug017 rIL_w22Longug017 312 26 17 1879629 77273194 = (1879629, 77273194) := by decide +kernel
private theorem w22Longug017_7 : pluckerChunk 129 35 35 12 164 11 17 cML_w22Longug017 rIL_w22Longug017 312 17 0 1879629 77273194 = (1879629, 77273194) := by decide +kernel
theorem w22Longug017 : pluckerUGFast 129 35 35 12 164 11 = (1879629, 77273194) := by
  apply pluckerUGFast_of_chunk cMF_w22Longug017 root_w22Longug017 cm_w22Longug017 rl_w22Longug017
  rw [show 35 + 164 = 26 + 173 by decide, pluckerChunk_add, Nat.zero_add, w22Longug017_0]
  rw [show 173 = 26 + 147 by decide, pluckerChunk_add, Nat.zero_add, w22Longug017_1]
  rw [show 147 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, w22Longug017_2]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, w22Longug017_3]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, w22Longug017_4]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, w22Longug017_5]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, w22Longug017_6]
  exact w22Longug017_7

theorem w22Longstats010 : triStatsFast 104 28 28 10 = (19019, 1117941, 332981) := by decide +kernel

private theorem w22Longrank010_0 : triRankChunk 76 28 28 10 70 35 0 = 199639 := by decide +kernel
private theorem w22Longrank010_1 : triRankChunk 76 28 28 10 35 0 199639 = 432047 := by decide +kernel
theorem w22Longrank010 : triRankFastB 76 104 28 28 10 = 432047 := by
  apply triRankFastB_of_chunk
  rw [show 104 + 1 = 70 + 35 by decide, triRankChunk_add, Nat.zero_add, w22Longrank010_0]
  exact w22Longrank010_1

private def cML_w22Longug018 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 164, 173, 181, 188, 194, 199, 203, 206, 208]
private def rIL_w22Longug018 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207]
private theorem cMF_w22Longug018 : cFastB 28 28 10 132 28 28 = 209 := by decide +kernel
private theorem root_w22Longug018 : Nat.sqrt 209 = 14 := by decide +kernel
private theorem cm_w22Longug018 : buildCMid 28 28 10 132 (nmin (104 + 1) 28) 0 = cML_w22Longug018 := by decide +kernel
private theorem rl_w22Longug018 : buildRInf 12 209 200 1 = rIL_w22Longug018 := by decide +kernel
private theorem w22Longug018_0 : pluckerChunk 104 28 28 10 132 12 14 cML_w22Longug018 rIL_w22Longug018 209 26 134 0 0 = (138735, 2066022) := by decide +kernel
private theorem w22Longug018_1 : pluckerChunk 104 28 28 10 132 12 14 cML_w22Longug018 rIL_w22Longug018 209 26 108 138735 2066022 = (484782, 11173264) := by decide +kernel
private theorem w22Longug018_2 : pluckerChunk 104 28 28 10 132 12 14 cML_w22Longug018 rIL_w22Longug018 209 26 82 484782 11173264 = (692249, 21890256) := by decide +kernel
private theorem w22Longug018_3 : pluckerChunk 104 28 28 10 132 12 14 cML_w22Longug018 rIL_w22Longug018 209 26 56 692249 21890256 = (759728, 26975458) := by decide +kernel
private theorem w22Longug018_4 : pluckerChunk 104 28 28 10 132 12 14 cML_w22Longug018 rIL_w22Longug018 209 26 30 759728 26975458 = (760167, 27018276) := by decide +kernel
private theorem w22Longug018_5 : pluckerChunk 104 28 28 10 132 12 14 cML_w22Longug018 rIL_w22Longug018 209 26 4 760167 27018276 = (760167, 27018276) := by decide +kernel
private theorem w22Longug018_6 : pluckerChunk 104 28 28 10 132 12 14 cML_w22Longug018 rIL_w22Longug018 209 4 0 760167 27018276 = (760167, 27018276) := by decide +kernel
theorem w22Longug018 : pluckerUGFast 104 28 28 10 132 12 = (760167, 27018276) := by
  apply pluckerUGFast_of_chunk cMF_w22Longug018 root_w22Longug018 cm_w22Longug018 rl_w22Longug018
  rw [show 28 + 132 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, w22Longug018_0]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, w22Longug018_1]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, w22Longug018_2]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w22Longug018_3]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w22Longug018_4]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w22Longug018_5]
  exact w22Longug018_6

private def cML_w22Longug019 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 164, 173, 181, 188, 194, 199, 203, 206, 208]
private def rIL_w22Longug019 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207]
private theorem cMF_w22Longug019 : cFastB 28 28 10 132 28 28 = 209 := by decide +kernel
private theorem root_w22Longug019 : Nat.sqrt 209 = 14 := by decide +kernel
private theorem cm_w22Longug019 : buildCMid 28 28 10 132 (nmin (104 + 1) 28) 0 = cML_w22Longug019 := by decide +kernel
private theorem rl_w22Longug019 : buildRInf 9 209 200 1 = rIL_w22Longug019 := by decide +kernel
private theorem w22Longug019_0 : pluckerChunk 104 28 28 10 132 9 14 cML_w22Longug019 rIL_w22Longug019 209 26 134 0 0 = (143883, 1710858) := by decide +kernel
private theorem w22Longug019_1 : pluckerChunk 104 28 28 10 132 9 14 cML_w22Longug019 rIL_w22Longug019 209 26 108 143883 1710858 = (507527, 10109232) := by decide +kernel
private theorem w22Longug019_2 : pluckerChunk 104 28 28 10 132 9 14 cML_w22Longug019 rIL_w22Longug019 209 26 82 507527 10109232 = (733012, 21023980) := by decide +kernel
private theorem w22Longug019_3 : pluckerChunk 104 28 28 10 132 9 14 cML_w22Longug019 rIL_w22Longug019 209 26 56 733012 21023980 = (817623, 27167206) := by decide +kernel
private theorem w22Longug019_4 : pluckerChunk 104 28 28 10 132 9 14 cML_w22Longug019 rIL_w22Longug019 209 26 30 817623 27167206 = (819793, 27370520) := by decide +kernel
private theorem w22Longug019_5 : pluckerChunk 104 28 28 10 132 9 14 cML_w22Longug019 rIL_w22Longug019 209 26 4 819793 27370520 = (819793, 27370520) := by decide +kernel
private theorem w22Longug019_6 : pluckerChunk 104 28 28 10 132 9 14 cML_w22Longug019 rIL_w22Longug019 209 4 0 819793 27370520 = (819793, 27370520) := by decide +kernel
theorem w22Longug019 : pluckerUGFast 104 28 28 10 132 9 = (819793, 27370520) := by
  apply pluckerUGFast_of_chunk cMF_w22Longug019 root_w22Longug019 cm_w22Longug019 rl_w22Longug019
  rw [show 28 + 132 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, w22Longug019_0]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, w22Longug019_1]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, w22Longug019_2]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w22Longug019_3]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w22Longug019_4]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w22Longug019_5]
  exact w22Longug019_6


end Koala7039.Projection

end BundlePiece2

section BundlePiece3

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w22Longstats011 : triStatsFast 88 23 23 8 = (11160, 553200, 159660) := by decide +kernel

private theorem w22Longrank011_0 : triRankChunk 64 23 23 8 70 19 0 = 157575 := by decide +kernel
private theorem w22Longrank011_1 : triRankChunk 64 23 23 8 19 0 157575 = 213660 := by decide +kernel
theorem w22Longrank011 : triRankFastB 64 88 23 23 8 = 213660 := by
  apply triRankFastB_of_chunk
  rw [show 88 + 1 = 70 + 19 by decide, triRankChunk_add, Nat.zero_add, w22Longrank011_0]
  exact w22Longrank011_1

private def cML_w22Longug020 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_w22Longug020 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141]
private theorem cMF_w22Longug020 : cFastB 23 23 8 111 23 23 = 144 := by decide +kernel
private theorem root_w22Longug020 : Nat.sqrt 144 = 12 := by decide +kernel
private theorem cm_w22Longug020 : buildCMid 23 23 8 111 (nmin (88 + 1) 23) 0 = cML_w22Longug020 := by decide +kernel
private theorem rl_w22Longug020 : buildRInf 7 144 200 1 = rIL_w22Longug020 := by decide +kernel
private theorem w22Longug020_0 : pluckerChunk 88 23 23 8 111 7 12 cML_w22Longug020 rIL_w22Longug020 144 26 108 0 0 = (113887, 1161806) := by decide +kernel
private theorem w22Longug020_1 : pluckerChunk 88 23 23 8 111 7 12 cML_w22Longug020 rIL_w22Longug020 144 26 82 113887 1161806 = (307094, 5981833) := by decide +kernel
private theorem w22Longug020_2 : pluckerChunk 88 23 23 8 111 7 12 cML_w22Longug020 rIL_w22Longug020 144 26 56 307094 5981833 = (402982, 10773477) := by decide +kernel
private theorem w22Longug020_3 : pluckerChunk 88 23 23 8 111 7 12 cML_w22Longug020 rIL_w22Longug020 144 26 30 402982 10773477 = (415380, 11650318) := by decide +kernel
private theorem w22Longug020_4 : pluckerChunk 88 23 23 8 111 7 12 cML_w22Longug020 rIL_w22Longug020 144 26 4 415380 11650318 = (415380, 11650318) := by decide +kernel
private theorem w22Longug020_5 : pluckerChunk 88 23 23 8 111 7 12 cML_w22Longug020 rIL_w22Longug020 144 4 0 415380 11650318 = (415380, 11650318) := by decide +kernel
theorem w22Longug020 : pluckerUGFast 88 23 23 8 111 7 = (415380, 11650318) := by
  apply pluckerUGFast_of_chunk cMF_w22Longug020 root_w22Longug020 cm_w22Longug020 rl_w22Longug020
  rw [show 23 + 111 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, w22Longug020_0]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, w22Longug020_1]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, w22Longug020_2]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, w22Longug020_3]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, w22Longug020_4]
  exact w22Longug020_5

theorem w22Longstats012 : triStatsFast 75 19 19 6 = (6517, 274351, 75754) := by decide +kernel

private theorem w22Longrank012_0 : triRankChunk 54 19 19 6 70 6 0 = 101948 := by decide +kernel
private theorem w22Longrank012_1 : triRankChunk 54 19 19 6 6 0 101948 = 104762 := by decide +kernel
theorem w22Longrank012 : triRankFastB 54 75 19 19 6 = 104762 := by
  apply triRankFastB_of_chunk
  rw [show 75 + 1 = 70 + 6 by decide, triRankChunk_add, Nat.zero_add, w22Longrank012_0]
  exact w22Longrank012_1

private def cML_w22Longug021 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 77, 83, 88, 92, 95, 97]
private def rIL_w22Longug021 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91]
private theorem cMF_w22Longug021 : cFastB 19 19 6 94 19 19 = 98 := by decide +kernel
private theorem root_w22Longug021 : Nat.sqrt 98 = 9 := by decide +kernel
private theorem cm_w22Longug021 : buildCMid 19 19 6 94 (nmin (75 + 1) 19) 0 = cML_w22Longug021 := by decide +kernel
private theorem rl_w22Longug021 : buildRInf 2 98 200 1 = rIL_w22Longug021 := by decide +kernel
private theorem w22Longug021_0 : pluckerChunk 75 19 19 6 94 2 9 cML_w22Longug021 rIL_w22Longug021 98 26 87 0 0 = (85565, 500657) := by decide +kernel
private theorem w22Longug021_1 : pluckerChunk 75 19 19 6 94 2 9 cML_w22Longug021 rIL_w22Longug021 98 26 61 85565 500657 = (196864, 2903395) := by decide +kernel
private theorem w22Longug021_2 : pluckerChunk 75 19 19 6 94 2 9 cML_w22Longug021 rIL_w22Longug021 98 26 35 196864 2903395 = (242012, 4968262) := by decide +kernel
private theorem w22Longug021_3 : pluckerChunk 75 19 19 6 94 2 9 cML_w22Longug021 rIL_w22Longug021 98 26 9 242012 4968262 = (243847, 5087914) := by decide +kernel
private theorem w22Longug021_4 : pluckerChunk 75 19 19 6 94 2 9 cML_w22Longug021 rIL_w22Longug021 98 9 0 243847 5087914 = (243847, 5087914) := by decide +kernel
theorem w22Longug021 : pluckerUGFast 75 19 19 6 94 2 = (243847, 5087914) := by
  apply pluckerUGFast_of_chunk cMF_w22Longug021 root_w22Longug021 cm_w22Longug021 rl_w22Longug021
  rw [show 19 + 94 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w22Longug021_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w22Longug021_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w22Longug021_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w22Longug021_3]
  exact w22Longug021_4

private def cML_w22Longug022 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 77, 83, 88, 92, 95, 97]
private def rIL_w22Longug022 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93]
private theorem cMF_w22Longug022 : cFastB 19 19 6 94 19 19 = 98 := by decide +kernel
private theorem root_w22Longug022 : Nat.sqrt 98 = 9 := by decide +kernel
private theorem cm_w22Longug022 : buildCMid 19 19 6 94 (nmin (75 + 1) 19) 0 = cML_w22Longug022 := by decide +kernel
private theorem rl_w22Longug022 : buildRInf 6 98 200 1 = rIL_w22Longug022 := by decide +kernel
private theorem w22Longug022_0 : pluckerChunk 75 19 19 6 94 6 9 cML_w22Longug022 rIL_w22Longug022 98 26 87 0 0 = (79520, 810587) := by decide +kernel
private theorem w22Longug022_1 : pluckerChunk 75 19 19 6 94 6 9 cML_w22Longug022 rIL_w22Longug022 98 26 61 79520 810587 = (176006, 3444218) := by decide +kernel
private theorem w22Longug022_2 : pluckerChunk 75 19 19 6 94 6 9 cML_w22Longug022 rIL_w22Longug022 98 26 35 176006 3444218 = (206653, 4992958) := by decide +kernel
private theorem w22Longug022_3 : pluckerChunk 75 19 19 6 94 6 9 cML_w22Longug022 rIL_w22Longug022 98 26 9 206653 4992958 = (206731, 4998533) := by decide +kernel
private theorem w22Longug022_4 : pluckerChunk 75 19 19 6 94 6 9 cML_w22Longug022 rIL_w22Longug022 98 9 0 206731 4998533 = (206731, 4998533) := by decide +kernel
theorem w22Longug022 : pluckerUGFast 75 19 19 6 94 6 = (206731, 4998533) := by
  apply pluckerUGFast_of_chunk cMF_w22Longug022 root_w22Longug022 cm_w22Longug022 rl_w22Longug022
  rw [show 19 + 94 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w22Longug022_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w22Longug022_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w22Longug022_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w22Longug022_3]
  exact w22Longug022_4

theorem w22Longstats013 : triStatsFast 66 18 18 6 = (5278, 197106, 58450) := w21Longstats014

theorem w22Longrank013 : triRankFastB 48 66 18 18 6 = 75607 := w21Longrank014

theorem w22Longug023 : pluckerUGFast 66 18 18 6 84 1 = (183572, 3179914) := endProjug158

theorem w22Longug024 : pluckerUGFast 66 18 18 6 84 6 = (143552, 3093699) := w21Longug027

theorem w22Longstats014 : triStatsFast 66 18 18 5 = (4872, 181895, 52388) := w21Longstats016

theorem w22Longrank014 : triRankFastB 48 66 18 18 5 = 69930 := w21Longrank016


end Koala7039.Projection

end BundlePiece3

section BundlePiece4

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w22Longug025 : pluckerUGFast 66 18 18 5 84 1 = (168621, 2937339) := w21Longug030

theorem w22Longug026 : pluckerUGFast 66 18 18 5 84 5 = (137912, 2876355) := w21Longug031

theorem w22Longstats015 : triStatsFast 65 17 17 5 = (4485, 164164, 46003) := w21Longstats018

theorem w22Longrank015 : triRankFastB 47 65 17 17 5 = 62958 := w21Longrank018

theorem w22Longug027 : pluckerUGFast 65 17 17 5 82 1 = (152341, 2640486) := w21Longug034

theorem w22Longug028 : pluckerUGFast 65 17 17 5 82 5 = (124594, 2587152) := w21Longug035

theorem w22Longstats016 : triStatsFast 86 25 25 9 = (12665, 621010, 197530) := by decide +kernel

private theorem w22Longrank016_0 : triRankChunk 63 25 25 9 70 17 0 = 191404 := by decide +kernel
private theorem w22Longrank016_1 : triRankChunk 63 25 25 9 17 0 191404 = 236749 := by decide +kernel
theorem w22Longrank016 : triRankFastB 63 86 25 25 9 = 236749 := by
  apply triRankFastB_of_chunk
  rw [show 86 + 1 = 70 + 17 by decide, triRankChunk_add, Nat.zero_add, w22Longrank016_0]
  exact w22Longrank016_1

private def cML_w22Longug029 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 134, 142, 149, 155, 160, 164, 167, 169]
private def rIL_w22Longug029 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106, 119, 133, 147, 162]
private theorem cMF_w22Longug029 : cFastB 25 25 9 111 25 25 = 170 := by decide +kernel
private theorem root_w22Longug029 : Nat.sqrt 170 = 13 := by decide +kernel
private theorem cm_w22Longug029 : buildCMid 25 25 9 111 (nmin (86 + 1) 25) 0 = cML_w22Longug029 := by decide +kernel
private theorem rl_w22Longug029 : buildRInf 6 170 200 1 = rIL_w22Longug029 := by decide +kernel
private theorem w22Longug029_0 : pluckerChunk 86 25 25 9 111 6 13 cML_w22Longug029 rIL_w22Longug029 170 26 110 0 0 = (116640, 1045220) := by decide +kernel
private theorem w22Longug029_1 : pluckerChunk 86 25 25 9 111 6 13 cML_w22Longug029 rIL_w22Longug029 170 26 84 116640 1045220 = (345704, 6029565) := by decide +kernel
private theorem w22Longug029_2 : pluckerChunk 86 25 25 9 111 6 13 cML_w22Longug029 rIL_w22Longug029 170 26 58 345704 6029565 = (460208, 11374918) := by decide +kernel
private theorem w22Longug029_3 : pluckerChunk 86 25 25 9 111 6 13 cML_w22Longug029 rIL_w22Longug029 170 26 32 460208 11374918 = (475934, 12438695) := by decide +kernel
private theorem w22Longug029_4 : pluckerChunk 86 25 25 9 111 6 13 cML_w22Longug029 rIL_w22Longug029 170 26 6 475934 12438695 = (475934, 12438695) := by decide +kernel
private theorem w22Longug029_5 : pluckerChunk 86 25 25 9 111 6 13 cML_w22Longug029 rIL_w22Longug029 170 6 0 475934 12438695 = (475934, 12438695) := by decide +kernel
theorem w22Longug029 : pluckerUGFast 86 25 25 9 111 6 = (475934, 12438695) := by
  apply pluckerUGFast_of_chunk cMF_w22Longug029 root_w22Longug029 cm_w22Longug029 rl_w22Longug029
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w22Longug029_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w22Longug029_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w22Longug029_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w22Longug029_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w22Longug029_4]
  exact w22Longug029_5

private def cML_w22Longug030 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 134, 142, 149, 155, 160, 164, 167, 169]
private def rIL_w22Longug030 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164]
private theorem cMF_w22Longug030 : cFastB 25 25 9 111 25 25 = 170 := by decide +kernel
private theorem root_w22Longug030 : Nat.sqrt 170 = 13 := by decide +kernel
private theorem cm_w22Longug030 : buildCMid 25 25 9 111 (nmin (86 + 1) 25) 0 = cML_w22Longug030 := by decide +kernel
private theorem rl_w22Longug030 : buildRInf 8 170 200 1 = rIL_w22Longug030 := by decide +kernel
private theorem w22Longug030_0 : pluckerChunk 86 25 25 9 111 8 13 cML_w22Longug030 rIL_w22Longug030 170 26 110 0 0 = (113250, 1241480) := by decide +kernel
private theorem w22Longug030_1 : pluckerChunk 86 25 25 9 111 8 13 cML_w22Longug030 rIL_w22Longug030 170 26 84 113250 1241480 = (331427, 6516788) := by decide +kernel
private theorem w22Longug030_2 : pluckerChunk 86 25 25 9 111 8 13 cML_w22Longug030 rIL_w22Longug030 170 26 58 331427 6516788 = (434777, 11587892) := by decide +kernel
private theorem w22Longug030_3 : pluckerChunk 86 25 25 9 111 8 13 cML_w22Longug030 rIL_w22Longug030 170 26 32 434777 11587892 = (445227, 12316572) := by decide +kernel
private theorem w22Longug030_4 : pluckerChunk 86 25 25 9 111 8 13 cML_w22Longug030 rIL_w22Longug030 170 26 6 445227 12316572 = (445227, 12316572) := by decide +kernel
private theorem w22Longug030_5 : pluckerChunk 86 25 25 9 111 8 13 cML_w22Longug030 rIL_w22Longug030 170 6 0 445227 12316572 = (445227, 12316572) := by decide +kernel
theorem w22Longug030 : pluckerUGFast 86 25 25 9 111 8 = (445227, 12316572) := by
  apply pluckerUGFast_of_chunk cMF_w22Longug030 root_w22Longug030 cm_w22Longug030 rl_w22Longug030
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w22Longug030_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w22Longug030_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w22Longug030_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w22Longug030_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w22Longug030_4]
  exact w22Longug030_5

theorem w22Longstats017 : triStatsFast 63 18 18 6 = (5005, 179361, 55342) := endProjstats032

theorem w22Longrank017 : triRankFastB 46 63 18 18 6 = 68600 := endProjrank032

theorem w22Longug031 : pluckerUGFast 63 18 18 6 81 1 = (166532, 2732166) := endProjug057


end Koala7039.Projection

end BundlePiece4

section BundlePiece5

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w22Longug032 : pluckerUGFast 63 18 18 6 81 6 = (128633, 2650229) := endProjug058

theorem w22Longstats018 : triStatsFast 85 24 24 8 = (11322, 546771, 167580) := w21Longstats017

theorem w22Longrank018 : triRankFastB 62 85 24 24 8 = 208305 := w21Longrank017

theorem w22Longug033 : pluckerUGFast 85 24 24 8 109 10 = (368609, 10703291) := w21Longug032

theorem w22Longug034 : pluckerUGFast 85 24 24 8 109 8 = (392046, 10821735) := w21Longug033

theorem w22Longstats019 : triStatsFast 94 30 30 13 = (20160, 1093281, 386162) := endProjstats080

theorem w22Longrank019 : triRankFastB 69 94 30 30 13 = 406399 := endProjrank080

theorem w22Longug035 : pluckerUGFast 94 30 30 13 124 10 = (746179, 22743710) := w141ug068

theorem w22Longug036 : pluckerUGFast 94 30 30 13 124 2 = (992458, 23604354) := endProjug160

theorem w22Longstats020 : triStatsFast 71 22 22 9 = (8540, 348425, 118875) := w21Longstats022

theorem w22Longrank020 : triRankFastB 52 71 22 22 9 = 130596 := w21Longrank022

theorem w22Longug037 : pluckerUGFast 71 22 22 9 93 4 = (278340, 5717399) := w21Longug042

theorem w22Longug038 : pluckerUGFast 71 22 22 9 93 1 = (326533, 5805474) := w21Longug043


end Koala7039.Projection

end BundlePiece5

section BundlePiece6

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w22Longstats021 : triStatsFast 56 16 16 6 = (3773, 120197, 37681) := w21Longstats023

theorem w22Longrank021 : triRankFastB 41 56 16 16 6 = 46312 := w21Longrank023

theorem w22Longug039 : pluckerUGFast 56 16 16 6 72 2 = (103679, 1624767) := w21Longug044

theorem w22Longug040 : pluckerUGFast 56 16 16 6 72 1 = (110986, 1634177) := w21Longug045

theorem w22Longstats022 : triStatsFast 48 14 14 6 = (2646, 72429, 23436) := w21Longstats024

theorem w22Longrank022 : triRankFastB 35 48 14 14 6 = 27566 := w21Longrank024

theorem w22Longug041 : pluckerUGFast 48 14 14 6 62 1 = (66238, 844996) := w21Longug046

theorem w22Longstats023 : triStatsFast 96 27 27 10 = (16533, 901527, 280181) := w21Longstats025

theorem w22Longrank023 : triRankFastB 70 96 27 27 10 = 342650 := w21Longrank025

theorem w22Longug042 : pluckerUGFast 96 27 27 10 123 18 = (506162, 18906440) := w21Longug047

theorem w22Longug043 : pluckerUGFast 96 27 27 10 123 2 = (819195, 20639793) := w21Longug048

theorem w22Longstats024 : triStatsFast 59 17 17 7 = (4532, 152284, 48716) := w21Longstats026

theorem w22Longrank024 : triRankFastB 43 59 17 17 7 = 57832 := w21Longrank026


end Koala7039.Projection

end BundlePiece6

section BundlePiece7

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w22Longug044 : pluckerUGFast 59 17 17 7 76 1 = (141200, 2169628) := w21Longug049

theorem w22Longug045 : pluckerUGFast 71 22 22 9 93 10 = (218457, 5474791) := w21Longug050

theorem w22Longug046 : pluckerUGFast 71 22 22 9 93 7 = (244874, 5607666) := w21Longug051

theorem w22Longstats025 : triStatsFast 107 31 31 12 = (24050, 1466920, 471120) := by decide +kernel

private theorem w22Longrank025_0 : triRankChunk 78 31 31 12 70 38 0 = 242683 := by decide +kernel
private theorem w22Longrank025_1 : triRankChunk 78 31 31 12 38 0 242683 = 551563 := by decide +kernel
theorem w22Longrank025 : triRankFastB 78 107 31 31 12 = 551563 := by
  apply triRankFastB_of_chunk
  rw [show 107 + 1 = 70 + 38 by decide, triRankChunk_add, Nat.zero_add, w22Longrank025_0]
  exact w22Longrank025_1

private def cML_w22Longug047 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 194, 205, 215, 224, 232, 239, 245, 250, 254, 257, 259]
private def rIL_w22Longug047 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243]
private theorem cMF_w22Longug047 : cFastB 31 31 12 138 31 31 = 260 := by decide +kernel
private theorem root_w22Longug047 : Nat.sqrt 260 = 16 := by decide +kernel
private theorem cm_w22Longug047 : buildCMid 31 31 12 138 (nmin (107 + 1) 31) 0 = cML_w22Longug047 := by decide +kernel
private theorem rl_w22Longug047 : buildRInf 21 260 200 1 = rIL_w22Longug047 := by decide +kernel
private theorem w22Longug047_0 : pluckerChunk 107 31 31 12 138 21 16 cML_w22Longug047 rIL_w22Longug047 260 26 143 0 0 = (129451, 3087566) := by decide +kernel
private theorem w22Longug047_1 : pluckerChunk 107 31 31 12 138 21 16 cML_w22Longug047 rIL_w22Longug047 260 26 117 129451 3087566 = (516359, 15936841) := by decide +kernel
private theorem w22Longug047_2 : pluckerChunk 107 31 31 12 138 21 16 cML_w22Longug047 rIL_w22Longug047 260 26 91 516359 15936841 = (742195, 28994925) := by decide +kernel
private theorem w22Longug047_3 : pluckerChunk 107 31 31 12 138 21 16 cML_w22Longug047 rIL_w22Longug047 260 26 65 742195 28994925 = (798832, 33566237) := by decide +kernel
private theorem w22Longug047_4 : pluckerChunk 107 31 31 12 138 21 16 cML_w22Longug047 rIL_w22Longug047 260 26 39 798832 33566237 = (798832, 33566237) := by decide +kernel
private theorem w22Longug047_5 : pluckerChunk 107 31 31 12 138 21 16 cML_w22Longug047 rIL_w22Longug047 260 26 13 798832 33566237 = (798832, 33566237) := by decide +kernel
private theorem w22Longug047_6 : pluckerChunk 107 31 31 12 138 21 16 cML_w22Longug047 rIL_w22Longug047 260 13 0 798832 33566237 = (798832, 33566237) := by decide +kernel
theorem w22Longug047 : pluckerUGFast 107 31 31 12 138 21 = (798832, 33566237) := by
  apply pluckerUGFast_of_chunk cMF_w22Longug047 root_w22Longug047 cm_w22Longug047 rl_w22Longug047
  rw [show 31 + 138 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w22Longug047_0]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w22Longug047_1]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w22Longug047_2]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w22Longug047_3]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w22Longug047_4]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w22Longug047_5]
  exact w22Longug047_6

private def cML_w22Longug048 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 194, 205, 215, 224, 232, 239, 245, 250, 254, 257, 259]
private def rIL_w22Longug048 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254]
private theorem cMF_w22Longug048 : cFastB 31 31 12 138 31 31 = 260 := by decide +kernel
private theorem root_w22Longug048 : Nat.sqrt 260 = 16 := by decide +kernel
private theorem cm_w22Longug048 : buildCMid 31 31 12 138 (nmin (107 + 1) 31) 0 = cML_w22Longug048 := by decide +kernel
private theorem rl_w22Longug048 : buildRInf 3 260 200 1 = rIL_w22Longug048 := by decide +kernel
private theorem w22Longug048_0 : pluckerChunk 107 31 31 12 138 3 16 cML_w22Longug048 rIL_w22Longug048 260 26 143 0 0 = (160573, 938384) := by decide +kernel
private theorem w22Longug048_1 : pluckerChunk 107 31 31 12 138 3 16 cML_w22Longug048 rIL_w22Longug048 260 26 117 160573 938384 = (680469, 7828553) := by decide +kernel
private theorem w22Longug048_2 : pluckerChunk 107 31 31 12 138 3 16 cML_w22Longug048 rIL_w22Longug048 260 26 91 680469 7828553 = (1054868, 21348606) := by decide +kernel
private theorem w22Longug048_3 : pluckerChunk 107 31 31 12 138 3 16 cML_w22Longug048 rIL_w22Longug048 260 26 65 1054868 21348606 = (1253508, 33509846) := by decide +kernel
private theorem w22Longug048_4 : pluckerChunk 107 31 31 12 138 3 16 cML_w22Longug048 rIL_w22Longug048 260 26 39 1253508 33509846 = (1294323, 36906598) := by decide +kernel
private theorem w22Longug048_5 : pluckerChunk 107 31 31 12 138 3 16 cML_w22Longug048 rIL_w22Longug048 260 26 13 1294323 36906598 = (1294323, 36906598) := by decide +kernel
private theorem w22Longug048_6 : pluckerChunk 107 31 31 12 138 3 16 cML_w22Longug048 rIL_w22Longug048 260 13 0 1294323 36906598 = (1294323, 36906598) := by decide +kernel
theorem w22Longug048 : pluckerUGFast 107 31 31 12 138 3 = (1294323, 36906598) := by
  apply pluckerUGFast_of_chunk cMF_w22Longug048 root_w22Longug048 cm_w22Longug048 rl_w22Longug048
  rw [show 31 + 138 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w22Longug048_0]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w22Longug048_1]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w22Longug048_2]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w22Longug048_3]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w22Longug048_4]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w22Longug048_5]
  exact w22Longug048_6

theorem w22Longstats026 : triStatsFast 105 32 32 13 = (25200, 1517670, 512190) := w141stats031

theorem w22Longrank026 : triRankFastB 77 105 32 32 13 = 570035 := w141rank031

private def cML_w22Longug049 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_w22Longug049 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261]
private theorem cMF_w22Longug049 : cFastB 32 32 13 137 32 32 = 280 := by decide +kernel
private theorem root_w22Longug049 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_w22Longug049 : buildCMid 32 32 13 137 (nmin (105 + 1) 32) 0 = cML_w22Longug049 := by decide +kernel
private theorem rl_w22Longug049 : buildRInf 14 280 200 1 = rIL_w22Longug049 := by decide +kernel
private theorem w22Longug049_0 : pluckerChunk 105 32 32 13 137 14 16 cML_w22Longug049 rIL_w22Longug049 280 26 143 0 0 = (138096, 2326764) := by decide +kernel
private theorem w22Longug049_1 : pluckerChunk 105 32 32 13 137 14 16 cML_w22Longug049 rIL_w22Longug049 280 26 117 138096 2326764 = (587100, 13800748) := by decide +kernel
private theorem w22Longug049_2 : pluckerChunk 105 32 32 13 137 14 16 cML_w22Longug049 rIL_w22Longug049 280 26 91 587100 13800748 = (870630, 27966848) := by decide +kernel
private theorem w22Longug049_3 : pluckerChunk 105 32 32 13 137 14 16 cML_w22Longug049 rIL_w22Longug049 280 26 65 870630 27966848 = (966665, 35068163) := by decide +kernel
private theorem w22Longug049_4 : pluckerChunk 105 32 32 13 137 14 16 cML_w22Longug049 rIL_w22Longug049 280 26 39 966665 35068163 = (967880, 35185029) := by decide +kernel
private theorem w22Longug049_5 : pluckerChunk 105 32 32 13 137 14 16 cML_w22Longug049 rIL_w22Longug049 280 26 13 967880 35185029 = (967880, 35185029) := by decide +kernel
private theorem w22Longug049_6 : pluckerChunk 105 32 32 13 137 14 16 cML_w22Longug049 rIL_w22Longug049 280 13 0 967880 35185029 = (967880, 35185029) := by decide +kernel
theorem w22Longug049 : pluckerUGFast 105 32 32 13 137 14 = (967880, 35185029) := by
  apply pluckerUGFast_of_chunk cMF_w22Longug049 root_w22Longug049 cm_w22Longug049 rl_w22Longug049
  rw [show 32 + 137 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, w22Longug049_0]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, w22Longug049_1]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, w22Longug049_2]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, w22Longug049_3]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, w22Longug049_4]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, w22Longug049_5]
  exact w22Longug049_6

theorem w22Longug050 : pluckerUGFast 105 32 32 13 137 2 = (1389495, 37020785) := w141ug060

theorem w22Longstats027 : triStatsFast 71 21 21 9 = (7995, 324350, 106885) := w21Longstats029

theorem w22Longrank027 : triRankFastB 52 71 21 21 9 = 123194 := w21Longrank029


end Koala7039.Projection

end BundlePiece7

section BundlePiece8

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private def cML_w22Longug051 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 94, 102, 109, 115, 120, 124, 127, 129]
private def rIL_w22Longug051 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126]
private theorem cMF_w22Longug051 : cFastB 21 21 9 92 21 21 = 130 := by decide +kernel
private theorem root_w22Longug051 : Nat.sqrt 130 = 11 := by decide +kernel
private theorem cm_w22Longug051 : buildCMid 21 21 9 92 (nmin (71 + 1) 21) 0 = cML_w22Longug051 := by decide +kernel
private theorem rl_w22Longug051 : buildRInf 4 130 200 1 = rIL_w22Longug051 := by decide +kernel
private theorem w22Longug051_0 : pluckerChunk 71 21 21 9 92 4 11 cML_w22Longug051 rIL_w22Longug051 130 26 87 0 0 = (89261, 655471) := by decide +kernel
private theorem w22Longug051_1 : pluckerChunk 71 21 21 9 92 4 11 cML_w22Longug051 rIL_w22Longug051 130 26 61 89261 655471 = (217797, 3493567) := by decide +kernel
private theorem w22Longug051_2 : pluckerChunk 71 21 21 9 92 4 11 cML_w22Longug051 rIL_w22Longug051 130 26 35 217797 3493567 = (259384, 5377217) := by decide +kernel
private theorem w22Longug051_3 : pluckerChunk 71 21 21 9 92 4 11 cML_w22Longug051 rIL_w22Longug051 130 26 9 259384 5377217 = (259680, 5396591) := by decide +kernel
private theorem w22Longug051_4 : pluckerChunk 71 21 21 9 92 4 11 cML_w22Longug051 rIL_w22Longug051 130 9 0 259680 5396591 = (259680, 5396591) := by decide +kernel
theorem w22Longug051 : pluckerUGFast 71 21 21 9 92 4 = (259680, 5396591) := by
  apply pluckerUGFast_of_chunk cMF_w22Longug051 root_w22Longug051 cm_w22Longug051 rl_w22Longug051
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, w22Longug051_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w22Longug051_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w22Longug051_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w22Longug051_3]
  exact w22Longug051_4

theorem w22Longug052 : pluckerUGFast 71 21 21 9 92 1 = (304105, 5475618) := w21Longug057

theorem w22Longstats028 : triStatsFast 52 15 15 6 = (3185, 94325, 30037) := w21Longstats030

theorem w22Longrank028 : triRankFastB 38 52 15 15 6 = 36134 := w21Longrank030

theorem w22Longug053 : pluckerUGFast 52 15 15 6 67 1 = (86716, 1191345) := w21Longug058

theorem w22Longug054 : pluckerUGFast 52 15 15 6 67 0 = (94281, 1196578) := w21Longug059

theorem w22Longstats029 : triStatsFast 41 12 12 5 = (1728, 40412, 13036) := w21Longstats031

theorem w22Longrank029 : triRankFastB 30 41 12 12 5 = 15555 := w21Longrank031

theorem w22Longug055 : pluckerUGFast 41 12 12 5 53 0 = (40412, 408578) := w21Longug060

theorem w22Longstats030 : triStatsFast 85 24 24 9 = (11840, 571880, 178430) := w21Longstats032

theorem w22Longrank030 : triRankFastB 62 85 24 24 9 = 217615 := w21Longrank032

theorem w22Longug056 : pluckerUGFast 85 24 24 9 109 16 = (320797, 10637052) := w21Longug061

theorem w22Longug057 : pluckerUGFast 85 24 24 9 109 1 = (540620, 11651825) := w21Longug062


end Koala7039.Projection

end BundlePiece8

section BundlePiece9

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w22Longug058 : pluckerUGFast 48 14 14 6 62 0 = (72429, 849039) := w21Longug063

theorem w22Longstats031 : triStatsFast 63 19 19 7 = (5668, 204464, 67104) := w21Longstats033

theorem w22Longrank031 : triRankFastB 46 63 19 19 7 = 76935 := w21Longrank033

theorem w22Longug059 : pluckerUGFast 63 19 19 7 82 8 = (133910, 2919481) := w21Longug064

theorem w22Longug060 : pluckerUGFast 63 19 19 7 82 1 = (190095, 3064835) := w21Longug065

theorem w22Longstats032 : triStatsFast 53 16 16 6 = (3542, 107492, 35308) := w21Longstats034

theorem w22Longrank032 : triRankFastB 39 53 16 16 6 = 41306 := w21Longrank034

theorem w22Longug061 : pluckerUGFast 53 16 16 6 69 5 = (77077, 1323375) := w21Longug066

theorem w22Longug062 : pluckerUGFast 53 16 16 6 69 0 = (107360, 1371795) := w21Longug067

theorem w22Longstats033 : triStatsFast 93 27 27 10 = (15939, 845097, 269852) := w21Longstats044

theorem w22Longrank033 : triRankFastB 68 93 27 27 10 = 320473 := w21Longrank044

theorem w22Longug063 : pluckerUGFast 93 27 27 10 120 18 = (464621, 16918208) := w21Longug085

theorem w22Longug064 : pluckerUGFast 93 27 27 10 120 1 = (801967, 18640133) := w21Longug086


end Koala7039.Projection

end BundlePiece9

section BundlePiece10

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w22Longstats034 : triStatsFast 136 38 38 15 = (45312, 3498400, 1093968) := w21Longstats001

theorem w22Longrank034 : triRankFastB 99 136 38 38 15 = 1321440 := w21Longrank001

theorem w22Longug065 : pluckerUGFast 136 38 38 15 174 23 = (2054484, 104826954) := w21Longug001

theorem w22Longug066 : pluckerUGFast 136 38 38 15 174 15 = (2391507, 108789778) := w21Longug002

theorem w22Longstats035 : triStatsFast 104 32 32 13 = (24920, 1488270, 506345) := endProjstats059

theorem w22Longrank035 : triRankFastB 76 104 32 32 13 = 552955 := endProjrank059

private def cML_w22Longug067 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_w22Longug067 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 270]
private theorem cMF_w22Longug067 : cFastB 32 32 13 136 32 32 = 280 := by decide +kernel
private theorem root_w22Longug067 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_w22Longug067 : buildCMid 32 32 13 136 (nmin (104 + 1) 32) 0 = cML_w22Longug067 := by decide +kernel
private theorem rl_w22Longug067 : buildRInf 17 280 200 1 = rIL_w22Longug067 := by decide +kernel
private theorem w22Longug067_0 : pluckerChunk 104 32 32 13 136 17 16 cML_w22Longug067 rIL_w22Longug067 280 26 142 0 0 = (131180, 2604020) := by decide +kernel
private theorem w22Longug067_1 : pluckerChunk 104 32 32 13 136 17 16 cML_w22Longug067 rIL_w22Longug067 280 26 116 131180 2604020 = (551890, 14623765) := by decide +kernel
private theorem w22Longug067_2 : pluckerChunk 104 32 32 13 136 17 16 cML_w22Longug067 rIL_w22Longug067 280 26 90 551890 14623765 = (805806, 28059603) := by decide +kernel
private theorem w22Longug067_3 : pluckerChunk 104 32 32 13 136 17 16 cML_w22Longug067 rIL_w22Longug067 280 26 64 805806 28059603 = (875662, 33380773) := by decide +kernel
private theorem w22Longug067_4 : pluckerChunk 104 32 32 13 136 17 16 cML_w22Longug067 rIL_w22Longug067 280 26 38 875662 33380773 = (875719, 33386511) := by decide +kernel
private theorem w22Longug067_5 : pluckerChunk 104 32 32 13 136 17 16 cML_w22Longug067 rIL_w22Longug067 280 26 12 875719 33386511 = (875719, 33386511) := by decide +kernel
private theorem w22Longug067_6 : pluckerChunk 104 32 32 13 136 17 16 cML_w22Longug067 rIL_w22Longug067 280 12 0 875719 33386511 = (875719, 33386511) := by decide +kernel
theorem w22Longug067 : pluckerUGFast 104 32 32 13 136 17 = (875719, 33386511) := by
  apply pluckerUGFast_of_chunk cMF_w22Longug067 root_w22Longug067 cm_w22Longug067 rl_w22Longug067
  rw [show 32 + 136 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, w22Longug067_0]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w22Longug067_1]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w22Longug067_2]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w22Longug067_3]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w22Longug067_4]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w22Longug067_5]
  exact w22Longug067_6

theorem w22Longug068 : pluckerUGFast 104 32 32 13 136 1 = (1420770, 35949075) := endProjug114

theorem w22Longstats036 : triStatsFast 71 21 21 8 = (7749, 314328, 102093) := w21Longstats054

theorem w22Longrank036 : triRankFastB 52 71 21 21 8 = 119474 := w21Longrank054

theorem w22Longug069 : pluckerUGFast 71 21 21 8 92 7 = (222027, 5137194) := w21Longug107

theorem w22Longug070 : pluckerUGFast 71 21 21 8 92 0 = (313918, 5326452) := w21Longug108

theorem w22Longstats037 : triStatsFast 49 15 15 6 = (2975, 83615, 28000) := w21Longstats038


end Koala7039.Projection

end BundlePiece10

section BundlePiece11

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w22Longrank037 : triRankFastB 36 49 15 15 6 = 31933 := w21Longrank038

theorem w22Longug071 : pluckerUGFast 49 15 15 6 64 1 = (76510, 981611) := w21Longug074

theorem w22Longug072 : pluckerUGFast 49 15 15 6 64 0 = (83574, 986505) := w21Longug075

theorem w22Longstats038 : triStatsFast 37 10 10 4 = (1155, 24150, 7215) := w21Longstats039

theorem w22Longrank038 : triRankFastB 27 37 10 10 4 = 9470 := w21Longrank039

theorem w22Longug073 : pluckerUGFast 37 10 10 4 47 0 = (24150, 226866) := w21Longug076

theorem w22Longstats039 : triStatsFast 81 23 23 8 = (10152, 467520, 144876) := w21Longstats040

theorem w22Longrank039 : triRankFastB 59 81 23 23 8 = 177300 := w21Longrank040

theorem w22Longug074 : pluckerUGFast 81 23 23 8 104 15 = (264553, 8316519) := w21Longug077

theorem w22Longug075 : pluckerUGFast 81 23 23 8 104 1 = (440330, 9081902) := w21Longug078

theorem w22Longstats040 : triStatsFast 45 13 13 5 = (2133, 54666, 17297) := w21Longstats041

theorem w22Longrank040 : triRankFastB 33 45 13 13 5 = 21180 := w21Longrank041

theorem w22Longug076 : pluckerUGFast 45 13 13 5 58 1 = (49719, 601944) := w21Longug079


end Koala7039.Projection

end BundlePiece11

section BundlePiece12

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w22Longug077 : pluckerUGFast 45 13 13 5 58 0 = (54628, 605457) := w21Longug080

theorem w22Longstats041 : triStatsFast 55 16 16 6 = (3696, 115885, 36890) := w21Longstats042

theorem w22Longrank041 : triRankFastB 40 55 16 16 6 = 43771 := w21Longrank042

theorem w22Longug078 : pluckerUGFast 55 16 16 6 71 7 = (76411, 1470056) := w21Longug081

theorem w22Longug079 : pluckerUGFast 55 16 16 6 71 0 = (115747, 1547490) := w21Longug082

theorem w22Longstats042 : triStatsFast 49 14 14 5 = (2580, 71905, 22335) := w21Longstats043

theorem w22Longrank042 : triRankFastB 36 49 14 14 5 = 28020 := w21Longrank043

theorem w22Longug080 : pluckerUGFast 49 14 14 5 63 4 = (53761, 840811) := w21Longug083

theorem w22Longug081 : pluckerUGFast 49 14 14 5 63 0 = (71782, 865907) := w21Longug084

theorem w22Longstats043 : triStatsFast 86 25 25 10 = (13112, 643016, 207570) := w21Longstats006

theorem w22Longrank043 : triRankFastB 63 86 25 25 10 = 244925 := w21Longrank006

private def cML_w22Longug082 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_w22Longug082 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166]
private theorem cMF_w22Longug082 : cFastB 25 25 10 111 25 25 = 176 := by decide +kernel
private theorem root_w22Longug082 : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_w22Longug082 : buildCMid 25 25 10 111 (nmin (86 + 1) 25) 0 = cML_w22Longug082 := by decide +kernel
private theorem rl_w22Longug082 : buildRInf 12 176 200 1 = rIL_w22Longug082 := by decide +kernel
private theorem w22Longug082_0 : pluckerChunk 86 25 25 10 111 12 13 cML_w22Longug082 rIL_w22Longug082 176 26 110 0 0 = (107847, 1607112) := by decide +kernel
private theorem w22Longug082_1 : pluckerChunk 86 25 25 10 111 12 13 cML_w22Longug082 rIL_w22Longug082 176 26 84 107847 1607112 = (314810, 7448266) := by decide +kernel
private theorem w22Longug082_2 : pluckerChunk 86 25 25 10 111 12 13 cML_w22Longug082 rIL_w22Longug082 176 26 58 314810 7448266 = (402810, 12095345) := by decide +kernel
private theorem w22Longug082_3 : pluckerChunk 86 25 25 10 111 12 13 cML_w22Longug082 rIL_w22Longug082 176 26 32 402810 12095345 = (407365, 12428947) := by decide +kernel
private theorem w22Longug082_4 : pluckerChunk 86 25 25 10 111 12 13 cML_w22Longug082 rIL_w22Longug082 176 26 6 407365 12428947 = (407365, 12428947) := by decide +kernel
private theorem w22Longug082_5 : pluckerChunk 86 25 25 10 111 12 13 cML_w22Longug082 rIL_w22Longug082 176 6 0 407365 12428947 = (407365, 12428947) := by decide +kernel
theorem w22Longug082 : pluckerUGFast 86 25 25 10 111 12 = (407365, 12428947) := by
  apply pluckerUGFast_of_chunk cMF_w22Longug082 root_w22Longug082 cm_w22Longug082 rl_w22Longug082
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w22Longug082_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w22Longug082_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w22Longug082_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w22Longug082_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w22Longug082_4]
  exact w22Longug082_5

private def cML_w22Longug083 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_w22Longug083 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169]
private theorem cMF_w22Longug083 : cFastB 25 25 10 111 25 25 = 176 := by decide +kernel
private theorem root_w22Longug083 : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_w22Longug083 : buildCMid 25 25 10 111 (nmin (86 + 1) 25) 0 = cML_w22Longug083 := by decide +kernel
private theorem rl_w22Longug083 : buildRInf 0 176 200 1 = rIL_w22Longug083 := by decide +kernel
private theorem w22Longug083_0 : pluckerChunk 86 25 25 10 111 0 13 cML_w22Longug083 rIL_w22Longug083 176 26 110 0 0 = (128477, 369017) := by decide +kernel
private theorem w22Longug083_1 : pluckerChunk 86 25 25 10 111 0 13 cML_w22Longug083 rIL_w22Longug083 176 26 84 128477 369017 = (412804, 3729720) := by decide +kernel
private theorem w22Longug083_2 : pluckerChunk 86 25 25 10 111 0 13 cML_w22Longug083 rIL_w22Longug083 176 26 58 412804 3729720 = (585366, 9802462) := by decide +kernel
private theorem w22Longug083_3 : pluckerChunk 86 25 25 10 111 0 13 cML_w22Longug083 rIL_w22Longug083 176 26 32 585366 9802462 = (641637, 13088972) := by decide +kernel
private theorem w22Longug083_4 : pluckerChunk 86 25 25 10 111 0 13 cML_w22Longug083 rIL_w22Longug083 176 26 6 641637 13088972 = (642515, 13157639) := by decide +kernel
private theorem w22Longug083_5 : pluckerChunk 86 25 25 10 111 0 13 cML_w22Longug083 rIL_w22Longug083 176 6 0 642515 13157639 = (642515, 13157639) := by decide +kernel
theorem w22Longug083 : pluckerUGFast 86 25 25 10 111 0 = (642515, 13157639) := by
  apply pluckerUGFast_of_chunk cMF_w22Longug083 root_w22Longug083 cm_w22Longug083 rl_w22Longug083
  rw [show 25 + 111 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, w22Longug083_0]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, w22Longug083_1]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, w22Longug083_2]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, w22Longug083_3]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, w22Longug083_4]
  exact w22Longug083_5


end Koala7039.Projection

end BundlePiece12

section BundlePiece13

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w22Longstats044 : triStatsFast 74 21 21 8 = (8127, 341922, 107214) := w21Longstats049

theorem w22Longrank044 : triRankFastB 54 74 21 21 8 = 130311 := w21Longrank049

private def cML_w22Longug084 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_w22Longug084 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121]
private theorem cMF_w22Longug084 : cFastB 21 21 8 95 21 21 = 126 := by decide +kernel
private theorem root_w22Longug084 : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_w22Longug084 : buildCMid 21 21 8 95 (nmin (74 + 1) 21) 0 = cML_w22Longug084 := by decide +kernel
private theorem rl_w22Longug084 : buildRInf 9 126 200 1 = rIL_w22Longug084 := by decide +kernel
private theorem w22Longug084_0 : pluckerChunk 74 21 21 8 95 9 11 cML_w22Longug084 rIL_w22Longug084 126 26 90 0 0 = (84331, 1059939) := by decide +kernel
private theorem w22Longug084_1 : pluckerChunk 74 21 21 8 95 9 11 cML_w22Longug084 rIL_w22Longug084 126 26 64 84331 1059939 = (197977, 4284316) := by decide +kernel
private theorem w22Longug084_2 : pluckerChunk 74 21 21 8 95 9 11 cML_w22Longug084 rIL_w22Longug084 126 26 38 197977 4284316 = (228227, 5823822) := by decide +kernel
private theorem w22Longug084_3 : pluckerChunk 74 21 21 8 95 9 11 cML_w22Longug084 rIL_w22Longug084 126 26 12 228227 5823822 = (228227, 5823822) := by decide +kernel
private theorem w22Longug084_4 : pluckerChunk 74 21 21 8 95 9 11 cML_w22Longug084 rIL_w22Longug084 126 12 0 228227 5823822 = (228227, 5823822) := by decide +kernel
theorem w22Longug084 : pluckerUGFast 74 21 21 8 95 9 = (228227, 5823822) := by
  apply pluckerUGFast_of_chunk cMF_w22Longug084 root_w22Longug084 cm_w22Longug084 rl_w22Longug084
  rw [show 21 + 95 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w22Longug084_0]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w22Longug084_1]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w22Longug084_2]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w22Longug084_3]
  exact w22Longug084_4

theorem w22Longug085 : pluckerUGFast 74 21 21 8 95 0 = (341491, 6099219) := w21Longug095

theorem w22Longstats045 : triStatsFast 56 17 17 7 = (4268, 136972, 45800) := endProjstats012

theorem w22Longrank045 : triRankFastB 41 56 17 17 7 = 51847 := endProjrank012

private def cML_w22Longug086 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_w22Longug086 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82]
private theorem cMF_w22Longug086 : cFastB 17 17 7 73 17 17 = 88 := by decide +kernel
private theorem root_w22Longug086 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_w22Longug086 : buildCMid 17 17 7 73 (nmin (56 + 1) 17) 0 = cML_w22Longug086 := by decide +kernel
private theorem rl_w22Longug086 : buildRInf 3 88 200 1 = rIL_w22Longug086 := by decide +kernel
private theorem w22Longug086_0 : pluckerChunk 56 17 17 7 73 3 9 cML_w22Longug086 rIL_w22Longug086 88 26 64 0 0 = (55354, 403475) := by decide +kernel
private theorem w22Longug086_1 : pluckerChunk 56 17 17 7 73 3 9 cML_w22Longug086 rIL_w22Longug086 88 26 38 55354 403475 = (106548, 1615751) := by decide +kernel
private theorem w22Longug086_2 : pluckerChunk 56 17 17 7 73 3 9 cML_w22Longug086 rIL_w22Longug086 88 26 12 106548 1615751 = (110929, 1805356) := by decide +kernel
private theorem w22Longug086_3 : pluckerChunk 56 17 17 7 73 3 9 cML_w22Longug086 rIL_w22Longug086 88 12 0 110929 1805356 = (110929, 1805356) := by decide +kernel
theorem w22Longug086 : pluckerUGFast 56 17 17 7 73 3 = (110929, 1805356) := by
  apply pluckerUGFast_of_chunk cMF_w22Longug086 root_w22Longug086 cm_w22Longug086 rl_w22Longug086
  rw [show 17 + 73 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w22Longug086_0]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w22Longug086_1]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w22Longug086_2]
  exact w22Longug086_3

theorem w22Longug087 : pluckerUGFast 56 17 17 7 73 0 = (136925, 1836410) := endProjug023

private def cML_w22Longug088 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_w22Longug088 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55]
private theorem cMF_w22Longug088 : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem root_w22Longug088 : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_w22Longug088 : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_w22Longug088 := by decide +kernel
private theorem rl_w22Longug088 : buildRInf 2 60 200 1 = rIL_w22Longug088 := by decide +kernel
private theorem w22Longug088_0 : pluckerChunk 49 14 14 5 63 2 7 cML_w22Longug088 rIL_w22Longug088 60 26 51 0 0 = (36982, 266058) := by decide +kernel
private theorem w22Longug088_1 : pluckerChunk 49 14 14 5 63 2 7 cML_w22Longug088 rIL_w22Longug088 60 26 25 36982 266058 = (60654, 839586) := by decide +kernel
private theorem w22Longug088_2 : pluckerChunk 49 14 14 5 63 2 7 cML_w22Longug088 rIL_w22Longug088 60 25 0 60654 839586 = (61015, 855160) := by decide +kernel
theorem w22Longug088 : pluckerUGFast 49 14 14 5 63 2 = (61015, 855160) := by
  apply pluckerUGFast_of_chunk cMF_w22Longug088 root_w22Longug088 cm_w22Longug088 rl_w22Longug088
  rw [show 14 + 63 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, w22Longug088_0]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, w22Longug088_1]
  exact w22Longug088_2

theorem w22Longstats046 : triStatsFast 42 12 12 4 = (1665, 39765, 12190) := w21Longstats066

theorem w22Longrank046 : triRankFastB 31 42 12 12 4 = 15730 := w21Longrank066

theorem w22Longug089 : pluckerUGFast 42 12 12 4 54 1 = (35918, 411976) := endProjug135

theorem w22Longug090 : pluckerUGFast 42 12 12 4 54 0 = (39660, 414787) := w21Longug130


end Koala7039.Projection

end BundlePiece13

section BundlePiece14

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w22Longstats047 : triStatsFast 36 10 10 4 = (1120, 22855, 6990) := endProjstats015

theorem w22Longrank047 : triRankFastB 26 36 10 10 4 = 8700 := endProjrank015

theorem w22Longug091 : pluckerUGFast 36 10 10 4 46 0 = (22855, 207836) := endProjug026

theorem w22Longstats048 : triStatsFast 40 10 10 3 = (1152, 25816, 6920) := w21Longstats048

theorem w22Longrank048 : triRankFastB 29 40 10 10 3 = 10180 := w21Longrank048

theorem w22Longug092 : pluckerUGFast 40 10 10 3 50 0 = (25714, 266691) := w21Longug093

theorem w22Longug093 : pluckerUGFast 74 21 21 8 95 14 = (191461, 5546578) := w21Longug094

theorem w22Longug094 : pluckerUGFast 52 15 15 6 67 7 = (61094, 1131368) := endProjug123

theorem w22Longstats049 : triStatsFast 38 11 11 4 = (1340, 29000, 9090) := endProjstats014

theorem w22Longrank049 : triRankFastB 28 38 11 11 4 = 11410 := endProjrank014

theorem w22Longug095 : pluckerUGFast 38 11 11 4 49 0 = (28968, 274452) := endProjug025

private def cML_w22Longug096 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_w22Longug096 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271]
private theorem cMF_w22Longug096 : cFastB 32 32 13 136 32 32 = 280 := by decide +kernel
private theorem root_w22Longug096 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_w22Longug096 : buildCMid 32 32 13 136 (nmin (104 + 1) 32) 0 = cML_w22Longug096 := by decide +kernel
private theorem rl_w22Longug096 : buildRInf 19 280 200 1 = rIL_w22Longug096 := by decide +kernel
private theorem w22Longug096_0 : pluckerChunk 104 32 32 13 136 19 16 cML_w22Longug096 rIL_w22Longug096 280 26 142 0 0 = (127722, 2790948) := by decide +kernel
private theorem w22Longug096_1 : pluckerChunk 104 32 32 13 136 19 16 cML_w22Longug096 rIL_w22Longug096 280 26 116 127722 2790948 = (534440, 15218054) := by decide +kernel
private theorem w22Longug096_2 : pluckerChunk 104 32 32 13 136 19 16 cML_w22Longug096 rIL_w22Longug096 280 26 90 534440 15218054 = (773770, 28344154) := by decide +kernel
private theorem w22Longug096_3 : pluckerChunk 104 32 32 13 136 19 16 cML_w22Longug096 rIL_w22Longug096 280 26 64 773770 28344154 = (831965, 32864966) := by decide +kernel
private theorem w22Longug096_4 : pluckerChunk 104 32 32 13 136 19 16 cML_w22Longug096 rIL_w22Longug096 280 26 38 831965 32864966 = (831965, 32864966) := by decide +kernel
private theorem w22Longug096_5 : pluckerChunk 104 32 32 13 136 19 16 cML_w22Longug096 rIL_w22Longug096 280 26 12 831965 32864966 = (831965, 32864966) := by decide +kernel
private theorem w22Longug096_6 : pluckerChunk 104 32 32 13 136 19 16 cML_w22Longug096 rIL_w22Longug096 280 12 0 831965 32864966 = (831965, 32864966) := by decide +kernel
theorem w22Longug096 : pluckerUGFast 104 32 32 13 136 19 = (831965, 32864966) := by
  apply pluckerUGFast_of_chunk cMF_w22Longug096 root_w22Longug096 cm_w22Longug096 rl_w22Longug096
  rw [show 32 + 136 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, w22Longug096_0]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w22Longug096_1]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w22Longug096_2]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w22Longug096_3]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w22Longug096_4]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w22Longug096_5]
  exact w22Longug096_6

private def cML_w22Longug097 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_w22Longug097 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156, 169, 182, 196, 210, 225, 240, 256, 272]
private theorem cMF_w22Longug097 : cFastB 32 32 13 136 32 32 = 280 := by decide +kernel
private theorem root_w22Longug097 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_w22Longug097 : buildCMid 32 32 13 136 (nmin (104 + 1) 32) 0 = cML_w22Longug097 := by decide +kernel
private theorem rl_w22Longug097 : buildRInf 0 280 200 1 = rIL_w22Longug097 := by decide +kernel
private theorem w22Longug097_0 : pluckerChunk 104 32 32 13 136 0 16 cML_w22Longug097 rIL_w22Longug097 280 26 142 0 0 = (160573, 456665) := by decide +kernel
private theorem w22Longug097_1 : pluckerChunk 104 32 32 13 136 0 16 cML_w22Longug097 rIL_w22Longug097 280 26 116 160573 456665 = (726272, 5123839) := by decide +kernel
private theorem w22Longug097_2 : pluckerChunk 104 32 32 13 136 0 16 cML_w22Longug097 rIL_w22Longug097 280 26 90 726272 5123839 = (1164889, 17294276) := by decide +kernel
private theorem w22Longug097_3 : pluckerChunk 104 32 32 13 136 0 16 cML_w22Longug097 rIL_w22Longug097 280 26 64 1164889 17294276 = (1414801, 30501080) := by decide +kernel
private theorem w22Longug097_4 : pluckerChunk 104 32 32 13 136 0 16 cML_w22Longug097 rIL_w22Longug097 280 26 38 1414801 30501080 = (1486444, 35927597) := by decide +kernel
private theorem w22Longug097_5 : pluckerChunk 104 32 32 13 136 0 16 cML_w22Longug097 rIL_w22Longug097 280 26 12 1486444 35927597 = (1487161, 35996861) := by decide +kernel
private theorem w22Longug097_6 : pluckerChunk 104 32 32 13 136 0 16 cML_w22Longug097 rIL_w22Longug097 280 12 0 1487161 35996861 = (1487161, 35996861) := by decide +kernel
theorem w22Longug097 : pluckerUGFast 104 32 32 13 136 0 = (1487161, 35996861) := by
  apply pluckerUGFast_of_chunk cMF_w22Longug097 root_w22Longug097 cm_w22Longug097 rl_w22Longug097
  rw [show 32 + 136 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, w22Longug097_0]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, w22Longug097_1]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, w22Longug097_2]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, w22Longug097_3]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, w22Longug097_4]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, w22Longug097_5]
  exact w22Longug097_6


end Koala7039.Projection

end BundlePiece14

section BundlePiece15

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w22Longstats050 : triStatsFast 82 24 24 9 = (11360, 531560, 171005) := by decide +kernel

private theorem w22Longrank050_0 : triRankChunk 60 24 24 9 70 13 0 = 179054 := by decide +kernel
private theorem w22Longrank050_1 : triRankChunk 60 24 24 9 13 0 179054 = 201774 := by decide +kernel
theorem w22Longrank050 : triRankFastB 60 82 24 24 9 = 201774 := by
  apply triRankFastB_of_chunk
  rw [show 82 + 1 = 70 + 13 by decide, triRankChunk_add, Nat.zero_add, w22Longrank050_0]
  exact w22Longrank050_1

private def cML_w22Longug098 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_w22Longug098 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144]
private theorem cMF_w22Longug098 : cFastB 24 24 9 106 24 24 = 160 := by decide +kernel
private theorem root_w22Longug098 : Nat.sqrt 160 = 12 := by decide +kernel
private theorem cm_w22Longug098 : buildCMid 24 24 9 106 (nmin (82 + 1) 24) 0 = cML_w22Longug098 := by decide +kernel
private theorem rl_w22Longug098 : buildRInf 11 160 200 1 = rIL_w22Longug098 := by decide +kernel
private theorem w22Longug098_0 : pluckerChunk 82 24 24 9 106 11 12 cML_w22Longug098 rIL_w22Longug098 160 26 104 0 0 = (100781, 1413875) := by decide +kernel
private theorem w22Longug098_1 : pluckerChunk 82 24 24 9 106 11 12 cML_w22Longug098 rIL_w22Longug098 160 26 78 100781 1413875 = (274487, 6295193) := by decide +kernel
private theorem w22Longug098_2 : pluckerChunk 82 24 24 9 106 11 12 cML_w22Longug098 rIL_w22Longug098 160 26 52 274487 6295193 = (340183, 9726995) := by decide +kernel
private theorem w22Longug098_3 : pluckerChunk 82 24 24 9 106 11 12 cML_w22Longug098 rIL_w22Longug098 160 26 26 340183 9726995 = (341600, 9830278) := by decide +kernel
private theorem w22Longug098_4 : pluckerChunk 82 24 24 9 106 11 12 cML_w22Longug098 rIL_w22Longug098 160 26 0 341600 9830278 = (341600, 9830278) := by decide +kernel
theorem w22Longug098 : pluckerUGFast 82 24 24 9 106 11 = (341600, 9830278) := by
  apply pluckerUGFast_of_chunk cMF_w22Longug098 root_w22Longug098 cm_w22Longug098 rl_w22Longug098
  rw [show 24 + 106 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w22Longug098_0]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w22Longug098_1]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w22Longug098_2]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w22Longug098_3]
  exact w22Longug098_4

private def cML_w22Longug099 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_w22Longug099 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121, 132, 144, 156]
private theorem cMF_w22Longug099 : cFastB 24 24 9 106 24 24 = 160 := by decide +kernel
private theorem root_w22Longug099 : Nat.sqrt 160 = 12 := by decide +kernel
private theorem cm_w22Longug099 : buildCMid 24 24 9 106 (nmin (82 + 1) 24) 0 = cML_w22Longug099 := by decide +kernel
private theorem rl_w22Longug099 : buildRInf 0 160 200 1 = rIL_w22Longug099 := by decide +kernel
private theorem w22Longug099_0 : pluckerChunk 82 24 24 9 106 0 12 cML_w22Longug099 rIL_w22Longug099 160 26 104 0 0 = (119490, 349374) := by decide +kernel
private theorem w22Longug099_1 : pluckerChunk 82 24 24 9 106 0 12 cML_w22Longug099 rIL_w22Longug099 160 26 78 119490 349374 = (359411, 3390102) := by decide +kernel
private theorem w22Longug099_2 : pluckerChunk 82 24 24 9 106 0 12 cML_w22Longug099 rIL_w22Longug099 160 26 52 359411 3390102 = (496223, 8357350) := by decide +kernel
private theorem w22Longug099_3 : pluckerChunk 82 24 24 9 106 0 12 cML_w22Longug099 rIL_w22Longug099 160 26 26 496223 8357350 = (530661, 10372930) := by decide +kernel
private theorem w22Longug099_4 : pluckerChunk 82 24 24 9 106 0 12 cML_w22Longug099 rIL_w22Longug099 160 26 0 530661 10372930 = (530685, 10374846) := by decide +kernel
theorem w22Longug099 : pluckerUGFast 82 24 24 9 106 0 = (530685, 10374846) := by
  apply pluckerUGFast_of_chunk cMF_w22Longug099 root_w22Longug099 cm_w22Longug099 rl_w22Longug099
  rw [show 24 + 106 = 26 + 104 by decide, pluckerChunk_add, Nat.zero_add, w22Longug099_0]
  rw [show 104 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, w22Longug099_1]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, w22Longug099_2]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, w22Longug099_3]
  exact w22Longug099_4

theorem w22Longug100 : pluckerUGFast 71 22 22 9 93 0 = (348248, 5821264) := w21Longug106

theorem w22Longstats051 : triStatsFast 67 20 20 8 = (6786, 260052, 85626) := endProjstats074

theorem w22Longrank051 : triRankFastB 49 67 20 20 8 = 98324 := endProjrank074

private def cML_w22Longug101 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_w22Longug101 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106]
private theorem cMF_w22Longug101 : cFastB 20 20 8 87 20 20 = 117 := by decide +kernel
private theorem root_w22Longug101 : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_w22Longug101 : buildCMid 20 20 8 87 (nmin (67 + 1) 20) 0 = cML_w22Longug101 := by decide +kernel
private theorem rl_w22Longug101 : buildRInf 6 117 200 1 = rIL_w22Longug101 := by decide +kernel
private theorem w22Longug101_0 : pluckerChunk 67 20 20 8 87 6 10 cML_w22Longug101 rIL_w22Longug101 117 26 81 0 0 = (75935, 737284) := by decide +kernel
private theorem w22Longug101_1 : pluckerChunk 67 20 20 8 87 6 10 cML_w22Longug101 rIL_w22Longug101 117 26 55 75935 737284 = (169366, 3129713) := by decide +kernel
private theorem w22Longug101_2 : pluckerChunk 67 20 20 8 87 6 10 cML_w22Longug101 rIL_w22Longug101 117 26 29 169366 3129713 = (188362, 4024179) := by decide +kernel
private theorem w22Longug101_3 : pluckerChunk 67 20 20 8 87 6 10 cML_w22Longug101 rIL_w22Longug101 117 26 3 188362 4024179 = (188362, 4024179) := by decide +kernel
private theorem w22Longug101_4 : pluckerChunk 67 20 20 8 87 6 10 cML_w22Longug101 rIL_w22Longug101 117 3 0 188362 4024179 = (188362, 4024179) := by decide +kernel
theorem w22Longug101 : pluckerUGFast 67 20 20 8 87 6 = (188362, 4024179) := by
  apply pluckerUGFast_of_chunk cMF_w22Longug101 root_w22Longug101 cm_w22Longug101 rl_w22Longug101
  rw [show 20 + 87 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, w22Longug101_0]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, w22Longug101_1]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, w22Longug101_2]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, w22Longug101_3]
  exact w22Longug101_4

theorem w22Longug102 : pluckerUGFast 67 20 20 8 87 0 = (259884, 4156234) := w141ug017

theorem w22Longstats052 : triStatsFast 60 18 18 7 = (4992, 171400, 56384) := w141stats056

theorem w22Longrank052 : triRankFastB 44 60 18 18 7 = 65271 := w141rank056

private def cML_w22Longug103 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 75, 81, 86, 90, 93, 95]
private def rIL_w22Longug103 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87]
private theorem cMF_w22Longug103 : cFastB 18 18 7 78 18 18 = 96 := by decide +kernel
private theorem root_w22Longug103 : Nat.sqrt 96 = 9 := by decide +kernel
private theorem cm_w22Longug103 : buildCMid 18 18 7 78 (nmin (60 + 1) 18) 0 = cML_w22Longug103 := by decide +kernel
private theorem rl_w22Longug103 : buildRInf 5 96 200 1 = rIL_w22Longug103 := by decide +kernel
private theorem w22Longug103_0 : pluckerChunk 60 18 18 7 78 5 9 cML_w22Longug103 rIL_w22Longug103 96 26 70 0 0 = (60461, 558563) := by decide +kernel
private theorem w22Longug103_1 : pluckerChunk 60 18 18 7 78 5 9 cML_w22Longug103 rIL_w22Longug103 96 26 44 60461 558563 = (120339, 2104367) := by decide +kernel
private theorem w22Longug103_2 : pluckerChunk 60 18 18 7 78 5 9 cML_w22Longug103 rIL_w22Longug103 96 26 18 120339 2104367 = (126590, 2390656) := by decide +kernel
private theorem w22Longug103_3 : pluckerChunk 60 18 18 7 78 5 9 cML_w22Longug103 rIL_w22Longug103 96 18 0 126590 2390656 = (126590, 2390656) := by decide +kernel
theorem w22Longug103 : pluckerUGFast 60 18 18 7 78 5 = (126590, 2390656) := by
  apply pluckerUGFast_of_chunk cMF_w22Longug103 root_w22Longug103 cm_w22Longug103 rl_w22Longug103
  rw [show 18 + 78 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, w22Longug103_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, w22Longug103_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, w22Longug103_2]
  exact w22Longug103_3

theorem w22Longug104 : pluckerUGFast 60 18 18 7 78 0 = (171250, 2463168) := w141ug114


end Koala7039.Projection

end BundlePiece15

section BundlePiece16

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private def cML_w22Longug105 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_w22Longug105 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72]
private theorem cMF_w22Longug105 : cFastB 16 16 6 71 16 16 = 77 := by decide +kernel
private theorem root_w22Longug105 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_w22Longug105 : buildCMid 16 16 6 71 (nmin (55 + 1) 16) 0 = cML_w22Longug105 := by decide +kernel
private theorem rl_w22Longug105 : buildRInf 3 77 200 1 = rIL_w22Longug105 := by decide +kernel
private theorem w22Longug105_0 : pluckerChunk 55 16 16 6 71 3 8 cML_w22Longug105 rIL_w22Longug105 77 26 61 0 0 = (49623, 381074) := by decide +kernel
private theorem w22Longug105_1 : pluckerChunk 55 16 16 6 71 3 8 cML_w22Longug105 rIL_w22Longug105 77 26 35 49623 381074 = (91080, 1403719) := by decide +kernel
private theorem w22Longug105_2 : pluckerChunk 55 16 16 6 71 3 8 cML_w22Longug105 rIL_w22Longug105 77 26 9 91080 1403719 = (93744, 1520966) := by decide +kernel
private theorem w22Longug105_3 : pluckerChunk 55 16 16 6 71 3 8 cML_w22Longug105 rIL_w22Longug105 77 9 0 93744 1520966 = (93744, 1520966) := by decide +kernel
theorem w22Longug105 : pluckerUGFast 55 16 16 6 71 3 = (93744, 1520966) := by
  apply pluckerUGFast_of_chunk cMF_w22Longug105 root_w22Longug105 cm_w22Longug105 rl_w22Longug105
  rw [show 16 + 71 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, w22Longug105_0]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, w22Longug105_1]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, w22Longug105_2]
  exact w22Longug105_3

theorem w22Longstats053 : triStatsFast 52 15 15 5 = (3003, 88913, 27585) := endProjstats071

theorem w22Longrank053 : triRankFastB 38 52 15 15 5 = 34116 := endProjrank071

theorem w22Longug106 : pluckerUGFast 52 15 15 5 67 2 = (75912, 1116963) := endProjug138

theorem w22Longug107 : pluckerUGFast 52 15 15 5 67 0 = (88615, 1129891) := endProjug139

theorem w22Longstats054 : triStatsFast 44 12 12 4 = (1755, 43680, 12870) := w21Longstats059

theorem w22Longrank054 : triRankFastB 32 44 12 12 4 = 16900 := w21Longrank059

theorem w22Longug108 : pluckerUGFast 44 12 12 4 56 1 = (39623, 478790) := w21Longug119

theorem w22Longug109 : pluckerUGFast 44 12 12 4 56 0 = (43569, 481753) := w21Longug120

theorem w22Longstats055 : triStatsFast 44 11 11 3 = (1422, 35052, 9274) := w21Longstats061

theorem w22Longrank055 : triRankFastB 32 44 11 11 3 = 13900 := w21Longrank061

theorem w22Longug110 : pluckerUGFast 44 11 11 3 55 0 = (34796, 395750) := w21Longug122

theorem w22Longstats056 : triStatsFast 37 9 9 3 = (938, 19390, 5146) := w21Longstats062


end Koala7039.Projection

end BundlePiece16

section BundlePiece17

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem w22Longrank056 : triRankFastB 27 37 9 9 3 = 7820 := w21Longrank062

theorem w22Longug111 : pluckerUGFast 37 9 9 3 46 0 = (19358, 187447) := w21Longug123

theorem w22Longstats057 : triStatsFast 55 15 15 5 = (3201, 99605, 29460) := w21Longstats065

theorem w22Longrank057 : triRankFastB 40 55 15 15 5 = 38340 := w21Longrank065

theorem w22Longug112 : pluckerUGFast 55 15 15 5 70 6 = (69413, 1302718) := w21Longug128

theorem w22Longug113 : pluckerUGFast 55 15 15 5 70 0 = (99286, 1355110) := w21Longug129

theorem w22Longstats058 : triStatsFast 48 13 13 5 = (2295, 62280, 18650) := w21Longstats067

theorem w22Longrank058 : triRankFastB 35 48 13 13 5 = 24204 := w21Longrank067

theorem w22Longug114 : pluckerUGFast 48 13 13 5 61 4 = (46591, 724972) := w21Longug131

theorem w22Longug115 : pluckerUGFast 48 13 13 5 61 0 = (62239, 745707) := w21Longug132


end Koala7039.Projection

end BundlePiece17
