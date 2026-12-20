import ProximityPrize.SubmissionLower.EndProjectionRank7045PartBundle000
import ProximityPrize.SubmissionLower.ProjectionRule7039

section BundlePiece0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem tightEndstats001 : triStatsFast 122 35 35 12 = (32916, 2286232, 715806) := endProjstats027

theorem tightEndrank001 : triRankFastB 89 122 35 35 12 = 863329 := endProjrank027

private def cML_tightEndug001 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 246, 257, 267, 276, 284, 291, 297, 302, 306, 309, 311]
private def rIL_tightEndug001 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258, 277, 296]
private theorem cMF_tightEndug001 : cFastB 35 35 12 157 35 35 = 312 := by decide +kernel
private theorem root_tightEndug001 : Nat.sqrt 312 = 17 := by decide +kernel
private theorem cm_tightEndug001 : buildCMid 35 35 12 157 (nmin (122 + 1) 35) 0 = cML_tightEndug001 := by decide +kernel
private theorem rl_tightEndug001 : buildRInf 7 312 200 1 = rIL_tightEndug001 := by decide +kernel
private theorem tightEndug001_0 : pluckerChunk 122 35 35 12 157 7 17 cML_tightEndug001 rIL_tightEndug001 312 26 166 0 0 = (179592, 1767324) := by decide +kernel
private theorem tightEndug001_1 : pluckerChunk 122 35 35 12 157 7 17 cML_tightEndug001 rIL_tightEndug001 312 26 140 179592 1767324 = (851636, 13004620) := by decide +kernel
private theorem tightEndug001_2 : pluckerChunk 122 35 35 12 157 7 17 cML_tightEndug001 rIL_tightEndug001 312 26 114 851636 13004620 = (1381568, 33932072) := by decide +kernel
private theorem tightEndug001_3 : pluckerChunk 122 35 35 12 157 7 17 cML_tightEndug001 rIL_tightEndug001 312 26 88 1381568 33932072 = (1700588, 54681060) := by decide +kernel
private theorem tightEndug001_4 : pluckerChunk 122 35 35 12 157 7 17 cML_tightEndug001 rIL_tightEndug001 312 26 62 1700588 54681060 = (1811734, 64587056) := by decide +kernel
private theorem tightEndug001_5 : pluckerChunk 122 35 35 12 157 7 17 cML_tightEndug001 rIL_tightEndug001 312 26 36 1811734 64587056 = (1814654, 64910491) := by decide +kernel
private theorem tightEndug001_6 : pluckerChunk 122 35 35 12 157 7 17 cML_tightEndug001 rIL_tightEndug001 312 26 10 1814654 64910491 = (1814654, 64910491) := by decide +kernel
private theorem tightEndug001_7 : pluckerChunk 122 35 35 12 157 7 17 cML_tightEndug001 rIL_tightEndug001 312 10 0 1814654 64910491 = (1814654, 64910491) := by decide +kernel
theorem tightEndug001 : pluckerUGFast 122 35 35 12 157 7 = (1814654, 64910491) := by
  apply pluckerUGFast_of_chunk cMF_tightEndug001 root_tightEndug001 cm_tightEndug001 rl_tightEndug001
  rw [show 35 + 157 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, tightEndug001_0]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, tightEndug001_1]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, tightEndug001_2]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, tightEndug001_3]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, tightEndug001_4]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, tightEndug001_5]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, tightEndug001_6]
  exact tightEndug001_7

theorem tightEndug002 : pluckerUGFast 122 35 35 12 157 12 = (1611314, 63849041) := endProjug048

theorem tightEndstats002 : triStatsFast 88 25 25 9 = (13005, 650760, 202980) := by decide +kernel

private theorem tightEndrank002_0 : triRankChunk 64 25 25 9 70 19 0 = 186445 := by decide +kernel
private theorem tightEndrank002_1 : triRankChunk 64 25 25 9 19 0 186445 = 245505 := by decide +kernel
theorem tightEndrank002 : triRankFastB 64 88 25 25 9 = 245505 := by
  apply triRankFastB_of_chunk
  rw [show 88 + 1 = 70 + 19 by decide, triRankChunk_add, Nat.zero_add, tightEndrank002_0]
  exact tightEndrank002_1

private def cML_tightEndug003 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 134, 142, 149, 155, 160, 164, 167, 169]
private def rIL_tightEndug003 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152, 166]
private theorem cMF_tightEndug003 : cFastB 25 25 9 113 25 25 = 170 := by decide +kernel
private theorem root_tightEndug003 : Nat.sqrt 170 = 13 := by decide +kernel
private theorem cm_tightEndug003 : buildCMid 25 25 9 113 (nmin (88 + 1) 25) 0 = cML_tightEndug003 := by decide +kernel
private theorem rl_tightEndug003 : buildRInf 4 170 200 1 = rIL_tightEndug003 := by decide +kernel
private theorem tightEndug003_0 : pluckerChunk 88 25 25 9 113 4 13 cML_tightEndug003 rIL_tightEndug003 170 26 112 0 0 = (123420, 858860) := by decide +kernel
private theorem tightEndug003_1 : pluckerChunk 88 25 25 9 113 4 13 cML_tightEndug003 rIL_tightEndug003 170 26 86 123420 858860 = (373742, 5626546) := by decide +kernel
private theorem tightEndug003_2 : pluckerChunk 88 25 25 9 113 4 13 cML_tightEndug003 rIL_tightEndug003 170 26 60 373742 5626546 = (510242, 11622731) := by decide +kernel
private theorem tightEndug003_3 : pluckerChunk 88 25 25 9 113 4 13 cML_tightEndug003 rIL_tightEndug003 170 26 34 510242 11622731 = (539442, 13544631) := by decide +kernel
private theorem tightEndug003_4 : pluckerChunk 88 25 25 9 113 4 13 cML_tightEndug003 rIL_tightEndug003 170 26 8 539442 13544631 = (539442, 13544631) := by decide +kernel
private theorem tightEndug003_5 : pluckerChunk 88 25 25 9 113 4 13 cML_tightEndug003 rIL_tightEndug003 170 8 0 539442 13544631 = (539442, 13544631) := by decide +kernel
theorem tightEndug003 : pluckerUGFast 88 25 25 9 113 4 = (539442, 13544631) := by
  apply pluckerUGFast_of_chunk cMF_tightEndug003 root_tightEndug003 cm_tightEndug003 rl_tightEndug003
  rw [show 25 + 113 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, tightEndug003_0]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, tightEndug003_1]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, tightEndug003_2]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, tightEndug003_3]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, tightEndug003_4]
  exact tightEndug003_5

private def cML_tightEndug004 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 134, 142, 149, 155, 160, 164, 167, 169]
private def rIL_tightEndug004 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154]
private theorem cMF_tightEndug004 : cFastB 25 25 9 113 25 25 = 170 := by decide +kernel
private theorem root_tightEndug004 : Nat.sqrt 170 = 13 := by decide +kernel
private theorem cm_tightEndug004 : buildCMid 25 25 9 113 (nmin (88 + 1) 25) 0 = cML_tightEndug004 := by decide +kernel
private theorem rl_tightEndug004 : buildRInf 9 170 200 1 = rIL_tightEndug004 := by decide +kernel
private theorem tightEndug004_0 : pluckerChunk 88 25 25 9 113 9 13 cML_tightEndug004 rIL_tightEndug004 170 26 112 0 0 = (114945, 1374935) := by decide +kernel
private theorem tightEndug004_1 : pluckerChunk 88 25 25 9 113 9 13 cML_tightEndug004 rIL_tightEndug004 170 26 86 114945 1374935 = (336902, 7000387) := by decide +kernel
private theorem tightEndug004_2 : pluckerChunk 88 25 25 9 113 9 13 cML_tightEndug004 rIL_tightEndug004 170 26 60 336902 7000387 = (443970, 12388302) := by decide +kernel
private theorem tightEndug004_3 : pluckerChunk 88 25 25 9 113 9 13 cML_tightEndug004 rIL_tightEndug004 170 26 34 443970 12388302 = (455867, 13233994) := by decide +kernel
private theorem tightEndug004_4 : pluckerChunk 88 25 25 9 113 9 13 cML_tightEndug004 rIL_tightEndug004 170 26 8 455867 13233994 = (455867, 13233994) := by decide +kernel
private theorem tightEndug004_5 : pluckerChunk 88 25 25 9 113 9 13 cML_tightEndug004 rIL_tightEndug004 170 8 0 455867 13233994 = (455867, 13233994) := by decide +kernel
theorem tightEndug004 : pluckerUGFast 88 25 25 9 113 9 = (455867, 13233994) := by
  apply pluckerUGFast_of_chunk cMF_tightEndug004 root_tightEndug004 cm_tightEndug004 rl_tightEndug004
  rw [show 25 + 113 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, tightEndug004_0]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, tightEndug004_1]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, tightEndug004_2]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, tightEndug004_3]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, tightEndug004_4]
  exact tightEndug004_5

theorem tightEndstats003 : triStatsFast 70 19 19 7 = (6396, 253240, 75980) := endProjstats004

theorem tightEndrank003 : triRankFastB 51 70 19 19 7 = 97476 := endProjrank004

private def cML_tightEndug005 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 83, 89, 94, 98, 101, 103]
private def rIL_tightEndug005 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101]
private theorem cMF_tightEndug005 : cFastB 19 19 7 89 19 19 = 104 := by decide +kernel
private theorem root_tightEndug005 : Nat.sqrt 104 = 10 := by decide +kernel
private theorem cm_tightEndug005 : buildCMid 19 19 7 89 (nmin (70 + 1) 19) 0 = cML_tightEndug005 := by decide +kernel
private theorem rl_tightEndug005 : buildRInf 2 104 200 1 = rIL_tightEndug005 := by decide +kernel
private theorem tightEndug005_0 : pluckerChunk 70 19 19 7 89 2 10 cML_tightEndug005 rIL_tightEndug005 104 26 82 0 0 = (82071, 467829) := by decide +kernel
private theorem tightEndug005_1 : pluckerChunk 70 19 19 7 89 2 10 cML_tightEndug005 rIL_tightEndug005 104 26 56 82071 467829 = (187627, 2691242) := by decide +kernel
private theorem tightEndug005_2 : pluckerChunk 70 19 19 7 89 2 10 cML_tightEndug005 rIL_tightEndug005 104 26 30 187627 2691242 = (223460, 4282293) := by decide +kernel
private theorem tightEndug005_3 : pluckerChunk 70 19 19 7 89 2 10 cML_tightEndug005 rIL_tightEndug005 104 26 4 223460 4282293 = (223862, 4307991) := by decide +kernel
private theorem tightEndug005_4 : pluckerChunk 70 19 19 7 89 2 10 cML_tightEndug005 rIL_tightEndug005 104 4 0 223862 4307991 = (223862, 4307991) := by decide +kernel
theorem tightEndug005 : pluckerUGFast 70 19 19 7 89 2 = (223862, 4307991) := by
  apply pluckerUGFast_of_chunk cMF_tightEndug005 root_tightEndug005 cm_tightEndug005 rl_tightEndug005
  rw [show 19 + 89 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, tightEndug005_0]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, tightEndug005_1]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, tightEndug005_2]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, tightEndug005_3]
  exact tightEndug005_4

theorem tightEndug006 : pluckerUGFast 70 19 19 7 89 7 = (179952, 4191747) := endProjug008

theorem tightEndstats004 : triStatsFast 98 30 30 12 = (20748, 1166828, 394264) := by decide +kernel


end Koala7039.Projection

end BundlePiece0

section BundlePiece1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private theorem tightEndrank004_0 : triRankChunk 72 30 30 12 70 29 0 = 259895 := by decide +kernel
private theorem tightEndrank004_1 : triRankChunk 72 30 30 12 29 0 259895 = 440001 := by decide +kernel
theorem tightEndrank004 : triRankFastB 72 98 30 30 12 = 440001 := by
  apply triRankFastB_of_chunk
  rw [show 98 + 1 = 70 + 29 by decide, triRankChunk_add, Nat.zero_add, tightEndrank004_0]
  exact tightEndrank004_1

private def cML_tightEndug007 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 181, 192, 202, 211, 219, 226, 232, 237, 241, 244, 246]
private def rIL_tightEndug007 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237]
private theorem cMF_tightEndug007 : cFastB 30 30 12 128 30 30 = 247 := by decide +kernel
private theorem root_tightEndug007 : Nat.sqrt 247 = 15 := by decide +kernel
private theorem cm_tightEndug007 : buildCMid 30 30 12 128 (nmin (98 + 1) 30) 0 = cML_tightEndug007 := by decide +kernel
private theorem rl_tightEndug007 : buildRInf 14 247 200 1 = rIL_tightEndug007 := by decide +kernel
private theorem tightEndug007_0 : pluckerChunk 98 30 30 12 128 14 15 cML_tightEndug007 rIL_tightEndug007 247 26 132 0 0 = (125993, 2123267) := by decide +kernel
private theorem tightEndug007_1 : pluckerChunk 98 30 30 12 128 14 15 cML_tightEndug007 rIL_tightEndug007 247 26 106 125993 2123267 = (483314, 11663244) := by decide +kernel
private theorem tightEndug007_2 : pluckerChunk 98 30 30 12 128 14 15 cML_tightEndug007 rIL_tightEndug007 247 26 80 483314 11663244 = (683215, 21951275) := by decide +kernel
private theorem tightEndug007_3 : pluckerChunk 98 30 30 12 128 14 15 cML_tightEndug007 rIL_tightEndug007 247 26 54 683215 21951275 = (726095, 25115198) := by decide +kernel
private theorem tightEndug007_4 : pluckerChunk 98 30 30 12 128 14 15 cML_tightEndug007 rIL_tightEndug007 247 26 28 726095 25115198 = (726095, 25115198) := by decide +kernel
private theorem tightEndug007_5 : pluckerChunk 98 30 30 12 128 14 15 cML_tightEndug007 rIL_tightEndug007 247 26 2 726095 25115198 = (726095, 25115198) := by decide +kernel
private theorem tightEndug007_6 : pluckerChunk 98 30 30 12 128 14 15 cML_tightEndug007 rIL_tightEndug007 247 2 0 726095 25115198 = (726095, 25115198) := by decide +kernel
theorem tightEndug007 : pluckerUGFast 98 30 30 12 128 14 = (726095, 25115198) := by
  apply pluckerUGFast_of_chunk cMF_tightEndug007 root_tightEndug007 cm_tightEndug007 rl_tightEndug007
  rw [show 30 + 128 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, tightEndug007_0]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, tightEndug007_1]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, tightEndug007_2]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, tightEndug007_3]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, tightEndug007_4]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, tightEndug007_5]
  exact tightEndug007_6

private def cML_tightEndug008 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 181, 192, 202, 211, 219, 226, 232, 237, 241, 244, 246]
private def rIL_tightEndug008 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237]
private theorem cMF_tightEndug008 : cFastB 30 30 12 128 30 30 = 247 := by decide +kernel
private theorem root_tightEndug008 : Nat.sqrt 247 = 15 := by decide +kernel
private theorem cm_tightEndug008 : buildCMid 30 30 12 128 (nmin (98 + 1) 30) 0 = cML_tightEndug008 := by decide +kernel
private theorem rl_tightEndug008 : buildRInf 1 247 200 1 = rIL_tightEndug008 := by decide +kernel
private theorem tightEndug008_0 : pluckerChunk 98 30 30 12 128 1 15 cML_tightEndug008 rIL_tightEndug008 247 26 132 0 0 = (148470, 571080) := by decide +kernel
private theorem tightEndug008_1 : pluckerChunk 98 30 30 12 128 1 15 cML_tightEndug008 rIL_tightEndug008 247 26 106 148470 571080 = (609326, 5479013) := by decide +kernel
private theorem tightEndug008_2 : pluckerChunk 98 30 30 12 128 1 15 cML_tightEndug008 rIL_tightEndug008 247 26 80 609326 5479013 = (932488, 15976590) := by decide +kernel
private theorem tightEndug008_3 : pluckerChunk 98 30 30 12 128 1 15 cML_tightEndug008 rIL_tightEndug008 247 26 54 932488 15976590 = (1088824, 24920137) := by decide +kernel
private theorem tightEndug008_4 : pluckerChunk 98 30 30 12 128 1 15 cML_tightEndug008 rIL_tightEndug008 247 26 28 1088824 24920137 = (1110934, 26647515) := by decide +kernel
private theorem tightEndug008_5 : pluckerChunk 98 30 30 12 128 1 15 cML_tightEndug008 rIL_tightEndug008 247 26 2 1110934 26647515 = (1110934, 26647515) := by decide +kernel
private theorem tightEndug008_6 : pluckerChunk 98 30 30 12 128 1 15 cML_tightEndug008 rIL_tightEndug008 247 2 0 1110934 26647515 = (1110934, 26647515) := by decide +kernel
theorem tightEndug008 : pluckerUGFast 98 30 30 12 128 1 = (1110934, 26647515) := by
  apply pluckerUGFast_of_chunk cMF_tightEndug008 root_tightEndug008 cm_tightEndug008 rl_tightEndug008
  rw [show 30 + 128 = 26 + 132 by decide, pluckerChunk_add, Nat.zero_add, tightEndug008_0]
  rw [show 132 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, tightEndug008_1]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, tightEndug008_2]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, tightEndug008_3]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, tightEndug008_4]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, tightEndug008_5]
  exact tightEndug008_6

theorem tightEndstats005 : triStatsFast 56 17 17 7 = (4268, 136972, 45800) := endProjstats012

theorem tightEndrank005 : triRankFastB 41 56 17 17 7 = 51847 := endProjrank012

private def cML_tightEndug009 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_tightEndug009 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80]
private theorem cMF_tightEndug009 : cFastB 17 17 7 73 17 17 = 88 := by decide +kernel
private theorem root_tightEndug009 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_tightEndug009 : buildCMid 17 17 7 73 (nmin (56 + 1) 17) 0 = cML_tightEndug009 := by decide +kernel
private theorem rl_tightEndug009 : buildRInf 4 88 200 1 = rIL_tightEndug009 := by decide +kernel
private theorem tightEndug009_0 : pluckerChunk 56 17 17 7 73 4 9 cML_tightEndug009 rIL_tightEndug009 88 26 64 0 0 = (53826, 453448) := by decide +kernel
private theorem tightEndug009_1 : pluckerChunk 56 17 17 7 73 4 9 cML_tightEndug009 rIL_tightEndug009 88 26 38 53826 453448 = (101640, 1650410) := by decide +kernel
private theorem tightEndug009_2 : pluckerChunk 56 17 17 7 73 4 9 cML_tightEndug009 rIL_tightEndug009 88 26 12 101640 1650410 = (104814, 1791608) := by decide +kernel
private theorem tightEndug009_3 : pluckerChunk 56 17 17 7 73 4 9 cML_tightEndug009 rIL_tightEndug009 88 12 0 104814 1791608 = (104814, 1791608) := by decide +kernel
theorem tightEndug009 : pluckerUGFast 56 17 17 7 73 4 = (104814, 1791608) := by
  apply pluckerUGFast_of_chunk cMF_tightEndug009 root_tightEndug009 cm_tightEndug009 rl_tightEndug009
  rw [show 17 + 73 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, tightEndug009_0]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, tightEndug009_1]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, tightEndug009_2]
  exact tightEndug009_3

theorem tightEndug010 : pluckerUGFast 56 17 17 7 73 0 = (136925, 1836410) := endProjug023

theorem tightEndstats006 : triStatsFast 44 12 12 4 = (1755, 43680, 12870) := endProjstats013

theorem tightEndrank006 : triRankFastB 32 44 12 12 4 = 16900 := endProjrank013

private def cML_tightEndug011 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_tightEndug011 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39]
private theorem cMF_tightEndug011 : cFastB 12 12 4 56 12 12 = 45 := by decide +kernel
private theorem root_tightEndug011 : Nat.sqrt 45 = 6 := by decide +kernel
private theorem cm_tightEndug011 : buildCMid 12 12 4 56 (nmin (44 + 1) 12) 0 = cML_tightEndug011 := by decide +kernel
private theorem rl_tightEndug011 : buildRInf 1 45 200 1 = rIL_tightEndug011 := by decide +kernel
private theorem tightEndug011_0 : pluckerChunk 44 12 12 4 56 1 6 cML_tightEndug011 rIL_tightEndug011 45 26 42 0 0 = (26788, 178097) := by decide +kernel
private theorem tightEndug011_1 : pluckerChunk 44 12 12 4 56 1 6 cML_tightEndug011 rIL_tightEndug011 45 26 16 26788 178097 = (39617, 478533) := by decide +kernel
private theorem tightEndug011_2 : pluckerChunk 44 12 12 4 56 1 6 cML_tightEndug011 rIL_tightEndug011 45 16 0 39617 478533 = (39623, 478790) := by decide +kernel
theorem tightEndug011 : pluckerUGFast 44 12 12 4 56 1 = (39623, 478790) := by
  apply pluckerUGFast_of_chunk cMF_tightEndug011 root_tightEndug011 cm_tightEndug011 rl_tightEndug011
  rw [show 12 + 56 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, tightEndug011_0]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, tightEndug011_1]
  exact tightEndug011_2

theorem tightEndug012 : pluckerUGFast 44 12 12 4 56 0 = (43569, 481753) := endProjug024


end Koala7039.Projection

end BundlePiece1
