import ProximityPrize.SubmissionLower.ProjectionRule7039
import ProximityPrize.SubmissionLower.W141ProjectionRank7045PartBundle000

section BundlePiece0

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem endProjstats001 : triStatsFast 132 36 36 15 = (40480, 3025176, 932392) := by decide +kernel

private theorem endProjrank001_0 : triRankChunk 96 36 36 15 70 63 0 = 250284 := by decide +kernel
private theorem endProjrank001_1 : triRankChunk 96 36 36 15 63 0 250284 = 1148152 := by decide +kernel
theorem endProjrank001 : triRankFastB 96 132 36 36 15 = 1148152 := by
  apply triRankFastB_of_chunk
  rw [show 132 + 1 = 70 + 63 by decide, triRankChunk_add, Nat.zero_add, endProjrank001_0]
  exact endProjrank001_1

private def cML_endProjug001 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 247, 261, 274, 286, 297, 307, 316, 324, 331, 337, 342, 346, 349, 351]
private def rIL_endProjug001 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331]
private theorem cMF_endProjug001 : cFastB 36 36 15 168 36 36 = 352 := by decide +kernel
private theorem root_endProjug001 : Nat.sqrt 352 = 18 := by decide +kernel
private theorem cm_endProjug001 : buildCMid 36 36 15 168 (nmin (132 + 1) 36) 0 = cML_endProjug001 := by decide +kernel
private theorem rl_endProjug001 : buildRInf 21 352 200 1 = rIL_endProjug001 := by decide +kernel
private theorem endProjug001_0 : pluckerChunk 132 36 36 15 168 21 18 cML_endProjug001 rIL_endProjug001 352 26 178 0 0 = (172676, 4116916) := by decide +kernel
private theorem endProjug001_1 : pluckerChunk 132 36 36 15 168 21 18 cML_endProjug001 rIL_endProjug001 352 26 152 172676 4116916 = (875662, 25677118) := by decide +kernel
private theorem endProjug001_2 : pluckerChunk 132 36 36 15 168 21 18 cML_endProjug001 rIL_endProjug001 352 26 126 875662 25677118 = (1428786, 55503200) := by decide +kernel
private theorem endProjug001_3 : pluckerChunk 132 36 36 15 168 21 18 cML_endProjug001 rIL_endProjug001 352 26 100 1428786 55503200 = (1743958, 80540498) := by decide +kernel
private theorem endProjug001_4 : pluckerChunk 132 36 36 15 168 21 18 cML_endProjug001 rIL_endProjug001 352 26 74 1743958 80540498 = (1829323, 89324321) := by decide +kernel
private theorem endProjug001_5 : pluckerChunk 132 36 36 15 168 21 18 cML_endProjug001 rIL_endProjug001 352 26 48 1829323 89324321 = (1829417, 89336347) := by decide +kernel
private theorem endProjug001_6 : pluckerChunk 132 36 36 15 168 21 18 cML_endProjug001 rIL_endProjug001 352 26 22 1829417 89336347 = (1829417, 89336347) := by decide +kernel
private theorem endProjug001_7 : pluckerChunk 132 36 36 15 168 21 18 cML_endProjug001 rIL_endProjug001 352 22 0 1829417 89336347 = (1829417, 89336347) := by decide +kernel
theorem endProjug001 : pluckerUGFast 132 36 36 15 168 21 = (1829417, 89336347) := by
  apply pluckerUGFast_of_chunk cMF_endProjug001 root_endProjug001 cm_endProjug001 rl_endProjug001
  rw [show 36 + 168 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, endProjug001_0]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, endProjug001_1]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, endProjug001_2]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, endProjug001_3]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, endProjug001_4]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, endProjug001_5]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, endProjug001_6]
  exact endProjug001_7

private def cML_endProjug002 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 247, 261, 274, 286, 297, 307, 316, 324, 331, 337, 342, 346, 349, 351]
private def rIL_endProjug002 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342]
private theorem cMF_endProjug002 : cFastB 36 36 15 168 36 36 = 352 := by decide +kernel
private theorem root_endProjug002 : Nat.sqrt 352 = 18 := by decide +kernel
private theorem cm_endProjug002 : buildCMid 36 36 15 168 (nmin (132 + 1) 36) 0 = cML_endProjug002 := by decide +kernel
private theorem rl_endProjug002 : buildRInf 15 352 200 1 = rIL_endProjug002 := by decide +kernel
private theorem endProjug002_0 : pluckerChunk 132 36 36 15 168 15 18 cML_endProjug002 rIL_endProjug002 352 26 178 0 0 = (183050, 3265660) := by decide +kernel
private theorem endProjug002_1 : pluckerChunk 132 36 36 15 168 15 18 cML_endProjug002 rIL_endProjug002 352 26 152 183050 3265660 = (936348, 21803333) := by decide +kernel
private theorem endProjug002_2 : pluckerChunk 132 36 36 15 168 15 18 cML_endProjug002 rIL_endProjug002 352 26 126 936348 21803333 = (1545554, 50949307) := by decide +kernel
private theorem endProjug002_3 : pluckerChunk 132 36 36 15 168 15 18 cML_endProjug002 rIL_endProjug002 352 26 100 1545554 50949307 = (1916808, 78222761) := by decide +kernel
private theorem endProjug002_4 : pluckerChunk 132 36 36 15 168 15 18 cML_endProjug002 rIL_endProjug002 352 26 74 1916808 78222761 = (2051895, 91438309) := by decide +kernel
private theorem endProjug002_5 : pluckerChunk 132 36 36 15 168 15 18 cML_endProjug002 rIL_endProjug002 352 26 48 2051895 91438309 = (2055384, 91857180) := by decide +kernel
private theorem endProjug002_6 : pluckerChunk 132 36 36 15 168 15 18 cML_endProjug002 rIL_endProjug002 352 26 22 2055384 91857180 = (2055384, 91857180) := by decide +kernel
private theorem endProjug002_7 : pluckerChunk 132 36 36 15 168 15 18 cML_endProjug002 rIL_endProjug002 352 22 0 2055384 91857180 = (2055384, 91857180) := by decide +kernel
theorem endProjug002 : pluckerUGFast 132 36 36 15 168 15 = (2055384, 91857180) := by
  apply pluckerUGFast_of_chunk cMF_endProjug002 root_endProjug002 cm_endProjug002 rl_endProjug002
  rw [show 36 + 168 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, endProjug002_0]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, endProjug002_1]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, endProjug002_2]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, endProjug002_3]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, endProjug002_4]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, endProjug002_5]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, endProjug002_6]
  exact endProjug002_7

theorem endProjstats002 : triStatsFast 107 31 31 11 = (23310, 1421616, 450812) := by decide +kernel

private theorem endProjrank002_0 : triRankChunk 78 31 31 11 70 38 0 = 235415 := by decide +kernel
private theorem endProjrank002_1 : triRankChunk 78 31 31 11 38 0 235415 = 534959 := by decide +kernel
theorem endProjrank002 : triRankFastB 78 107 31 31 11 = 534959 := by
  apply triRankFastB_of_chunk
  rw [show 107 + 1 = 70 + 38 by decide, triRankChunk_add, Nat.zero_add, endProjrank002_0]
  exact endProjrank002_1

private def cML_endProjug003 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_endProjug003 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240]
private theorem cMF_endProjug003 : cFastB 31 31 11 138 31 31 = 252 := by decide +kernel
private theorem root_endProjug003 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_endProjug003 : buildCMid 31 31 11 138 (nmin (107 + 1) 31) 0 = cML_endProjug003 := by decide +kernel
private theorem rl_endProjug003 : buildRInf 7 252 200 1 = rIL_endProjug003 := by decide +kernel
private theorem endProjug003_0 : pluckerChunk 107 31 31 11 138 7 15 cML_endProjug003 rIL_endProjug003 252 26 143 0 0 = (153381, 1511722) := by decide +kernel
private theorem endProjug003_1 : pluckerChunk 107 31 31 11 138 7 15 cML_endProjug003 rIL_endProjug003 252 26 117 153381 1511722 = (622189, 10298167) := by decide +kernel
private theorem endProjug003_2 : pluckerChunk 107 31 31 11 138 7 15 cML_endProjug003 rIL_endProjug003 252 26 91 622189 10298167 = (939571, 23977521) := by decide +kernel
private theorem endProjug003_3 : pluckerChunk 107 31 31 11 138 7 15 cML_endProjug003 rIL_endProjug003 252 26 65 939571 23977521 = (1086617, 33975229) := by decide +kernel
private theorem endProjug003_4 : pluckerChunk 107 31 31 11 138 7 15 cML_endProjug003 rIL_endProjug003 252 26 39 1086617 33975229 = (1101420, 35295483) := by decide +kernel
private theorem endProjug003_5 : pluckerChunk 107 31 31 11 138 7 15 cML_endProjug003 rIL_endProjug003 252 26 13 1101420 35295483 = (1101420, 35295483) := by decide +kernel
private theorem endProjug003_6 : pluckerChunk 107 31 31 11 138 7 15 cML_endProjug003 rIL_endProjug003 252 13 0 1101420 35295483 = (1101420, 35295483) := by decide +kernel
theorem endProjug003 : pluckerUGFast 107 31 31 11 138 7 = (1101420, 35295483) := by
  apply pluckerUGFast_of_chunk cMF_endProjug003 root_endProjug003 cm_endProjug003 rl_endProjug003
  rw [show 31 + 138 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, endProjug003_0]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, endProjug003_1]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, endProjug003_2]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, endProjug003_3]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, endProjug003_4]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, endProjug003_5]
  exact endProjug003_6

private def cML_endProjug004 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_endProjug004 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243]
private theorem cMF_endProjug004 : cFastB 31 31 11 138 31 31 = 252 := by decide +kernel
private theorem root_endProjug004 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_endProjug004 : buildCMid 31 31 11 138 (nmin (107 + 1) 31) 0 = cML_endProjug004 := by decide +kernel
private theorem rl_endProjug004 : buildRInf 11 252 200 1 = rIL_endProjug004 := by decide +kernel
private theorem endProjug004_0 : pluckerChunk 107 31 31 11 138 11 15 cML_endProjug004 rIL_endProjug004 252 26 143 0 0 = (146477, 2029802) := by decide +kernel
private theorem endProjug004_1 : pluckerChunk 107 31 31 11 138 11 15 cML_endProjug004 rIL_endProjug004 252 26 117 146477 2029802 = (585821, 12266695) := by decide +kernel
private theorem endProjug004_2 : pluckerChunk 107 31 31 11 138 11 15 cML_endProjug004 rIL_endProjug004 252 26 91 585821 12266695 = (870651, 25951353) := by decide +kernel
private theorem endProjug004_3 : pluckerChunk 107 31 31 11 138 11 15 cML_endProjug004 rIL_endProjug004 252 26 65 870651 25951353 = (985385, 34280888) := by decide +kernel
private theorem endProjug004_4 : pluckerChunk 107 31 31 11 138 11 15 cML_endProjug004 rIL_endProjug004 252 26 39 985385 34280888 = (990299, 34742495) := by decide +kernel
private theorem endProjug004_5 : pluckerChunk 107 31 31 11 138 11 15 cML_endProjug004 rIL_endProjug004 252 26 13 990299 34742495 = (990299, 34742495) := by decide +kernel
private theorem endProjug004_6 : pluckerChunk 107 31 31 11 138 11 15 cML_endProjug004 rIL_endProjug004 252 13 0 990299 34742495 = (990299, 34742495) := by decide +kernel
theorem endProjug004 : pluckerUGFast 107 31 31 11 138 11 = (990299, 34742495) := by
  apply pluckerUGFast_of_chunk cMF_endProjug004 root_endProjug004 cm_endProjug004 rl_endProjug004
  rw [show 31 + 138 = 26 + 143 by decide, pluckerChunk_add, Nat.zero_add, endProjug004_0]
  rw [show 143 = 26 + 117 by decide, pluckerChunk_add, Nat.zero_add, endProjug004_1]
  rw [show 117 = 26 + 91 by decide, pluckerChunk_add, Nat.zero_add, endProjug004_2]
  rw [show 91 = 26 + 65 by decide, pluckerChunk_add, Nat.zero_add, endProjug004_3]
  rw [show 65 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, endProjug004_4]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, endProjug004_5]
  exact endProjug004_6

theorem endProjstats003 : triStatsFast 78 22 22 8 = (9180, 406800, 126120) := by decide +kernel

private theorem endProjrank003_0 : triRankChunk 57 22 22 8 70 9 0 = 147330 := by decide +kernel
private theorem endProjrank003_1 : triRankChunk 57 22 22 8 9 0 147330 = 155745 := by decide +kernel
theorem endProjrank003 : triRankFastB 57 78 22 22 8 = 155745 := by
  apply triRankFastB_of_chunk
  rw [show 78 + 1 = 70 + 9 by decide, triRankChunk_add, Nat.zero_add, endProjrank003_0]
  exact endProjrank003_1

private def cML_endProjug005 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 107, 114, 120, 125, 129, 132, 134]
private def rIL_endProjug005 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126]
private theorem cMF_endProjug005 : cFastB 22 22 8 100 22 22 = 135 := by decide +kernel
private theorem root_endProjug005 : Nat.sqrt 135 = 11 := by decide +kernel
private theorem cm_endProjug005 : buildCMid 22 22 8 100 (nmin (78 + 1) 22) 0 = cML_endProjug005 := by decide +kernel
private theorem rl_endProjug005 : buildRInf 3 135 200 1 = rIL_endProjug005 := by decide +kernel
private theorem endProjug005_0 : pluckerChunk 78 22 22 8 100 3 11 cML_endProjug005 rIL_endProjug005 135 26 96 0 0 = (102578, 639573) := by decide +kernel
private theorem endProjug005_1 : pluckerChunk 78 22 22 8 100 3 11 cML_endProjug005 rIL_endProjug005 135 26 70 102578 639573 = (266963, 3938729) := by decide +kernel
private theorem endProjug005_2 : pluckerChunk 78 22 22 8 100 3 11 cML_endProjug005 rIL_endProjug005 135 26 44 266963 3938729 = (340457, 7208068) := by decide +kernel
private theorem endProjug005_3 : pluckerChunk 78 22 22 8 100 3 11 cML_endProjug005 rIL_endProjug005 135 26 18 340457 7208068 = (346078, 7570185) := by decide +kernel
private theorem endProjug005_4 : pluckerChunk 78 22 22 8 100 3 11 cML_endProjug005 rIL_endProjug005 135 18 0 346078 7570185 = (346078, 7570185) := by decide +kernel
theorem endProjug005 : pluckerUGFast 78 22 22 8 100 3 = (346078, 7570185) := by
  apply pluckerUGFast_of_chunk cMF_endProjug005 root_endProjug005 cm_endProjug005 rl_endProjug005
  rw [show 22 + 100 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, endProjug005_0]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, endProjug005_1]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, endProjug005_2]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, endProjug005_3]
  exact endProjug005_4

private def cML_endProjug006 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 107, 114, 120, 125, 129, 132, 134]
private def rIL_endProjug006 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132]
private theorem cMF_endProjug006 : cFastB 22 22 8 100 22 22 = 135 := by decide +kernel
private theorem root_endProjug006 : Nat.sqrt 135 = 11 := by decide +kernel
private theorem cm_endProjug006 : buildCMid 22 22 8 100 (nmin (78 + 1) 22) 0 = cML_endProjug006 := by decide +kernel
private theorem rl_endProjug006 : buildRInf 8 135 200 1 = rIL_endProjug006 := by decide +kernel
private theorem endProjug006_0 : pluckerChunk 78 22 22 8 100 8 11 cML_endProjug006 rIL_endProjug006 135 26 96 0 0 = (94329, 1071935) := by decide +kernel
private theorem endProjug006_1 : pluckerChunk 78 22 22 8 100 8 11 cML_endProjug006 rIL_endProjug006 135 26 70 94329 1071935 = (235105, 4825272) := by decide +kernel
private theorem endProjug006_2 : pluckerChunk 78 22 22 8 100 8 11 cML_endProjug006 rIL_endProjug006 135 26 44 235105 4825272 = (284878, 7336351) := by decide +kernel
private theorem endProjug006_3 : pluckerChunk 78 22 22 8 100 8 11 cML_endProjug006 rIL_endProjug006 135 26 18 284878 7336351 = (285455, 7377372) := by decide +kernel
private theorem endProjug006_4 : pluckerChunk 78 22 22 8 100 8 11 cML_endProjug006 rIL_endProjug006 135 18 0 285455 7377372 = (285455, 7377372) := by decide +kernel
theorem endProjug006 : pluckerUGFast 78 22 22 8 100 8 = (285455, 7377372) := by
  apply pluckerUGFast_of_chunk cMF_endProjug006 root_endProjug006 cm_endProjug006 rl_endProjug006
  rw [show 22 + 100 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, endProjug006_0]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, endProjug006_1]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, endProjug006_2]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, endProjug006_3]
  exact endProjug006_4

theorem endProjstats004 : triStatsFast 70 19 19 7 = (6396, 253240, 75980) := by decide +kernel


end Koala7039.Projection

end BundlePiece0

section BundlePiece1

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private theorem endProjrank004_0 : triRankChunk 51 19 19 7 70 1 0 = 97425 := by decide +kernel
private theorem endProjrank004_1 : triRankChunk 51 19 19 7 1 0 97425 = 97476 := by decide +kernel
theorem endProjrank004 : triRankFastB 51 70 19 19 7 = 97476 := by
  apply triRankFastB_of_chunk
  rw [show 70 + 1 = 70 + 1 by decide, triRankChunk_add, Nat.zero_add, endProjrank004_0]
  exact endProjrank004_1

private def cML_endProjug007 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 83, 89, 94, 98, 101, 103]
private def rIL_endProjug007 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97]
private theorem cMF_endProjug007 : cFastB 19 19 7 89 19 19 = 104 := by decide +kernel
private theorem root_endProjug007 : Nat.sqrt 104 = 10 := by decide +kernel
private theorem cm_endProjug007 : buildCMid 19 19 7 89 (nmin (70 + 1) 19) 0 = cML_endProjug007 := by decide +kernel
private theorem rl_endProjug007 : buildRInf 1 104 200 1 = rIL_endProjug007 := by decide +kernel
private theorem endProjug007_0 : pluckerChunk 70 19 19 7 89 1 10 cML_endProjug007 rIL_endProjug007 104 26 82 0 0 = (83743, 381177) := by decide +kernel
private theorem endProjug007_1 : pluckerChunk 70 19 19 7 89 1 10 cML_endProjug007 rIL_endProjug007 104 26 56 83743 381177 = (194770, 2502304) := by decide +kernel
private theorem endProjug007_2 : pluckerChunk 70 19 19 7 89 1 10 cML_endProjug007 rIL_endProjug007 104 26 30 194770 2502304 = (236004, 4263018) := by decide +kernel
private theorem endProjug007_3 : pluckerChunk 70 19 19 7 89 1 10 cML_endProjug007 rIL_endProjug007 104 26 4 236004 4263018 = (237016, 4325654) := by decide +kernel
private theorem endProjug007_4 : pluckerChunk 70 19 19 7 89 1 10 cML_endProjug007 rIL_endProjug007 104 4 0 237016 4325654 = (237016, 4325654) := by decide +kernel
theorem endProjug007 : pluckerUGFast 70 19 19 7 89 1 = (237016, 4325654) := by
  apply pluckerUGFast_of_chunk cMF_endProjug007 root_endProjug007 cm_endProjug007 rl_endProjug007
  rw [show 19 + 89 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, endProjug007_0]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, endProjug007_1]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, endProjug007_2]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, endProjug007_3]
  exact endProjug007_4

private def cML_endProjug008 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 83, 89, 94, 98, 101, 103]
private def rIL_endProjug008 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98]
private theorem cMF_endProjug008 : cFastB 19 19 7 89 19 19 = 104 := by decide +kernel
private theorem root_endProjug008 : Nat.sqrt 104 = 10 := by decide +kernel
private theorem cm_endProjug008 : buildCMid 19 19 7 89 (nmin (70 + 1) 19) 0 = cML_endProjug008 := by decide +kernel
private theorem rl_endProjug008 : buildRInf 7 104 200 1 = rIL_endProjug008 := by decide +kernel
private theorem endProjug008_0 : pluckerChunk 70 19 19 7 89 7 10 cML_endProjug008 rIL_endProjug008 104 26 82 0 0 = (74252, 823838) := by decide +kernel
private theorem endProjug008_1 : pluckerChunk 70 19 19 7 89 7 10 cML_endProjug008 rIL_endProjug008 104 26 56 74252 823838 = (160754, 3238484) := by decide +kernel
private theorem endProjug008_2 : pluckerChunk 70 19 19 7 89 7 10 cML_endProjug008 rIL_endProjug008 104 26 30 160754 3238484 = (179952, 4191747) := by decide +kernel
private theorem endProjug008_3 : pluckerChunk 70 19 19 7 89 7 10 cML_endProjug008 rIL_endProjug008 104 26 4 179952 4191747 = (179952, 4191747) := by decide +kernel
private theorem endProjug008_4 : pluckerChunk 70 19 19 7 89 7 10 cML_endProjug008 rIL_endProjug008 104 4 0 179952 4191747 = (179952, 4191747) := by decide +kernel
theorem endProjug008 : pluckerUGFast 70 19 19 7 89 7 = (179952, 4191747) := by
  apply pluckerUGFast_of_chunk cMF_endProjug008 root_endProjug008 cm_endProjug008 rl_endProjug008
  rw [show 19 + 89 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, endProjug008_0]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, endProjug008_1]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, endProjug008_2]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, endProjug008_3]
  exact endProjug008_4

theorem endProjstats005 : triStatsFast 62 17 17 5 = (4251, 149188, 43534) := by decide +kernel

private theorem endProjrank005_0 : triRankChunk 45 17 17 5 63 0 0 = 57030 := by decide +kernel
theorem endProjrank005 : triRankFastB 45 62 17 17 5 = 57030 := by
  apply triRankFastB_of_chunk
  exact endProjrank005_0

private def cML_endProjug009 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 57, 63, 68, 72, 75, 77]
private def rIL_endProjug009 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem cMF_endProjug009 : cFastB 17 17 5 79 17 17 = 78 := by decide +kernel
private theorem root_endProjug009 : Nat.sqrt 78 = 8 := by decide +kernel
private theorem cm_endProjug009 : buildCMid 17 17 5 79 (nmin (62 + 1) 17) 0 = cML_endProjug009 := by decide +kernel
private theorem rl_endProjug009 : buildRInf 1 78 200 1 = rIL_endProjug009 := by decide +kernel
private theorem endProjug009_0 : pluckerChunk 62 17 17 5 79 1 8 cML_endProjug009 rIL_endProjug009 78 26 70 0 0 = (60605, 315460) := by decide +kernel
private theorem endProjug009_1 : pluckerChunk 62 17 17 5 79 1 8 cML_endProjug009 rIL_endProjug009 78 26 44 60605 315460 = (124238, 1675045) := by decide +kernel
private theorem endProjug009_2 : pluckerChunk 62 17 17 5 79 1 8 cML_endProjug009 rIL_endProjug009 78 26 18 124238 1675045 = (137989, 2264310) := by decide +kernel
private theorem endProjug009_3 : pluckerChunk 62 17 17 5 79 1 8 cML_endProjug009 rIL_endProjug009 78 18 0 137989 2264310 = (137989, 2264310) := by decide +kernel
theorem endProjug009 : pluckerUGFast 62 17 17 5 79 1 = (137989, 2264310) := by
  apply pluckerUGFast_of_chunk cMF_endProjug009 root_endProjug009 cm_endProjug009 rl_endProjug009
  rw [show 17 + 79 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, endProjug009_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, endProjug009_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, endProjug009_2]
  exact endProjug009_3

private def cML_endProjug010 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 57, 63, 68, 72, 75, 77]
private def rIL_endProjug010 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76]
private theorem cMF_endProjug010 : cFastB 17 17 5 79 17 17 = 78 := by decide +kernel
private theorem root_endProjug010 : Nat.sqrt 78 = 8 := by decide +kernel
private theorem cm_endProjug010 : buildCMid 17 17 5 79 (nmin (62 + 1) 17) 0 = cML_endProjug010 := by decide +kernel
private theorem rl_endProjug010 : buildRInf 5 78 200 1 = rIL_endProjug010 := by decide +kernel
private theorem endProjug010_0 : pluckerChunk 62 17 17 5 79 5 8 cML_endProjug010 rIL_endProjug010 78 26 70 0 0 = (54939, 538805) := by decide +kernel
private theorem endProjug010_1 : pluckerChunk 62 17 17 5 79 5 8 cML_endProjug010 rIL_endProjug010 78 26 44 54939 538805 = (105769, 1930624) := by decide +kernel
private theorem endProjug010_2 : pluckerChunk 62 17 17 5 79 5 8 cML_endProjug010 rIL_endProjug010 78 26 18 105769 1930624 = (111721, 2213637) := by decide +kernel
private theorem endProjug010_3 : pluckerChunk 62 17 17 5 79 5 8 cML_endProjug010 rIL_endProjug010 78 18 0 111721 2213637 = (111721, 2213637) := by decide +kernel
theorem endProjug010 : pluckerUGFast 62 17 17 5 79 5 = (111721, 2213637) := by
  apply pluckerUGFast_of_chunk cMF_endProjug010 root_endProjug010 cm_endProjug010 rl_endProjug010
  rw [show 17 + 79 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, endProjug010_0]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, endProjug010_1]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, endProjug010_2]
  exact endProjug010_3

theorem endProjstats006 : triStatsFast 100 31 31 13 = (22743, 1307257, 449141) := w141stats004

theorem endProjrank006 : triRankFastB 73 100 31 31 13 = 483585 := w141rank004

private def cML_endProjug011 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_endProjug011 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240, 258]
private theorem cMF_endProjug011 : cFastB 31 31 13 131 31 31 = 266 := by decide +kernel
private theorem root_endProjug011 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_endProjug011 : buildCMid 31 31 13 131 (nmin (100 + 1) 31) 0 = cML_endProjug011 := by decide +kernel
private theorem rl_endProjug011 : buildRInf 7 266 200 1 = rIL_endProjug011 := by decide +kernel
private theorem endProjug011_0 : pluckerChunk 100 31 31 13 131 7 16 cML_endProjug011 rIL_endProjug011 266 26 136 0 0 = (141554, 1394028) := by decide +kernel
private theorem endProjug011_1 : pluckerChunk 100 31 31 13 131 7 16 cML_endProjug011 rIL_endProjug011 266 26 110 141554 1394028 = (590470, 9613245) := by decide +kernel
private theorem endProjug011_2 : pluckerChunk 100 31 31 13 131 7 16 cML_endProjug011 rIL_endProjug011 266 26 84 590470 9613245 = (880214, 21911154) := by decide +kernel
private theorem endProjug011_3 : pluckerChunk 100 31 31 13 131 7 16 cML_endProjug011 rIL_endProjug011 266 26 58 880214 21911154 = (991052, 29297429) := by decide +kernel
private theorem endProjug011_4 : pluckerChunk 100 31 31 13 131 7 16 cML_endProjug011 rIL_endProjug011 266 26 32 991052 29297429 = (995340, 29672670) := by decide +kernel
private theorem endProjug011_5 : pluckerChunk 100 31 31 13 131 7 16 cML_endProjug011 rIL_endProjug011 266 26 6 995340 29672670 = (995340, 29672670) := by decide +kernel
private theorem endProjug011_6 : pluckerChunk 100 31 31 13 131 7 16 cML_endProjug011 rIL_endProjug011 266 6 0 995340 29672670 = (995340, 29672670) := by decide +kernel
theorem endProjug011 : pluckerUGFast 100 31 31 13 131 7 = (995340, 29672670) := by
  apply pluckerUGFast_of_chunk cMF_endProjug011 root_endProjug011 cm_endProjug011 rl_endProjug011
  rw [show 31 + 131 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, endProjug011_0]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, endProjug011_1]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, endProjug011_2]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, endProjug011_3]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, endProjug011_4]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, endProjug011_5]
  exact endProjug011_6

theorem endProjug012 : pluckerUGFast 100 31 31 13 131 1 = (1246234, 30319254) := w141ug008

theorem endProjstats007 : triStatsFast 64 19 19 8 = (5994, 219276, 72252) := w141stats005

theorem endProjrank007 : triRankFastB 47 64 19 19 8 = 83879 := w141rank005


end Koala7039.Projection

end BundlePiece1

section BundlePiece2

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private def cML_endProjug013 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 80, 87, 93, 98, 102, 105, 107]
private def rIL_endProjug013 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101]
private theorem cMF_endProjug013 : cFastB 19 19 8 83 19 19 = 108 := by decide +kernel
private theorem root_endProjug013 : Nat.sqrt 108 = 10 := by decide +kernel
private theorem cm_endProjug013 : buildCMid 19 19 8 83 (nmin (64 + 1) 19) 0 = cML_endProjug013 := by decide +kernel
private theorem rl_endProjug013 : buildRInf 2 108 200 1 = rIL_endProjug013 := by decide +kernel
private theorem endProjug013_0 : pluckerChunk 64 19 19 8 83 2 10 cML_endProjug013 rIL_endProjug013 108 26 76 0 0 = (75291, 421759) := by decide +kernel
private theorem endProjug013_1 : pluckerChunk 64 19 19 8 83 2 10 cML_endProjug013 rIL_endProjug013 108 26 50 75291 421759 = (168717, 2343129) := by decide +kernel
private theorem endProjug013_2 : pluckerChunk 64 19 19 8 83 2 10 cML_endProjug013 rIL_endProjug013 108 26 24 168717 2343129 = (191962, 3331926) := by decide +kernel
private theorem endProjug013_3 : pluckerChunk 64 19 19 8 83 2 10 cML_endProjug013 rIL_endProjug013 108 24 0 191962 3331926 = (191962, 3331926) := by decide +kernel
theorem endProjug013 : pluckerUGFast 64 19 19 8 83 2 = (191962, 3331926) := by
  apply pluckerUGFast_of_chunk cMF_endProjug013 root_endProjug013 cm_endProjug013 rl_endProjug013
  rw [show 19 + 83 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, endProjug013_0]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, endProjug013_1]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, endProjug013_2]
  exact endProjug013_3

theorem endProjug014 : pluckerUGFast 64 19 19 8 83 1 = (204336, 3347517) := w141ug009

theorem endProjstats008 : triStatsFast 45 13 13 6 = (2212, 56700, 18284) := by decide +kernel

private theorem endProjrank008_0 : triRankChunk 33 13 13 6 46 0 0 = 21952 := by decide +kernel
theorem endProjrank008 : triRankFastB 33 45 13 13 6 = 21952 := by
  apply triRankFastB_of_chunk
  exact endProjrank008_0

private def cML_endProjug015 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 41, 46, 50, 53, 55]
private def rIL_endProjug015 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53]
private theorem cMF_endProjug015 : cFastB 13 13 6 58 13 13 = 56 := by decide +kernel
private theorem root_endProjug015 : Nat.sqrt 56 = 7 := by decide +kernel
private theorem cm_endProjug015 : buildCMid 13 13 6 58 (nmin (45 + 1) 13) 0 = cML_endProjug015 := by decide +kernel
private theorem rl_endProjug015 : buildRInf 1 56 200 1 = rIL_endProjug015 := by decide +kernel
private theorem endProjug015_0 : pluckerChunk 45 13 13 6 58 1 7 cML_endProjug015 rIL_endProjug015 56 26 45 0 0 = (32852, 199961) := by decide +kernel
private theorem endProjug015_1 : pluckerChunk 45 13 13 6 58 1 7 cML_endProjug015 rIL_endProjug015 56 26 19 32852 199961 = (51524, 619795) := by decide +kernel
private theorem endProjug015_2 : pluckerChunk 45 13 13 6 58 1 7 cML_endProjug015 rIL_endProjug015 56 19 0 51524 619795 = (51623, 623879) := by decide +kernel
theorem endProjug015 : pluckerUGFast 45 13 13 6 58 1 = (51623, 623879) := by
  apply pluckerUGFast_of_chunk cMF_endProjug015 root_endProjug015 cm_endProjug015 rl_endProjug015
  rw [show 13 + 58 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, endProjug015_0]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, endProjug015_1]
  exact endProjug015_2

private def cML_endProjug016 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 41, 46, 50, 53, 55]
private def rIL_endProjug016 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_endProjug016 : cFastB 13 13 6 58 13 13 = 56 := by decide +kernel
private theorem root_endProjug016 : Nat.sqrt 56 = 7 := by decide +kernel
private theorem cm_endProjug016 : buildCMid 13 13 6 58 (nmin (45 + 1) 13) 0 = cML_endProjug016 := by decide +kernel
private theorem rl_endProjug016 : buildRInf 0 56 200 1 = rIL_endProjug016 := by decide +kernel
private theorem endProjug016_0 : pluckerChunk 45 13 13 6 58 0 7 cML_endProjug016 rIL_endProjug016 56 26 45 0 0 = (34412, 158689) := by decide +kernel
private theorem endProjug016_1 : pluckerChunk 45 13 13 6 58 0 7 cML_endProjug016 rIL_endProjug016 56 26 19 34412 158689 = (56332, 612624) := by decide +kernel
private theorem endProjug016_2 : pluckerChunk 45 13 13 6 58 0 7 cML_endProjug016 rIL_endProjug016 56 19 0 56332 612624 = (56700, 627022) := by decide +kernel
theorem endProjug016 : pluckerUGFast 45 13 13 6 58 0 = (56700, 627022) := by
  apply pluckerUGFast_of_chunk cMF_endProjug016 root_endProjug016 cm_endProjug016 rl_endProjug016
  rw [show 13 + 58 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, endProjug016_0]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, endProjug016_1]
  exact endProjug016_2

theorem endProjstats009 : triStatsFast 40 11 11 4 = (1420, 32160, 9650) := by decide +kernel

private theorem endProjrank009_0 : triRankChunk 29 11 11 4 41 0 0 = 12350 := by decide +kernel
theorem endProjrank009 : triRankFastB 29 40 11 11 4 = 12350 := by
  apply triRankFastB_of_chunk
  exact endProjrank009_0

private def cML_endProjug017 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 34, 37, 39]
private def rIL_endProjug017 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36]
private theorem cMF_endProjug017 : cFastB 11 11 4 51 11 11 = 40 := by decide +kernel
private theorem root_endProjug017 : Nat.sqrt 40 = 6 := by decide +kernel
private theorem cm_endProjug017 : buildCMid 11 11 4 51 (nmin (40 + 1) 11) 0 = cML_endProjug017 := by decide +kernel
private theorem rl_endProjug017 : buildRInf 0 40 200 1 = rIL_endProjug017 := by decide +kernel
private theorem endProjug017_0 : pluckerChunk 40 11 11 4 51 0 6 cML_endProjug017 rIL_endProjug017 40 26 36 0 0 = (22731, 122803) := by decide +kernel
private theorem endProjug017_1 : pluckerChunk 40 11 11 4 51 0 6 cML_endProjug017 rIL_endProjug017 40 26 10 22731 122803 = (32126, 323562) := by decide +kernel
private theorem endProjug017_2 : pluckerChunk 40 11 11 4 51 0 6 cML_endProjug017 rIL_endProjug017 40 10 0 32126 323562 = (32126, 323562) := by decide +kernel
theorem endProjug017 : pluckerUGFast 40 11 11 4 51 0 = (32126, 323562) := by
  apply pluckerUGFast_of_chunk cMF_endProjug017 root_endProjug017 cm_endProjug017 rl_endProjug017
  rw [show 11 + 51 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, endProjug017_0]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, endProjug017_1]
  exact endProjug017_2

theorem endProjstats010 : triStatsFast 111 32 32 14 = (27360, 1730425, 561650) := by decide +kernel

private theorem endProjrank010_0 : triRankChunk 81 32 32 14 70 42 0 = 256479 := by decide +kernel
private theorem endProjrank010_1 : triRankChunk 81 32 32 14 42 0 256479 = 652439 := by decide +kernel
theorem endProjrank010 : triRankFastB 81 111 32 32 14 = 652439 := by
  apply triRankFastB_of_chunk
  rw [show 111 + 1 = 70 + 42 by decide, triRankChunk_add, Nat.zero_add, endProjrank010_0]
  exact endProjrank010_1

private def cML_endProjug018 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_endProjug018 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271]
private theorem cMF_endProjug018 : cFastB 32 32 14 143 32 32 = 285 := by decide +kernel
private theorem root_endProjug018 : Nat.sqrt 285 = 16 := by decide +kernel
private theorem cm_endProjug018 : buildCMid 32 32 14 143 (nmin (111 + 1) 32) 0 = cML_endProjug018 := by decide +kernel
private theorem rl_endProjug018 : buildRInf 32 285 200 1 = rIL_endProjug018 := by decide +kernel
private theorem endProjug018_0 : pluckerChunk 111 32 32 14 143 32 16 cML_endProjug018 rIL_endProjug018 285 26 149 0 0 = (117348, 4090176) := by decide +kernel
private theorem endProjug018_1 : pluckerChunk 111 32 32 14 143 32 16 cML_endProjug018 rIL_endProjug018 285 26 123 117348 4090176 = (488499, 20197129) := by decide +kernel
private theorem endProjug018_2 : pluckerChunk 111 32 32 14 143 32 16 cML_endProjug018 rIL_endProjug018 285 26 97 488499 20197129 = (688504, 33682873) := by decide +kernel
private theorem endProjug018_3 : pluckerChunk 111 32 32 14 143 32 16 cML_endProjug018 rIL_endProjug018 285 26 71 688504 33682873 = (719399, 36438115) := by decide +kernel
private theorem endProjug018_4 : pluckerChunk 111 32 32 14 143 32 16 cML_endProjug018 rIL_endProjug018 285 26 45 719399 36438115 = (719399, 36438115) := by decide +kernel
private theorem endProjug018_5 : pluckerChunk 111 32 32 14 143 32 16 cML_endProjug018 rIL_endProjug018 285 26 19 719399 36438115 = (719399, 36438115) := by decide +kernel
private theorem endProjug018_6 : pluckerChunk 111 32 32 14 143 32 16 cML_endProjug018 rIL_endProjug018 285 19 0 719399 36438115 = (719399, 36438115) := by decide +kernel
theorem endProjug018 : pluckerUGFast 111 32 32 14 143 32 = (719399, 36438115) := by
  apply pluckerUGFast_of_chunk cMF_endProjug018 root_endProjug018 cm_endProjug018 rl_endProjug018
  rw [show 32 + 143 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, endProjug018_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, endProjug018_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, endProjug018_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, endProjug018_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, endProjug018_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, endProjug018_5]
  exact endProjug018_6

private def cML_endProjug019 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_endProjug019 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269]
private theorem cMF_endProjug019 : cFastB 32 32 14 143 32 32 = 285 := by decide +kernel
private theorem root_endProjug019 : Nat.sqrt 285 = 16 := by decide +kernel
private theorem cm_endProjug019 : buildCMid 32 32 14 143 (nmin (111 + 1) 32) 0 = cML_endProjug019 := by decide +kernel
private theorem rl_endProjug019 : buildRInf 1 285 200 1 = rIL_endProjug019 := by decide +kernel
private theorem endProjug019_0 : pluckerChunk 111 32 32 14 143 1 16 cML_endProjug019 rIL_endProjug019 285 26 149 0 0 = (170947, 656802) := by decide +kernel
private theorem endProjug019_1 : pluckerChunk 111 32 32 14 143 1 16 cML_endProjug019 rIL_endProjug019 285 26 123 170947 656802 = (785120, 6566644) := by decide +kernel
private theorem endProjug019_2 : pluckerChunk 111 32 32 14 143 1 16 cML_endProjug019 rIL_endProjug019 285 26 97 785120 6566644 = (1265428, 21090031) := by decide +kernel
private theorem endProjug019_3 : pluckerChunk 111 32 32 14 143 1 16 cML_endProjug019 rIL_endProjug019 285 26 71 1265428 21090031 = (1553313, 37082046) := by decide +kernel
private theorem endProjug019_4 : pluckerChunk 111 32 32 14 143 1 16 cML_endProjug019 rIL_endProjug019 285 26 45 1553313 37082046 = (1653693, 45022727) := by decide +kernel
private theorem endProjug019_5 : pluckerChunk 111 32 32 14 143 1 16 cML_endProjug019 rIL_endProjug019 285 26 19 1653693 45022727 = (1657083, 45359511) := by decide +kernel
private theorem endProjug019_6 : pluckerChunk 111 32 32 14 143 1 16 cML_endProjug019 rIL_endProjug019 285 19 0 1657083 45359511 = (1657083, 45359511) := by decide +kernel
theorem endProjug019 : pluckerUGFast 111 32 32 14 143 1 = (1657083, 45359511) := by
  apply pluckerUGFast_of_chunk cMF_endProjug019 root_endProjug019 cm_endProjug019 rl_endProjug019
  rw [show 32 + 143 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, endProjug019_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, endProjug019_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, endProjug019_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, endProjug019_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, endProjug019_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, endProjug019_5]
  exact endProjug019_6


end Koala7039.Projection

end BundlePiece2

section BundlePiece3

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem endProjstats011 : triStatsFast 94 29 29 12 = (18837, 1017120, 347282) := w141stats008

theorem endProjrank011 : triRankFastB 69 94 29 29 12 = 382008 := w141rank008

theorem endProjug020 : pluckerUGFast 94 29 29 12 123 9 = (718197, 21521113) := w141ug014

theorem endProjug021 : pluckerUGFast 94 29 29 12 123 0 = (1016577, 22284796) := w141ug015

theorem endProjstats012 : triStatsFast 56 17 17 7 = (4268, 136972, 45800) := w141stats010

theorem endProjrank012 : triRankFastB 41 56 17 17 7 = 51847 := w141rank010

private def cML_endProjug022 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 67, 73, 78, 82, 85, 87]
private def rIL_endProjug022 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81]
private theorem cMF_endProjug022 : cFastB 17 17 7 73 17 17 = 88 := by decide +kernel
private theorem root_endProjug022 : Nat.sqrt 88 = 9 := by decide +kernel
private theorem cm_endProjug022 : buildCMid 17 17 7 73 (nmin (56 + 1) 17) 0 = cML_endProjug022 := by decide +kernel
private theorem rl_endProjug022 : buildRInf 2 88 200 1 = rIL_endProjug022 := by decide +kernel
private theorem endProjug022_0 : pluckerChunk 56 17 17 7 73 2 9 cML_endProjug022 rIL_endProjug022 88 26 64 0 0 = (56939, 348230) := by decide +kernel
private theorem endProjug022_1 : pluckerChunk 56 17 17 7 73 2 9 cML_endProjug022 rIL_endProjug022 88 26 38 56939 348230 = (112028, 1566035) := by decide +kernel
private theorem endProjug022_2 : pluckerChunk 56 17 17 7 73 2 9 cML_endProjug022 rIL_endProjug022 88 26 12 112028 1566035 = (118050, 1818643) := by decide +kernel
private theorem endProjug022_3 : pluckerChunk 56 17 17 7 73 2 9 cML_endProjug022 rIL_endProjug022 88 12 0 118050 1818643 = (118050, 1818643) := by decide +kernel
theorem endProjug022 : pluckerUGFast 56 17 17 7 73 2 = (118050, 1818643) := by
  apply pluckerUGFast_of_chunk cMF_endProjug022 root_endProjug022 cm_endProjug022 rl_endProjug022
  rw [show 17 + 73 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, endProjug022_0]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, endProjug022_1]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, endProjug022_2]
  exact endProjug022_3

theorem endProjug023 : pluckerUGFast 56 17 17 7 73 0 = (136925, 1836410) := w141ug019

theorem endProjstats013 : triStatsFast 44 12 12 4 = (1755, 43680, 12870) := by decide +kernel

private theorem endProjrank013_0 : triRankChunk 32 12 12 4 45 0 0 = 16900 := by decide +kernel
theorem endProjrank013 : triRankFastB 32 44 12 12 4 = 16900 := by
  apply triRankFastB_of_chunk
  exact endProjrank013_0

private def cML_endProjug024 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_endProjug024 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_endProjug024 : cFastB 12 12 4 56 12 12 = 45 := by decide +kernel
private theorem root_endProjug024 : Nat.sqrt 45 = 6 := by decide +kernel
private theorem cm_endProjug024 : buildCMid 12 12 4 56 (nmin (44 + 1) 12) 0 = cML_endProjug024 := by decide +kernel
private theorem rl_endProjug024 : buildRInf 0 45 200 1 = rIL_endProjug024 := by decide +kernel
private theorem endProjug024_0 : pluckerChunk 44 12 12 4 56 0 6 cML_endProjug024 rIL_endProjug024 45 26 42 0 0 = (28153, 144652) := by decide +kernel
private theorem endProjug024_1 : pluckerChunk 44 12 12 4 56 0 6 cML_endProjug024 rIL_endProjug024 45 26 16 28153 144652 = (43480, 478158) := by decide +kernel
private theorem endProjug024_2 : pluckerChunk 44 12 12 4 56 0 6 cML_endProjug024 rIL_endProjug024 45 16 0 43480 478158 = (43569, 481753) := by decide +kernel
theorem endProjug024 : pluckerUGFast 44 12 12 4 56 0 = (43569, 481753) := by
  apply pluckerUGFast_of_chunk cMF_endProjug024 root_endProjug024 cm_endProjug024 rl_endProjug024
  rw [show 12 + 56 = 26 + 42 by decide, pluckerChunk_add, Nat.zero_add, endProjug024_0]
  rw [show 42 = 26 + 16 by decide, pluckerChunk_add, Nat.zero_add, endProjug024_1]
  exact endProjug024_2

theorem endProjstats014 : triStatsFast 38 11 11 4 = (1340, 29000, 9090) := by decide +kernel

private theorem endProjrank014_0 : triRankChunk 28 11 11 4 39 0 0 = 11410 := by decide +kernel
theorem endProjrank014 : triRankFastB 28 38 11 11 4 = 11410 := by
  apply triRankFastB_of_chunk
  exact endProjrank014_0


end Koala7039.Projection

end BundlePiece3

section BundlePiece4

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private def cML_endProjug025 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 34, 37, 39]
private def rIL_endProjug025 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36]
private theorem cMF_endProjug025 : cFastB 11 11 4 49 11 11 = 40 := by decide +kernel
private theorem root_endProjug025 : Nat.sqrt 40 = 6 := by decide +kernel
private theorem cm_endProjug025 : buildCMid 11 11 4 49 (nmin (38 + 1) 11) 0 = cML_endProjug025 := by decide +kernel
private theorem rl_endProjug025 : buildRInf 0 40 200 1 = rIL_endProjug025 := by decide +kernel
private theorem endProjug025_0 : pluckerChunk 38 11 11 4 49 0 6 cML_endProjug025 rIL_endProjug025 40 26 34 0 0 = (21211, 113725) := by decide +kernel
private theorem endProjug025_1 : pluckerChunk 38 11 11 4 49 0 6 cML_endProjug025 rIL_endProjug025 40 26 8 21211 113725 = (28968, 274452) := by decide +kernel
private theorem endProjug025_2 : pluckerChunk 38 11 11 4 49 0 6 cML_endProjug025 rIL_endProjug025 40 8 0 28968 274452 = (28968, 274452) := by decide +kernel
theorem endProjug025 : pluckerUGFast 38 11 11 4 49 0 = (28968, 274452) := by
  apply pluckerUGFast_of_chunk cMF_endProjug025 root_endProjug025 cm_endProjug025 rl_endProjug025
  rw [show 11 + 49 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, endProjug025_0]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, endProjug025_1]
  exact endProjug025_2

theorem endProjstats015 : triStatsFast 36 10 10 4 = (1120, 22855, 6990) := by decide +kernel

private theorem endProjrank015_0 : triRankChunk 26 10 10 4 37 0 0 = 8700 := by decide +kernel
theorem endProjrank015 : triRankFastB 26 36 10 10 4 = 8700 := by
  apply triRankFastB_of_chunk
  exact endProjrank015_0

private def cML_endProjug026 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 29, 32, 34]
private def rIL_endProjug026 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30]
private theorem cMF_endProjug026 : cFastB 10 10 4 46 10 10 = 35 := by decide +kernel
private theorem root_endProjug026 : Nat.sqrt 35 = 5 := by decide +kernel
private theorem cm_endProjug026 : buildCMid 10 10 4 46 (nmin (36 + 1) 10) 0 = cML_endProjug026 := by decide +kernel
private theorem rl_endProjug026 : buildRInf 0 35 200 1 = rIL_endProjug026 := by decide +kernel
private theorem endProjug026_0 : pluckerChunk 36 10 10 4 46 0 5 cML_endProjug026 rIL_endProjug026 35 26 30 0 0 = (17710, 100317) := by decide +kernel
private theorem endProjug026_1 : pluckerChunk 36 10 10 4 46 0 5 cML_endProjug026 rIL_endProjug026 35 26 4 17710 100317 = (22855, 207836) := by decide +kernel
private theorem endProjug026_2 : pluckerChunk 36 10 10 4 46 0 5 cML_endProjug026 rIL_endProjug026 35 4 0 22855 207836 = (22855, 207836) := by decide +kernel
theorem endProjug026 : pluckerUGFast 36 10 10 4 46 0 = (22855, 207836) := by
  apply pluckerUGFast_of_chunk cMF_endProjug026 root_endProjug026 cm_endProjug026 rl_endProjug026
  rw [show 10 + 46 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, endProjug026_0]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, endProjug026_1]
  exact endProjug026_2

theorem endProjstats016 : triStatsFast 34 9 9 4 = (915, 17540, 5190) := by decide +kernel

private theorem endProjrank016_0 : triRankChunk 25 9 9 4 35 0 0 = 7050 := by decide +kernel
theorem endProjrank016 : triRankFastB 25 34 9 9 4 = 7050 := by
  apply triRankFastB_of_chunk
  exact endProjrank016_0

private def cML_endProjug027 : List ℕ := [1, 3, 6, 10, 15, 20, 24, 27, 29]
private def rIL_endProjug027 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25]
private theorem cMF_endProjug027 : cFastB 9 9 4 43 9 9 = 30 := by decide +kernel
private theorem root_endProjug027 : Nat.sqrt 30 = 5 := by decide +kernel
private theorem cm_endProjug027 : buildCMid 9 9 4 43 (nmin (34 + 1) 9) 0 = cML_endProjug027 := by decide +kernel
private theorem rl_endProjug027 : buildRInf 0 30 200 1 = rIL_endProjug027 := by decide +kernel
private theorem endProjug027_0 : pluckerChunk 34 9 9 4 43 0 5 cML_endProjug027 rIL_endProjug027 30 26 26 0 0 = (14365, 86061) := by decide +kernel
private theorem endProjug027_1 : pluckerChunk 34 9 9 4 43 0 5 cML_endProjug027 rIL_endProjug027 30 26 0 14365 86061 = (17540, 153100) := by decide +kernel
theorem endProjug027 : pluckerUGFast 34 9 9 4 43 0 = (17540, 153100) := by
  apply pluckerUGFast_of_chunk cMF_endProjug027 root_endProjug027 cm_endProjug027 rl_endProjug027
  rw [show 9 + 43 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, endProjug027_0]
  exact endProjug027_1

theorem endProjstats017 : triStatsFast 136 38 38 15 = (45312, 3498400, 1093968) := by decide +kernel

private theorem endProjrank017_0 : triRankChunk 99 38 38 15 70 67 0 = 266713 := by decide +kernel
private theorem endProjrank017_1 : triRankChunk 99 38 38 15 67 0 266713 = 1321440 := by decide +kernel
theorem endProjrank017 : triRankFastB 99 136 38 38 15 = 1321440 := by
  apply triRankFastB_of_chunk
  rw [show 136 + 1 = 70 + 67 by decide, triRankChunk_add, Nat.zero_add, endProjrank017_0]
  exact endProjrank017_1

private def cML_endProjug028 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 279, 293, 306, 318, 329, 339, 348, 356, 363, 369, 374, 378, 381, 383]
private def rIL_endProjug028 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363]
private theorem cMF_endProjug028 : cFastB 38 38 15 174 38 38 = 384 := by decide +kernel
private theorem root_endProjug028 : Nat.sqrt 384 = 19 := by decide +kernel
private theorem cm_endProjug028 : buildCMid 38 38 15 174 (nmin (136 + 1) 38) 0 = cML_endProjug028 := by decide +kernel
private theorem rl_endProjug028 : buildRInf 23 384 200 1 = rIL_endProjug028 := by decide +kernel
private theorem endProjug028_0 : pluckerChunk 136 38 38 15 174 23 19 cML_endProjug028 rIL_endProjug028 384 26 186 0 0 = (176134, 4551532) := by decide +kernel
private theorem endProjug028_1 : pluckerChunk 136 38 38 15 174 23 19 cML_endProjug028 rIL_endProjug028 384 26 160 176134 4551532 = (937686, 28833976) := by decide +kernel
private theorem endProjug028_2 : pluckerChunk 136 38 38 15 174 23 19 cML_endProjug028 rIL_endProjug028 384 26 134 937686 28833976 = (1567484, 63061572) := by decide +kernel
private theorem endProjug028_3 : pluckerChunk 136 38 38 15 174 23 19 cML_endProjug028 rIL_endProjug028 384 26 108 1567484 63061572 = (1937698, 92658568) := by decide +kernel
private theorem endProjug028_4 : pluckerChunk 136 38 38 15 174 23 19 cML_endProjug028 rIL_endProjug028 384 26 82 1937698 92658568 = (2053548, 104707426) := by decide +kernel
private theorem endProjug028_5 : pluckerChunk 136 38 38 15 174 23 19 cML_endProjug028 rIL_endProjug028 384 26 56 2053548 104707426 = (2054484, 104826954) := by decide +kernel
private theorem endProjug028_6 : pluckerChunk 136 38 38 15 174 23 19 cML_endProjug028 rIL_endProjug028 384 26 30 2054484 104826954 = (2054484, 104826954) := by decide +kernel
private theorem endProjug028_7 : pluckerChunk 136 38 38 15 174 23 19 cML_endProjug028 rIL_endProjug028 384 26 4 2054484 104826954 = (2054484, 104826954) := by decide +kernel
private theorem endProjug028_8 : pluckerChunk 136 38 38 15 174 23 19 cML_endProjug028 rIL_endProjug028 384 4 0 2054484 104826954 = (2054484, 104826954) := by decide +kernel
theorem endProjug028 : pluckerUGFast 136 38 38 15 174 23 = (2054484, 104826954) := by
  apply pluckerUGFast_of_chunk cMF_endProjug028 root_endProjug028 cm_endProjug028 rl_endProjug028
  rw [show 38 + 174 = 26 + 186 by decide, pluckerChunk_add, Nat.zero_add, endProjug028_0]
  rw [show 186 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, endProjug028_1]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, endProjug028_2]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, endProjug028_3]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, endProjug028_4]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, endProjug028_5]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, endProjug028_6]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, endProjug028_7]
  exact endProjug028_8

private def cML_endProjug029 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 279, 293, 306, 318, 329, 339, 348, 356, 363, 369, 374, 378, 381, 383]
private def rIL_endProjug029 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369]
private theorem cMF_endProjug029 : cFastB 38 38 15 174 38 38 = 384 := by decide +kernel
private theorem root_endProjug029 : Nat.sqrt 384 = 19 := by decide +kernel
private theorem cm_endProjug029 : buildCMid 38 38 15 174 (nmin (136 + 1) 38) 0 = cML_endProjug029 := by decide +kernel
private theorem rl_endProjug029 : buildRInf 15 384 200 1 = rIL_endProjug029 := by decide +kernel
private theorem endProjug029_0 : pluckerChunk 136 38 38 15 174 15 19 cML_endProjug029 rIL_endProjug029 384 26 186 0 0 = (189966, 3388860) := by decide +kernel
private theorem endProjug029_1 : pluckerChunk 136 38 38 15 174 15 19 cML_endProjug029 rIL_endProjug029 384 26 160 189966 3388860 = (1022295, 23202115) := by decide +kernel
private theorem endProjug029_2 : pluckerChunk 136 38 38 15 174 15 19 cML_endProjug029 rIL_endProjug029 384 26 134 1022295 23202115 = (1733811, 56083067) := by decide +kernel
private theorem endProjug029_3 : pluckerChunk 136 38 38 15 174 15 19 cML_endProjug029 rIL_endProjug029 384 26 108 1733811 56083067 = (2185743, 88582755) := by decide +kernel
private theorem endProjug029_4 : pluckerChunk 136 38 38 15 174 15 19 cML_endProjug029 rIL_endProjug029 384 26 82 2185743 88582755 = (2378501, 107244356) := by decide +kernel
private theorem endProjug029_5 : pluckerChunk 136 38 38 15 174 15 19 cML_endProjug029 rIL_endProjug029 384 26 56 2378501 107244356 = (2391507, 108789778) := by decide +kernel
private theorem endProjug029_6 : pluckerChunk 136 38 38 15 174 15 19 cML_endProjug029 rIL_endProjug029 384 26 30 2391507 108789778 = (2391507, 108789778) := by decide +kernel
private theorem endProjug029_7 : pluckerChunk 136 38 38 15 174 15 19 cML_endProjug029 rIL_endProjug029 384 26 4 2391507 108789778 = (2391507, 108789778) := by decide +kernel
private theorem endProjug029_8 : pluckerChunk 136 38 38 15 174 15 19 cML_endProjug029 rIL_endProjug029 384 4 0 2391507 108789778 = (2391507, 108789778) := by decide +kernel
theorem endProjug029 : pluckerUGFast 136 38 38 15 174 15 = (2391507, 108789778) := by
  apply pluckerUGFast_of_chunk cMF_endProjug029 root_endProjug029 cm_endProjug029 rl_endProjug029
  rw [show 38 + 174 = 26 + 186 by decide, pluckerChunk_add, Nat.zero_add, endProjug029_0]
  rw [show 186 = 26 + 160 by decide, pluckerChunk_add, Nat.zero_add, endProjug029_1]
  rw [show 160 = 26 + 134 by decide, pluckerChunk_add, Nat.zero_add, endProjug029_2]
  rw [show 134 = 26 + 108 by decide, pluckerChunk_add, Nat.zero_add, endProjug029_3]
  rw [show 108 = 26 + 82 by decide, pluckerChunk_add, Nat.zero_add, endProjug029_4]
  rw [show 82 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, endProjug029_5]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, endProjug029_6]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, endProjug029_7]
  exact endProjug029_8

theorem endProjstats018 : triStatsFast 132 36 36 14 = (39675, 2964815, 905855) := by decide +kernel

private theorem endProjrank018_0 : triRankChunk 96 36 36 14 70 63 0 = 245461 := by decide +kernel
private theorem endProjrank018_1 : triRankChunk 96 36 36 14 63 0 245461 = 1125675 := by decide +kernel
theorem endProjrank018 : triRankFastB 96 132 36 36 14 = 1125675 := by
  apply triRankFastB_of_chunk
  rw [show 132 + 1 = 70 + 63 by decide, triRankChunk_add, Nat.zero_add, endProjrank018_0]
  exact endProjrank018_1


end Koala7039.Projection

end BundlePiece4

section BundlePiece5

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private def cML_endProjug030 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 254, 267, 279, 290, 300, 309, 317, 324, 330, 335, 339, 342, 344]
private def rIL_endProjug030 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331]
private theorem cMF_endProjug030 : cFastB 36 36 14 168 36 36 = 345 := by decide +kernel
private theorem root_endProjug030 : Nat.sqrt 345 = 18 := by decide +kernel
private theorem cm_endProjug030 : buildCMid 36 36 14 168 (nmin (132 + 1) 36) 0 = cML_endProjug030 := by decide +kernel
private theorem rl_endProjug030 : buildRInf 22 345 200 1 = rIL_endProjug030 := by decide +kernel
private theorem endProjug030_0 : pluckerChunk 132 36 36 14 168 22 18 cML_endProjug030 rIL_endProjug030 345 26 178 0 0 = (170947, 4246689) := by decide +kernel
private theorem endProjug030_1 : pluckerChunk 132 36 36 14 168 22 18 cML_endProjug030 rIL_endProjug030 345 26 152 170947 4246689 = (853773, 25938525) := by decide +kernel
private theorem endProjug030_2 : pluckerChunk 132 36 36 14 168 22 18 cML_endProjug030 rIL_endProjug030 345 26 126 853773 25938525 = (1385642, 55227005) := by decide +kernel
private theorem endProjug030_3 : pluckerChunk 132 36 36 14 168 22 18 cML_endProjug030 rIL_endProjug030 345 26 100 1385642 55227005 = (1684291, 79288653) := by decide +kernel
private theorem endProjug030_4 : pluckerChunk 132 36 36 14 168 22 18 cML_endProjug030 rIL_endProjug030 345 26 74 1684291 79288653 = (1759720, 87121233) := by decide +kernel
private theorem endProjug030_5 : pluckerChunk 132 36 36 14 168 22 18 cML_endProjug030 rIL_endProjug030 345 26 48 1759720 87121233 = (1759734, 87123054) := by decide +kernel
private theorem endProjug030_6 : pluckerChunk 132 36 36 14 168 22 18 cML_endProjug030 rIL_endProjug030 345 26 22 1759734 87123054 = (1759734, 87123054) := by decide +kernel
private theorem endProjug030_7 : pluckerChunk 132 36 36 14 168 22 18 cML_endProjug030 rIL_endProjug030 345 22 0 1759734 87123054 = (1759734, 87123054) := by decide +kernel
theorem endProjug030 : pluckerUGFast 132 36 36 14 168 22 = (1759734, 87123054) := by
  apply pluckerUGFast_of_chunk cMF_endProjug030 root_endProjug030 cm_endProjug030 rl_endProjug030
  rw [show 36 + 168 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, endProjug030_0]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, endProjug030_1]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, endProjug030_2]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, endProjug030_3]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, endProjug030_4]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, endProjug030_5]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, endProjug030_6]
  exact endProjug030_7

private def cML_endProjug031 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 254, 267, 279, 290, 300, 309, 317, 324, 330, 335, 339, 342, 344]
private def rIL_endProjug031 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335]
private theorem cMF_endProjug031 : cFastB 36 36 14 168 36 36 = 345 := by decide +kernel
private theorem root_endProjug031 : Nat.sqrt 345 = 18 := by decide +kernel
private theorem cm_endProjug031 : buildCMid 36 36 14 168 (nmin (132 + 1) 36) 0 = cML_endProjug031 := by decide +kernel
private theorem rl_endProjug031 : buildRInf 14 345 200 1 = rIL_endProjug031 := by decide +kernel
private theorem endProjug031_0 : pluckerChunk 132 36 36 14 168 14 18 cML_endProjug031 rIL_endProjug031 345 26 178 0 0 = (184779, 3111681) := by decide +kernel
private theorem endProjug031_1 : pluckerChunk 132 36 36 14 168 14 18 cML_endProjug031 rIL_endProjug031 345 26 152 184779 3111681 = (933678, 20845357) := by decide +kernel
private theorem endProjug031_2 : pluckerChunk 132 36 36 14 168 14 18 cML_endProjug031 rIL_endProjug031 345 26 126 933678 20845357 = (1539023, 49259197) := by decide +kernel
private theorem endProjug031_3 : pluckerChunk 132 36 36 14 168 14 18 cML_endProjug031 rIL_endProjug031 345 26 100 1539023 49259197 = (1911148, 76266957) := by decide +kernel
private theorem endProjug031_4 : pluckerChunk 132 36 36 14 168 14 18 cML_endProjug031 rIL_endProjug031 345 26 74 1911148 76266957 = (2051349, 89875868) := by decide +kernel
private theorem endProjug031_5 : pluckerChunk 132 36 36 14 168 14 18 cML_endProjug031 rIL_endProjug031 345 26 48 2051349 89875868 = (2055893, 90417343) := by decide +kernel
private theorem endProjug031_6 : pluckerChunk 132 36 36 14 168 14 18 cML_endProjug031 rIL_endProjug031 345 26 22 2055893 90417343 = (2055893, 90417343) := by decide +kernel
private theorem endProjug031_7 : pluckerChunk 132 36 36 14 168 14 18 cML_endProjug031 rIL_endProjug031 345 22 0 2055893 90417343 = (2055893, 90417343) := by decide +kernel
theorem endProjug031 : pluckerUGFast 132 36 36 14 168 14 = (2055893, 90417343) := by
  apply pluckerUGFast_of_chunk cMF_endProjug031 root_endProjug031 cm_endProjug031 rl_endProjug031
  rw [show 36 + 168 = 26 + 178 by decide, pluckerChunk_add, Nat.zero_add, endProjug031_0]
  rw [show 178 = 26 + 152 by decide, pluckerChunk_add, Nat.zero_add, endProjug031_1]
  rw [show 152 = 26 + 126 by decide, pluckerChunk_add, Nat.zero_add, endProjug031_2]
  rw [show 126 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, endProjug031_3]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, endProjug031_4]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, endProjug031_5]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, endProjug031_6]
  exact endProjug031_7

theorem endProjstats019 : triStatsFast 142 42 42 15 = (54656, 4435088, 1435984) := by decide +kernel

private theorem endProjrank019_0 : triRankChunk 104 42 42 15 70 73 0 = 312977 := by decide +kernel
private theorem endProjrank019_1 : triRankChunk 104 42 42 15 70 3 312977 = 1671173 := by decide +kernel
private theorem endProjrank019_2 : triRankChunk 104 42 42 15 3 0 1671173 = 1672198 := by decide +kernel
theorem endProjrank019 : triRankFastB 104 142 42 42 15 = 1672198 := by
  apply triRankFastB_of_chunk
  rw [show 142 + 1 = 70 + 73 by decide, triRankChunk_add, Nat.zero_add, endProjrank019_0]
  rw [show 73 = 70 + 3 by decide, triRankChunk_add, Nat.zero_add, endProjrank019_1]
  exact endProjrank019_2

private def cML_endProjug032 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 152, 168, 184, 200, 216, 232, 248, 264, 280, 296, 312, 328, 343, 357, 370, 382, 393, 403, 412, 420, 427, 433, 438, 442, 445, 447]
private def rIL_endProjug032 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290, 316, 342, 369, 396, 424]
private theorem cMF_endProjug032 : cFastB 42 42 15 184 42 42 = 448 := by decide +kernel
private theorem root_endProjug032 : Nat.sqrt 448 = 21 := by decide +kernel
private theorem cm_endProjug032 : buildCMid 42 42 15 184 (nmin (142 + 1) 42) 0 = cML_endProjug032 := by decide +kernel
private theorem rl_endProjug032 : buildRInf 15 448 200 1 = rIL_endProjug032 := by decide +kernel
private theorem endProjug032_0 : pluckerChunk 142 42 42 15 184 15 21 cML_endProjug032 rIL_endProjug032 448 26 200 0 0 = (200340, 3573660) := by decide +kernel
private theorem endProjug032_1 : pluckerChunk 142 42 42 15 184 15 21 cML_endProjug032 rIL_endProjug032 448 26 174 200340 3573660 = (1162161, 25225023) := by decide +kernel
private theorem endProjug032_2 : pluckerChunk 142 42 42 15 184 15 21 cML_endProjug032 rIL_endProjug032 448 26 148 1162161 25225023 = (2077829, 64584551) := by decide +kernel
private theorem endProjug032_3 : pluckerChunk 142 42 42 15 184 15 21 cML_endProjug032 rIL_endProjug032 448 26 122 2077829 64584551 = (2690649, 106737311) := by decide +kernel
private theorem endProjug032_4 : pluckerChunk 142 42 42 15 184 15 21 cML_endProjug032 rIL_endProjug032 448 26 96 2690649 106737311 = (3000626, 135935460) := by decide +kernel
private theorem endProjug032_5 : pluckerChunk 142 42 42 15 184 15 21 cML_endProjug032 rIL_endProjug032 448 26 70 3000626 135935460 = (3050445, 141768969) := by decide +kernel
private theorem endProjug032_6 : pluckerChunk 142 42 42 15 184 15 21 cML_endProjug032 rIL_endProjug032 448 26 44 3050445 141768969 = (3050445, 141768969) := by decide +kernel
private theorem endProjug032_7 : pluckerChunk 142 42 42 15 184 15 21 cML_endProjug032 rIL_endProjug032 448 26 18 3050445 141768969 = (3050445, 141768969) := by decide +kernel
private theorem endProjug032_8 : pluckerChunk 142 42 42 15 184 15 21 cML_endProjug032 rIL_endProjug032 448 18 0 3050445 141768969 = (3050445, 141768969) := by decide +kernel
theorem endProjug032 : pluckerUGFast 142 42 42 15 184 15 = (3050445, 141768969) := by
  apply pluckerUGFast_of_chunk cMF_endProjug032 root_endProjug032 cm_endProjug032 rl_endProjug032
  rw [show 42 + 184 = 26 + 200 by decide, pluckerChunk_add, Nat.zero_add, endProjug032_0]
  rw [show 200 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, endProjug032_1]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, endProjug032_2]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, endProjug032_3]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, endProjug032_4]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, endProjug032_5]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, endProjug032_6]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, endProjug032_7]
  exact endProjug032_8

theorem endProjstats020 : triStatsFast 131 39 39 14 = (43875, 3286985, 1070470) := w141stats018

theorem endProjrank020 : triRankFastB 96 131 39 39 14 = 1239500 := w141rank018

private def cML_endProjug033 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 285, 299, 312, 324, 335, 345, 354, 362, 369, 375, 380, 384, 387, 389]
private def rIL_endProjug033 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272, 295, 318, 342, 366]
private theorem cMF_endProjug033 : cFastB 39 39 14 170 39 39 = 390 := by decide +kernel
private theorem root_endProjug033 : Nat.sqrt 390 = 19 := by decide +kernel
private theorem cm_endProjug033 : buildCMid 39 39 14 170 (nmin (131 + 1) 39) 0 = cML_endProjug033 := by decide +kernel
private theorem rl_endProjug033 : buildRInf 12 390 200 1 = rIL_endProjug033 := by decide +kernel
private theorem endProjug033_0 : pluckerChunk 131 39 39 14 170 12 19 cML_endProjug033 rIL_endProjug033 390 26 183 0 0 = (186508, 2767736) := by decide +kernel
private theorem endProjug033_1 : pluckerChunk 131 39 39 14 170 12 19 cML_endProjug033 rIL_endProjug033 390 26 157 186508 2767736 = (1005473, 19503353) := by decide +kernel
private theorem endProjug033_2 : pluckerChunk 131 39 39 14 170 12 19 cML_endProjug033 rIL_endProjug033 390 26 131 1005473 19503353 = (1713271, 49352042) := by decide +kernel
private theorem endProjug033_3 : pluckerChunk 131 39 39 14 170 12 19 cML_endProjug033 rIL_endProjug033 390 26 105 1713271 49352042 = (2157429, 79492087) := by decide +kernel
private theorem endProjug033_4 : pluckerChunk 131 39 39 14 170 12 19 cML_endProjug033 rIL_endProjug033 390 26 79 2157429 79492087 = (2338862, 96304351) := by decide +kernel
private theorem endProjug033_5 : pluckerChunk 131 39 39 14 170 12 19 cML_endProjug033 rIL_endProjug033 390 26 53 2338862 96304351 = (2349362, 97510006) := by decide +kernel
private theorem endProjug033_6 : pluckerChunk 131 39 39 14 170 12 19 cML_endProjug033 rIL_endProjug033 390 26 27 2349362 97510006 = (2349362, 97510006) := by decide +kernel
private theorem endProjug033_7 : pluckerChunk 131 39 39 14 170 12 19 cML_endProjug033 rIL_endProjug033 390 26 1 2349362 97510006 = (2349362, 97510006) := by decide +kernel
private theorem endProjug033_8 : pluckerChunk 131 39 39 14 170 12 19 cML_endProjug033 rIL_endProjug033 390 1 0 2349362 97510006 = (2349362, 97510006) := by decide +kernel
theorem endProjug033 : pluckerUGFast 131 39 39 14 170 12 = (2349362, 97510006) := by
  apply pluckerUGFast_of_chunk cMF_endProjug033 root_endProjug033 cm_endProjug033 rl_endProjug033
  rw [show 39 + 170 = 26 + 183 by decide, pluckerChunk_add, Nat.zero_add, endProjug033_0]
  rw [show 183 = 26 + 157 by decide, pluckerChunk_add, Nat.zero_add, endProjug033_1]
  rw [show 157 = 26 + 131 by decide, pluckerChunk_add, Nat.zero_add, endProjug033_2]
  rw [show 131 = 26 + 105 by decide, pluckerChunk_add, Nat.zero_add, endProjug033_3]
  rw [show 105 = 26 + 79 by decide, pluckerChunk_add, Nat.zero_add, endProjug033_4]
  rw [show 79 = 26 + 53 by decide, pluckerChunk_add, Nat.zero_add, endProjug033_5]
  rw [show 53 = 26 + 27 by decide, pluckerChunk_add, Nat.zero_add, endProjug033_6]
  rw [show 27 = 26 + 1 by decide, pluckerChunk_add, Nat.zero_add, endProjug033_7]
  exact endProjug033_8

theorem endProjug034 : pluckerUGFast 131 39 39 14 170 14 = (2253118, 96823426) := w141ug034

theorem endProjstats021 : triStatsFast 126 37 37 13 = (37975, 2731750, 876120) := w141stats025

theorem endProjrank021 : triRankFastB 92 126 37 37 13 = 1026161 := w141rank025

private def cML_endProjug035 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 217, 231, 245, 259, 272, 284, 295, 305, 314, 322, 329, 335, 340, 344, 347, 349]
private def rIL_endProjug035 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255, 276, 297, 319, 341]
private theorem cMF_endProjug035 : cFastB 37 37 13 163 37 37 = 350 := by decide +kernel
private theorem root_endProjug035 : Nat.sqrt 350 = 18 := by decide +kernel
private theorem cm_endProjug035 : buildCMid 37 37 13 163 (nmin (126 + 1) 37) 0 = cML_endProjug035 := by decide +kernel
private theorem rl_endProjug035 : buildRInf 10 350 200 1 = rIL_endProjug035 := by decide +kernel
private theorem endProjug035_0 : pluckerChunk 126 37 37 13 163 10 18 cML_endProjug035 rIL_endProjug035 350 26 174 0 0 = (181321, 2328255) := by decide +kernel
private theorem endProjug035_1 : pluckerChunk 126 37 37 13 163 10 18 cML_endProjug035 rIL_endProjug035 350 26 148 181321 2328255 = (918737, 16451317) := by decide +kernel
private theorem endProjug035_2 : pluckerChunk 126 37 37 13 163 10 18 cML_endProjug035 rIL_endProjug035 350 26 122 918737 16451317 = (1521989, 41551730) := by decide +kernel
private theorem endProjug035_3 : pluckerChunk 126 37 37 13 163 10 18 cML_endProjug035 rIL_endProjug035 350 26 96 1521989 41551730 = (1888641, 66198547) := by decide +kernel
private theorem endProjug035_4 : pluckerChunk 126 37 37 13 163 10 18 cML_endProjug035 rIL_endProjug035 350 26 70 1888641 66198547 = (2021089, 78328142) := by decide +kernel
private theorem endProjug035_5 : pluckerChunk 126 37 37 13 163 10 18 cML_endProjug035 rIL_endProjug035 350 26 44 2021089 78328142 = (2025084, 78782264) := by decide +kernel
private theorem endProjug035_6 : pluckerChunk 126 37 37 13 163 10 18 cML_endProjug035 rIL_endProjug035 350 26 18 2025084 78782264 = (2025084, 78782264) := by decide +kernel
private theorem endProjug035_7 : pluckerChunk 126 37 37 13 163 10 18 cML_endProjug035 rIL_endProjug035 350 18 0 2025084 78782264 = (2025084, 78782264) := by decide +kernel
theorem endProjug035 : pluckerUGFast 126 37 37 13 163 10 = (2025084, 78782264) := by
  apply pluckerUGFast_of_chunk cMF_endProjug035 root_endProjug035 cm_endProjug035 rl_endProjug035
  rw [show 37 + 163 = 26 + 174 by decide, pluckerChunk_add, Nat.zero_add, endProjug035_0]
  rw [show 174 = 26 + 148 by decide, pluckerChunk_add, Nat.zero_add, endProjug035_1]
  rw [show 148 = 26 + 122 by decide, pluckerChunk_add, Nat.zero_add, endProjug035_2]
  rw [show 122 = 26 + 96 by decide, pluckerChunk_add, Nat.zero_add, endProjug035_3]
  rw [show 96 = 26 + 70 by decide, pluckerChunk_add, Nat.zero_add, endProjug035_4]
  rw [show 70 = 26 + 44 by decide, pluckerChunk_add, Nat.zero_add, endProjug035_5]
  rw [show 44 = 26 + 18 by decide, pluckerChunk_add, Nat.zero_add, endProjug035_6]
  exact endProjug035_7

theorem endProjug036 : pluckerUGFast 126 37 37 13 163 13 = (1894960, 77959797) := w141ug048


end Koala7039.Projection

end BundlePiece5

section BundlePiece6

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem endProjstats022 : triStatsFast 111 32 32 11 = (25344, 1602458, 503668) := by decide +kernel

private theorem endProjrank022_0 : triRankChunk 81 32 32 11 70 42 0 = 238039 := by decide +kernel
private theorem endProjrank022_1 : triRankChunk 81 32 32 11 42 0 238039 = 605285 := by decide +kernel
theorem endProjrank022 : triRankFastB 81 111 32 32 11 = 605285 := by
  apply triRankFastB_of_chunk
  rw [show 111 + 1 = 70 + 42 by decide, triRankChunk_add, Nat.zero_add, endProjrank022_0]
  exact endProjrank022_1

private def cML_endProjug037 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 198, 209, 219, 228, 236, 243, 249, 254, 258, 261, 263]
private def rIL_endProjug037 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164, 181, 198, 216, 234, 253]
private theorem cMF_endProjug037 : cFastB 32 32 11 143 32 32 = 264 := by decide +kernel
private theorem root_endProjug037 : Nat.sqrt 264 = 16 := by decide +kernel
private theorem cm_endProjug037 : buildCMid 32 32 11 143 (nmin (111 + 1) 32) 0 = cML_endProjug037 := by decide +kernel
private theorem rl_endProjug037 : buildRInf 8 264 200 1 = rIL_endProjug037 := by decide +kernel
private theorem endProjug037_0 : pluckerChunk 111 32 32 11 143 8 16 cML_endProjug037 rIL_endProjug037 264 26 149 0 0 = (158559, 1721152) := by decide +kernel
private theorem endProjug037_1 : pluckerChunk 111 32 32 11 143 8 16 cML_endProjug037 rIL_endProjug037 264 26 123 158559 1721152 = (664471, 11559776) := by decide +kernel
private theorem endProjug037_2 : pluckerChunk 111 32 32 11 143 8 16 cML_endProjug037 rIL_endProjug037 264 26 97 664471 11559776 = (1017707, 26989112) := by decide +kernel
private theorem endProjug037_3 : pluckerChunk 111 32 32 11 143 8 16 cML_endProjug037 rIL_endProjug037 264 26 71 1017707 26989112 = (1192479, 39014091) := by decide +kernel
private theorem endProjug037_4 : pluckerChunk 111 32 32 11 143 8 16 cML_endProjug037 rIL_endProjug037 264 26 45 1192479 39014091 = (1216633, 41199140) := by decide +kernel
private theorem endProjug037_5 : pluckerChunk 111 32 32 11 143 8 16 cML_endProjug037 rIL_endProjug037 264 26 19 1216633 41199140 = (1216633, 41199140) := by decide +kernel
private theorem endProjug037_6 : pluckerChunk 111 32 32 11 143 8 16 cML_endProjug037 rIL_endProjug037 264 19 0 1216633 41199140 = (1216633, 41199140) := by decide +kernel
theorem endProjug037 : pluckerUGFast 111 32 32 11 143 8 = (1216633, 41199140) := by
  apply pluckerUGFast_of_chunk cMF_endProjug037 root_endProjug037 cm_endProjug037 rl_endProjug037
  rw [show 32 + 143 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, endProjug037_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, endProjug037_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, endProjug037_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, endProjug037_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, endProjug037_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, endProjug037_5]
  exact endProjug037_6

private def cML_endProjug038 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 198, 209, 219, 228, 236, 243, 249, 254, 258, 261, 263]
private def rIL_endProjug038 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243]
private theorem cMF_endProjug038 : cFastB 32 32 11 143 32 32 = 264 := by decide +kernel
private theorem root_endProjug038 : Nat.sqrt 264 = 16 := by decide +kernel
private theorem cm_endProjug038 : buildCMid 32 32 11 143 (nmin (111 + 1) 32) 0 = cML_endProjug038 := by decide +kernel
private theorem rl_endProjug038 : buildRInf 11 264 200 1 = rIL_endProjug038 := by decide +kernel
private theorem endProjug038_0 : pluckerChunk 111 32 32 11 143 11 16 cML_endProjug038 rIL_endProjug038 264 26 149 0 0 = (153381, 2125246) := by decide +kernel
private theorem endProjug038_1 : pluckerChunk 111 32 32 11 143 11 16 cML_endProjug038 rIL_endProjug038 264 26 123 153381 2125246 = (636729, 13153888) := by decide +kernel
private theorem endProjug038_2 : pluckerChunk 111 32 32 11 143 11 16 cML_endProjug038 rIL_endProjug038 264 26 97 636729 13153888 = (964771, 28683402) := by decide +kernel
private theorem endProjug038_3 : pluckerChunk 111 32 32 11 143 11 16 cML_endProjug038 rIL_endProjug038 264 26 71 964771 28683402 = (1114365, 39499632) := by decide +kernel
private theorem endProjug038_4 : pluckerChunk 111 32 32 11 143 11 16 cML_endProjug038 rIL_endProjug038 264 26 45 1114365 39499632 = (1127483, 40729140) := by decide +kernel
private theorem endProjug038_5 : pluckerChunk 111 32 32 11 143 11 16 cML_endProjug038 rIL_endProjug038 264 26 19 1127483 40729140 = (1127483, 40729140) := by decide +kernel
private theorem endProjug038_6 : pluckerChunk 111 32 32 11 143 11 16 cML_endProjug038 rIL_endProjug038 264 19 0 1127483 40729140 = (1127483, 40729140) := by decide +kernel
theorem endProjug038 : pluckerUGFast 111 32 32 11 143 11 = (1127483, 40729140) := by
  apply pluckerUGFast_of_chunk cMF_endProjug038 root_endProjug038 cm_endProjug038 rl_endProjug038
  rw [show 32 + 143 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, endProjug038_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, endProjug038_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, endProjug038_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, endProjug038_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, endProjug038_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, endProjug038_5]
  exact endProjug038_6

theorem endProjstats023 : triStatsFast 94 28 28 10 = (16929, 909986, 295471) := w141stats021

theorem endProjrank023 : triRankFastB 69 94 28 28 10 = 345726 := w141rank021

private def cML_endProjug039 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 154, 164, 173, 181, 188, 194, 199, 203, 206, 208]
private def rIL_endProjug039 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180, 195]
private theorem cMF_endProjug039 : cFastB 28 28 10 122 28 28 = 209 := by decide +kernel
private theorem root_endProjug039 : Nat.sqrt 209 = 14 := by decide +kernel
private theorem cm_endProjug039 : buildCMid 28 28 10 122 (nmin (94 + 1) 28) 0 = cML_endProjug039 := by decide +kernel
private theorem rl_endProjug039 : buildRInf 5 209 200 1 = rIL_endProjug039 := by decide +kernel
private theorem endProjug039_0 : pluckerChunk 94 28 28 10 122 5 14 cML_endProjug039 rIL_endProjug039 209 26 124 0 0 = (133587, 1054428) := by decide +kernel
private theorem endProjug039_1 : pluckerChunk 94 28 28 10 122 5 14 cML_endProjug039 rIL_endProjug039 209 26 98 133587 1054428 = (470238, 7144224) := by decide +kernel
private theorem endProjug039_2 : pluckerChunk 94 28 28 10 122 5 14 cML_endProjug039 rIL_endProjug039 209 26 72 470238 7144224 = (670581, 15712888) := by decide +kernel
private theorem endProjug039_3 : pluckerChunk 94 28 28 10 122 5 14 cML_endProjug039 rIL_endProjug039 209 26 46 670581 15712888 = (732474, 19805450) := by decide +kernel
private theorem endProjug039_4 : pluckerChunk 94 28 28 10 122 5 14 cML_endProjug039 rIL_endProjug039 209 26 20 732474 19805450 = (732980, 19849651) := by decide +kernel
private theorem endProjug039_5 : pluckerChunk 94 28 28 10 122 5 14 cML_endProjug039 rIL_endProjug039 209 20 0 732980 19849651 = (732980, 19849651) := by decide +kernel
theorem endProjug039 : pluckerUGFast 94 28 28 10 122 5 = (732980, 19849651) := by
  apply pluckerUGFast_of_chunk cMF_endProjug039 root_endProjug039 cm_endProjug039 rl_endProjug039
  rw [show 28 + 122 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, endProjug039_0]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, endProjug039_1]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, endProjug039_2]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, endProjug039_3]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, endProjug039_4]
  exact endProjug039_5

theorem endProjug040 : pluckerUGFast 94 28 28 10 122 10 = (626829, 19401732) := w141ug040

theorem endProjstats024 : triStatsFast 84 24 24 8 = (11169, 533766, 165252) := by decide +kernel

private theorem endProjrank024_0 : triRankChunk 61 24 24 8 70 15 0 = 169017 := by decide +kernel
private theorem endProjrank024_1 : triRankChunk 61 24 24 8 15 0 169017 = 200655 := by decide +kernel
theorem endProjrank024 : triRankFastB 61 84 24 24 8 = 200655 := by
  apply triRankFastB_of_chunk
  rw [show 84 + 1 = 70 + 15 by decide, triRankChunk_add, Nat.zero_add, endProjrank024_0]
  exact endProjrank024_1

private def cML_endProjug041 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 117, 125, 132, 138, 143, 147, 150, 152]
private def rIL_endProjug041 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152]
private theorem cMF_endProjug041 : cFastB 24 24 8 108 24 24 = 153 := by decide +kernel
private theorem root_endProjug041 : Nat.sqrt 153 = 12 := by decide +kernel
private theorem cm_endProjug041 : buildCMid 24 24 8 108 (nmin (84 + 1) 24) 0 = cML_endProjug041 := by decide +kernel
private theorem rl_endProjug041 : buildRInf 4 153 200 1 = rIL_endProjug041 := by decide +kernel
private theorem endProjug041_0 : pluckerChunk 84 24 24 8 108 4 12 cML_endProjug041 rIL_endProjug041 153 26 106 0 0 = (113495, 805158) := by decide +kernel
private theorem endProjug041_1 : pluckerChunk 84 24 24 8 108 4 12 cML_endProjug041 rIL_endProjug041 153 26 80 113495 805158 = (320257, 4961432) := by decide +kernel
private theorem endProjug041_2 : pluckerChunk 84 24 24 8 108 4 12 cML_endProjug041 rIL_endProjug041 153 26 54 320257 4961432 = (424166, 9627886) := by decide +kernel
private theorem endProjug041_3 : pluckerChunk 84 24 24 8 108 4 12 cML_endProjug041 rIL_endProjug041 153 26 28 424166 9627886 = (438912, 10598474) := by decide +kernel
private theorem endProjug041_4 : pluckerChunk 84 24 24 8 108 4 12 cML_endProjug041 rIL_endProjug041 153 26 2 438912 10598474 = (438912, 10598474) := by decide +kernel
private theorem endProjug041_5 : pluckerChunk 84 24 24 8 108 4 12 cML_endProjug041 rIL_endProjug041 153 2 0 438912 10598474 = (438912, 10598474) := by decide +kernel
theorem endProjug041 : pluckerUGFast 84 24 24 8 108 4 = (438912, 10598474) := by
  apply pluckerUGFast_of_chunk cMF_endProjug041 root_endProjug041 cm_endProjug041 rl_endProjug041
  rw [show 24 + 108 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, endProjug041_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, endProjug041_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, endProjug041_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, endProjug041_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, endProjug041_4]
  exact endProjug041_5

private def cML_endProjug042 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 117, 125, 132, 138, 143, 147, 150, 152]
private def rIL_endProjug042 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148]
private theorem cMF_endProjug042 : cFastB 24 24 8 108 24 24 = 153 := by decide +kernel
private theorem root_endProjug042 : Nat.sqrt 153 = 12 := by decide +kernel
private theorem cm_endProjug042 : buildCMid 24 24 8 108 (nmin (84 + 1) 24) 0 = cML_endProjug042 := by decide +kernel
private theorem rl_endProjug042 : buildRInf 8 153 200 1 = rIL_endProjug042 := by decide +kernel
private theorem endProjug042_0 : pluckerChunk 84 24 24 8 108 8 12 cML_endProjug042 rIL_endProjug042 153 26 106 0 0 = (106864, 1187663) := by decide +kernel
private theorem endProjug042_1 : pluckerChunk 84 24 24 8 108 8 12 cML_endProjug042 rIL_endProjug042 153 26 80 106864 1187663 = (292904, 5879039) := by decide +kernel
private theorem endProjug042_2 : pluckerChunk 84 24 24 8 108 8 12 cML_endProjug042 rIL_endProjug042 153 26 54 292904 5879039 = (375546, 10005257) := by decide +kernel
private theorem endProjug042_3 : pluckerChunk 84 24 24 8 108 8 12 cML_endProjug042 rIL_endProjug042 153 26 28 375546 10005257 = (381174, 10401206) := by decide +kernel
private theorem endProjug042_4 : pluckerChunk 84 24 24 8 108 8 12 cML_endProjug042 rIL_endProjug042 153 26 2 381174 10401206 = (381174, 10401206) := by decide +kernel
private theorem endProjug042_5 : pluckerChunk 84 24 24 8 108 8 12 cML_endProjug042 rIL_endProjug042 153 2 0 381174 10401206 = (381174, 10401206) := by decide +kernel
theorem endProjug042 : pluckerUGFast 84 24 24 8 108 8 = (381174, 10401206) := by
  apply pluckerUGFast_of_chunk cMF_endProjug042 root_endProjug042 cm_endProjug042 rl_endProjug042
  rw [show 24 + 108 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, endProjug042_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, endProjug042_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, endProjug042_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, endProjug042_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, endProjug042_4]
  exact endProjug042_5

theorem endProjstats025 : triStatsFast 74 21 21 7 = (7740, 325580, 100072) := by decide +kernel


end Koala7039.Projection

end BundlePiece6

section BundlePiece7

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private theorem endProjrank025_0 : triRankChunk 54 21 21 7 70 5 0 = 122459 := by decide +kernel
private theorem endProjrank025_1 : triRankChunk 54 21 21 7 5 0 122459 = 124244 := by decide +kernel
theorem endProjrank025 : triRankFastB 54 74 21 21 7 = 124244 := by
  apply triRankFastB_of_chunk
  rw [show 74 + 1 = 70 + 5 by decide, triRankChunk_add, Nat.zero_add, endProjrank025_0]
  exact endProjrank025_1

private def cML_endProjug043 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_endProjug043 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112]
private theorem cMF_endProjug043 : cFastB 21 21 7 95 21 21 = 120 := by decide +kernel
private theorem root_endProjug043 : Nat.sqrt 120 = 10 := by decide +kernel
private theorem cm_endProjug043 : buildCMid 21 21 7 95 (nmin (74 + 1) 21) 0 = cML_endProjug043 := by decide +kernel
private theorem rl_endProjug043 : buildRInf 2 120 200 1 = rIL_endProjug043 := by decide +kernel
private theorem endProjug043_0 : pluckerChunk 74 21 21 7 95 2 10 cML_endProjug043 rIL_endProjug043 120 26 90 0 0 = (92922, 503157) := by decide +kernel
private theorem endProjug043_1 : pluckerChunk 74 21 21 7 95 2 10 cML_endProjug043 rIL_endProjug043 120 26 64 92922 503157 = (229822, 3164437) := by decide +kernel
private theorem endProjug043_2 : pluckerChunk 74 21 21 7 95 2 10 cML_endProjug043 rIL_endProjug043 120 26 38 229822 3164437 = (286032, 5608890) := by decide +kernel
private theorem endProjug043_3 : pluckerChunk 74 21 21 7 95 2 10 cML_endProjug043 rIL_endProjug043 120 26 12 286032 5608890 = (288685, 5776340) := by decide +kernel
private theorem endProjug043_4 : pluckerChunk 74 21 21 7 95 2 10 cML_endProjug043 rIL_endProjug043 120 12 0 288685 5776340 = (288685, 5776340) := by decide +kernel
theorem endProjug043 : pluckerUGFast 74 21 21 7 95 2 = (288685, 5776340) := by
  apply pluckerUGFast_of_chunk cMF_endProjug043 root_endProjug043 cm_endProjug043 rl_endProjug043
  rw [show 21 + 95 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, endProjug043_0]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, endProjug043_1]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, endProjug043_2]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, endProjug043_3]
  exact endProjug043_4

private def cML_endProjug044 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 92, 99, 105, 110, 114, 117, 119]
private def rIL_endProjug044 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112]
private theorem cMF_endProjug044 : cFastB 21 21 7 95 21 21 = 120 := by decide +kernel
private theorem root_endProjug044 : Nat.sqrt 120 = 10 := by decide +kernel
private theorem cm_endProjug044 : buildCMid 21 21 7 95 (nmin (74 + 1) 21) 0 = cML_endProjug044 := by decide +kernel
private theorem rl_endProjug044 : buildRInf 7 120 200 1 = rIL_endProjug044 := by decide +kernel
private theorem endProjug044_0 : pluckerChunk 74 21 21 7 95 7 10 cML_endProjug044 rIL_endProjug044 120 26 90 0 0 = (84924, 903480) := by decide +kernel
private theorem endProjug044_1 : pluckerChunk 74 21 21 7 95 7 10 cML_endProjug044 rIL_endProjug044 120 26 64 84924 903480 = (199298, 3932818) := by decide +kernel
private theorem endProjug044_2 : pluckerChunk 74 21 21 7 95 7 10 cML_endProjug044 rIL_endProjug044 120 26 38 199298 3932818 = (233462, 5624680) := by decide +kernel
private theorem endProjug044_3 : pluckerChunk 74 21 21 7 95 7 10 cML_endProjug044 rIL_endProjug044 120 26 12 233462 5624680 = (233500, 5627388) := by decide +kernel
private theorem endProjug044_4 : pluckerChunk 74 21 21 7 95 7 10 cML_endProjug044 rIL_endProjug044 120 12 0 233500 5627388 = (233500, 5627388) := by decide +kernel
theorem endProjug044 : pluckerUGFast 74 21 21 7 95 7 = (233500, 5627388) := by
  apply pluckerUGFast_of_chunk cMF_endProjug044 root_endProjug044 cm_endProjug044 rl_endProjug044
  rw [show 21 + 95 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, endProjug044_0]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, endProjug044_1]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, endProjug044_2]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, endProjug044_3]
  exact endProjug044_4

theorem endProjstats026 : triStatsFast 124 33 33 13 = (31899, 2233126, 668752) := by decide +kernel

private theorem endProjrank026_0 : triRankChunk 90 33 33 13 70 55 0 = 222705 := by decide +kernel
private theorem endProjrank026_1 : triRankChunk 90 33 33 13 55 0 222705 = 850199 := by decide +kernel
theorem endProjrank026 : triRankFastB 90 124 33 33 13 = 850199 := by
  apply triRankFastB_of_chunk
  rw [show 124 + 1 = 70 + 55 by decide, triRankChunk_add, Nat.zero_add, endProjrank026_0]
  exact endProjrank026_1

private def cML_endProjug045 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 216, 228, 239, 249, 258, 266, 273, 279, 284, 288, 291, 293]
private def rIL_endProjug045 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271]
private theorem cMF_endProjug045 : cFastB 33 33 13 157 33 33 = 294 := by decide +kernel
private theorem root_endProjug045 : Nat.sqrt 294 = 17 := by decide +kernel
private theorem cm_endProjug045 : buildCMid 33 33 13 157 (nmin (124 + 1) 33) 0 = cML_endProjug045 := by decide +kernel
private theorem rl_endProjug045 : buildRInf 20 294 200 1 = rIL_endProjug045 := by decide +kernel
private theorem endProjug045_0 : pluckerChunk 124 33 33 13 157 20 17 cML_endProjug045 rIL_endProjug045 294 26 164 0 0 = (160573, 3668125) := by decide +kernel
private theorem endProjug045_1 : pluckerChunk 124 33 33 13 157 20 17 cML_endProjug045 rIL_endProjug045 294 26 138 160573 3668125 = (721591, 21171384) := by decide +kernel
private theorem endProjug045_2 : pluckerChunk 124 33 33 13 157 20 17 cML_endProjug045 rIL_endProjug045 294 26 112 721591 21171384 = (1120535, 43323683) := by decide +kernel
private theorem endProjug045_3 : pluckerChunk 124 33 33 13 157 20 17 cML_endProjug045 rIL_endProjug045 294 26 86 1120535 43323683 = (1320735, 59489996) := by decide +kernel
private theorem endProjug045_4 : pluckerChunk 124 33 33 13 157 20 17 cML_endProjug045 rIL_endProjug045 294 26 60 1320735 59489996 = (1349495, 62439441) := by decide +kernel
private theorem endProjug045_5 : pluckerChunk 124 33 33 13 157 20 17 cML_endProjug045 rIL_endProjug045 294 26 34 1349495 62439441 = (1349495, 62439441) := by decide +kernel
private theorem endProjug045_6 : pluckerChunk 124 33 33 13 157 20 17 cML_endProjug045 rIL_endProjug045 294 26 8 1349495 62439441 = (1349495, 62439441) := by decide +kernel
private theorem endProjug045_7 : pluckerChunk 124 33 33 13 157 20 17 cML_endProjug045 rIL_endProjug045 294 8 0 1349495 62439441 = (1349495, 62439441) := by decide +kernel
theorem endProjug045 : pluckerUGFast 124 33 33 13 157 20 = (1349495, 62439441) := by
  apply pluckerUGFast_of_chunk cMF_endProjug045 root_endProjug045 cm_endProjug045 rl_endProjug045
  rw [show 33 + 157 = 26 + 164 by decide, pluckerChunk_add, Nat.zero_add, endProjug045_0]
  rw [show 164 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, endProjug045_1]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, endProjug045_2]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, endProjug045_3]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, endProjug045_4]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, endProjug045_5]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, endProjug045_6]
  exact endProjug045_7

private def cML_endProjug046 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 203, 216, 228, 239, 249, 258, 266, 273, 279, 284, 288, 291, 293]
private def rIL_endProjug046 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 168, 189, 211, 233, 256, 279]
private theorem cMF_endProjug046 : cFastB 33 33 13 157 33 33 = 294 := by decide +kernel
private theorem root_endProjug046 : Nat.sqrt 294 = 17 := by decide +kernel
private theorem cm_endProjug046 : buildCMid 33 33 13 157 (nmin (124 + 1) 33) 0 = cML_endProjug046 := by decide +kernel
private theorem rl_endProjug046 : buildRInf 13 294 200 1 = rIL_endProjug046 := by decide +kernel
private theorem endProjug046_0 : pluckerChunk 124 33 33 13 157 13 17 cML_endProjug046 rIL_endProjug046 294 26 164 0 0 = (172676, 2735508) := by decide +kernel
private theorem endProjug046_1 : pluckerChunk 124 33 33 13 157 13 17 cML_endProjug046 rIL_endProjug046 294 26 138 172676 2735508 = (785304, 17509447) := by decide +kernel
private theorem endProjug046_2 : pluckerChunk 124 33 33 13 157 13 17 cML_endProjug046 rIL_endProjug046 294 26 112 785304 17509447 = (1239056, 39487312) := by decide +kernel
private theorem endProjug046_3 : pluckerChunk 124 33 33 13 157 13 17 cML_endProjug046 rIL_endProjug046 294 26 86 1239056 39487312 = (1494064, 58329213) := by decide +kernel
private theorem endProjug046_4 : pluckerChunk 124 33 33 13 157 13 17 cML_endProjug046 rIL_endProjug046 294 26 60 1494064 58329213 = (1558438, 64568327) := by decide +kernel
private theorem endProjug046_5 : pluckerChunk 124 33 33 13 157 13 17 cML_endProjug046 rIL_endProjug046 294 26 34 1558438 64568327 = (1558453, 64570157) := by decide +kernel
private theorem endProjug046_6 : pluckerChunk 124 33 33 13 157 13 17 cML_endProjug046 rIL_endProjug046 294 26 8 1558453 64570157 = (1558453, 64570157) := by decide +kernel
private theorem endProjug046_7 : pluckerChunk 124 33 33 13 157 13 17 cML_endProjug046 rIL_endProjug046 294 8 0 1558453 64570157 = (1558453, 64570157) := by decide +kernel
theorem endProjug046 : pluckerUGFast 124 33 33 13 157 13 = (1558453, 64570157) := by
  apply pluckerUGFast_of_chunk cMF_endProjug046 root_endProjug046 cm_endProjug046 rl_endProjug046
  rw [show 33 + 157 = 26 + 164 by decide, pluckerChunk_add, Nat.zero_add, endProjug046_0]
  rw [show 164 = 26 + 138 by decide, pluckerChunk_add, Nat.zero_add, endProjug046_1]
  rw [show 138 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, endProjug046_2]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, endProjug046_3]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, endProjug046_4]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, endProjug046_5]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, endProjug046_6]
  exact endProjug046_7

theorem endProjstats027 : triStatsFast 122 35 35 12 = (32916, 2286232, 715806) := w141stats024

theorem endProjrank027 : triRankFastB 89 122 35 35 12 = 863329 := w141rank024

private def cML_endProjug047 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 246, 257, 267, 276, 284, 291, 297, 302, 306, 309, 311]
private def rIL_endProjug047 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 216, 240, 265, 290]
private theorem cMF_endProjug047 : cFastB 35 35 12 157 35 35 = 312 := by decide +kernel
private theorem root_endProjug047 : Nat.sqrt 312 = 17 := by decide +kernel
private theorem cm_endProjug047 : buildCMid 35 35 12 157 (nmin (122 + 1) 35) 0 = cML_endProjug047 := by decide +kernel
private theorem rl_endProjug047 : buildRInf 15 312 200 1 = rIL_endProjug047 := by decide +kernel
private theorem endProjug047_0 : pluckerChunk 122 35 35 12 157 15 17 cML_endProjug047 rIL_endProjug047 312 26 166 0 0 = (165760, 2957660) := by decide +kernel
private theorem endProjug047_1 : pluckerChunk 122 35 35 12 157 15 17 cML_endProjug047 rIL_endProjug047 312 26 140 165760 2957660 = (771471, 18376450) := by decide +kernel
private theorem endProjug047_2 : pluckerChunk 122 35 35 12 157 15 17 cML_endProjug047 rIL_endProjug047 312 26 114 771471 18376450 = (1222961, 40576524) := by decide +kernel
private theorem endProjug047_3 : pluckerChunk 122 35 35 12 157 15 17 cML_endProjug047 rIL_endProjug047 312 26 88 1222961 40576524 = (1463539, 58519150) := by decide +kernel
private theorem endProjug047_4 : pluckerChunk 122 35 35 12 157 15 17 cML_endProjug047 rIL_endProjug047 312 26 62 1463539 58519150 = (1510531, 63085695) := by decide +kernel
private theorem endProjug047_5 : pluckerChunk 122 35 35 12 157 15 17 cML_endProjug047 rIL_endProjug047 312 26 36 1510531 63085695 = (1510531, 63085695) := by decide +kernel
private theorem endProjug047_6 : pluckerChunk 122 35 35 12 157 15 17 cML_endProjug047 rIL_endProjug047 312 26 10 1510531 63085695 = (1510531, 63085695) := by decide +kernel
private theorem endProjug047_7 : pluckerChunk 122 35 35 12 157 15 17 cML_endProjug047 rIL_endProjug047 312 10 0 1510531 63085695 = (1510531, 63085695) := by decide +kernel
theorem endProjug047 : pluckerUGFast 122 35 35 12 157 15 = (1510531, 63085695) := by
  apply pluckerUGFast_of_chunk cMF_endProjug047 root_endProjug047 cm_endProjug047 rl_endProjug047
  rw [show 35 + 157 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, endProjug047_0]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, endProjug047_1]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, endProjug047_2]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, endProjug047_3]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, endProjug047_4]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, endProjug047_5]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, endProjug047_6]
  exact endProjug047_7

theorem endProjug048 : pluckerUGFast 122 35 35 12 157 12 = (1611314, 63849041) := w141ug046

theorem endProjstats028 : triStatsFast 92 26 26 9 = (14400, 752835, 232470) := by decide +kernel

private theorem endProjrank028_0 : triRankChunk 67 26 26 9 70 23 0 = 192570 := by decide +kernel
private theorem endProjrank028_1 : triRankChunk 67 26 26 9 23 0 192570 = 285270 := by decide +kernel
theorem endProjrank028 : triRankFastB 67 92 26 26 9 = 285270 := by
  apply triRankFastB_of_chunk
  rw [show 92 + 1 = 70 + 23 by decide, triRankChunk_add, Nat.zero_add, endProjrank028_0]
  exact endProjrank028_1


end Koala7039.Projection

end BundlePiece7

section BundlePiece8

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private def cML_endProjug049 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_endProjug049 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164]
private theorem cMF_endProjug049 : cFastB 26 26 9 118 26 26 = 180 := by decide +kernel
private theorem root_endProjug049 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_endProjug049 : buildCMid 26 26 9 118 (nmin (92 + 1) 26) 0 = cML_endProjug049 := by decide +kernel
private theorem rl_endProjug049 : buildRInf 8 180 200 1 = rIL_endProjug049 := by decide +kernel
private theorem endProjug049_0 : pluckerChunk 92 26 26 9 118 8 13 cML_endProjug049 rIL_endProjug049 180 26 118 0 0 = (123420, 1352540) := by decide +kernel
private theorem endProjug049_1 : pluckerChunk 92 26 26 9 118 8 13 cML_endProjug049 rIL_endProjug049 180 26 92 123420 1352540 = (384017, 7474301) := by decide +kernel
private theorem endProjug049_2 : pluckerChunk 92 26 26 9 118 8 13 cML_endProjug049 rIL_endProjug049 180 26 66 384017 7474301 = (523117, 14247951) := by decide +kernel
private theorem endProjug049_3 : pluckerChunk 92 26 26 9 118 8 13 cML_endProjug049 rIL_endProjug049 180 26 40 523117 14247951 = (549747, 16124268) := by decide +kernel
private theorem endProjug049_4 : pluckerChunk 92 26 26 9 118 8 13 cML_endProjug049 rIL_endProjug049 180 26 14 549747 16124268 = (549747, 16124268) := by decide +kernel
private theorem endProjug049_5 : pluckerChunk 92 26 26 9 118 8 13 cML_endProjug049 rIL_endProjug049 180 14 0 549747 16124268 = (549747, 16124268) := by decide +kernel
theorem endProjug049 : pluckerUGFast 92 26 26 9 118 8 = (549747, 16124268) := by
  apply pluckerUGFast_of_chunk cMF_endProjug049 root_endProjug049 cm_endProjug049 rl_endProjug049
  rw [show 26 + 118 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, endProjug049_0]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, endProjug049_1]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, endProjug049_2]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, endProjug049_3]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, endProjug049_4]
  exact endProjug049_5

private def cML_endProjug050 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 135, 144, 152, 159, 165, 170, 174, 177, 179]
private def rIL_endProjug050 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171]
private theorem cMF_endProjug050 : cFastB 26 26 9 118 26 26 = 180 := by decide +kernel
private theorem root_endProjug050 : Nat.sqrt 180 = 13 := by decide +kernel
private theorem cm_endProjug050 : buildCMid 26 26 9 118 (nmin (92 + 1) 26) 0 = cML_endProjug050 := by decide +kernel
private theorem rl_endProjug050 : buildRInf 9 180 200 1 = rIL_endProjug050 := by decide +kernel
private theorem endProjug050_0 : pluckerChunk 92 26 26 9 118 9 13 cML_endProjug050 rIL_endProjug050 180 26 118 0 0 = (121725, 1455755) := by decide +kernel
private theorem endProjug050_1 : pluckerChunk 92 26 26 9 118 9 13 cML_endProjug050 rIL_endProjug050 180 26 92 121725 1455755 = (376998, 7738980) := by decide +kernel
private theorem endProjug050_2 : pluckerChunk 92 26 26 9 118 9 13 cML_endProjug050 rIL_endProjug050 180 26 66 376998 7738980 = (510690, 14397918) := by decide +kernel
private theorem endProjug050_3 : pluckerChunk 92 26 26 9 118 9 13 cML_endProjug050 rIL_endProjug050 180 26 40 510690 14397918 = (533868, 16051702) := by decide +kernel
private theorem endProjug050_4 : pluckerChunk 92 26 26 9 118 9 13 cML_endProjug050 rIL_endProjug050 180 26 14 533868 16051702 = (533868, 16051702) := by decide +kernel
private theorem endProjug050_5 : pluckerChunk 92 26 26 9 118 9 13 cML_endProjug050 rIL_endProjug050 180 14 0 533868 16051702 = (533868, 16051702) := by decide +kernel
theorem endProjug050 : pluckerUGFast 92 26 26 9 118 9 = (533868, 16051702) := by
  apply pluckerUGFast_of_chunk cMF_endProjug050 root_endProjug050 cm_endProjug050 rl_endProjug050
  rw [show 26 + 118 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, endProjug050_0]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, endProjug050_1]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, endProjug050_2]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, endProjug050_3]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, endProjug050_4]
  exact endProjug050_5

theorem endProjstats029 : triStatsFast 154 43 43 14 = (60075, 5250525, 1595265) := by decide +kernel

private theorem endProjrank029_0 : triRankChunk 112 43 43 14 70 85 0 = 265650 := by decide +kernel
private theorem endProjrank029_1 : triRankChunk 112 43 43 14 70 15 265650 = 1912030 := by decide +kernel
private theorem endProjrank029_2 : triRankChunk 112 43 43 14 15 0 1912030 = 1981050 := by decide +kernel
theorem endProjrank029 : triRankFastB 112 154 43 43 14 = 1981050 := by
  apply triRankFastB_of_chunk
  rw [show 154 + 1 = 70 + 85 by decide, triRankChunk_add, Nat.zero_add, endProjrank029_0]
  rw [show 85 = 70 + 15 by decide, triRankChunk_add, Nat.zero_add, endProjrank029_1]
  exact endProjrank029_2

private def cML_endProjug051 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 285, 300, 315, 330, 345, 359, 372, 384, 395, 405, 414, 422, 429, 435, 440, 444, 447, 449]
private def rIL_endProjug051 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397, 432]
private theorem cMF_endProjug051 : cFastB 43 43 14 197 43 43 = 450 := by decide +kernel
private theorem root_endProjug051 : Nat.sqrt 450 = 21 := by decide +kernel
private theorem cm_endProjug051 : buildCMid 43 43 14 197 (nmin (154 + 1) 43) 0 = cML_endProjug051 := by decide +kernel
private theorem rl_endProjug051 : buildRInf 28 450 200 1 = rIL_endProjug051 := by decide +kernel
private theorem endProjug051_0 : pluckerChunk 154 43 43 14 197 28 21 cML_endProjug051 rIL_endProjug051 450 26 214 0 0 = (198611, 6124803) := by decide +kernel
private theorem endProjug051_1 : pluckerChunk 154 43 43 14 197 28 21 cML_endProjug051 rIL_endProjug051 450 26 188 198611 6124803 = (1141685, 39630128) := by decide +kernel
private theorem endProjug051_2 : pluckerChunk 154 43 43 14 197 28 21 cML_endProjug051 rIL_endProjug051 450 26 162 1141685 39630128 = (2046407, 90143279) := by decide +kernel
private theorem endProjug051_3 : pluckerChunk 154 43 43 14 197 28 21 cML_endProjug051 rIL_endProjug051 450 26 136 2046407 90143279 = (2646929, 139182074) := by decide +kernel
private theorem endProjug051_4 : pluckerChunk 154 43 43 14 197 28 21 cML_endProjug051 rIL_endProjug051 450 26 110 2646929 139182074 = (2943267, 170929250) := by decide +kernel
private theorem endProjug051_5 : pluckerChunk 154 43 43 14 197 28 21 cML_endProjug051 rIL_endProjug051 450 26 84 2943267 170929250 = (2984927, 176351421) := by decide +kernel
private theorem endProjug051_6 : pluckerChunk 154 43 43 14 197 28 21 cML_endProjug051 rIL_endProjug051 450 26 58 2984927 176351421 = (2984927, 176351421) := by decide +kernel
private theorem endProjug051_7 : pluckerChunk 154 43 43 14 197 28 21 cML_endProjug051 rIL_endProjug051 450 26 32 2984927 176351421 = (2984927, 176351421) := by decide +kernel
private theorem endProjug051_8 : pluckerChunk 154 43 43 14 197 28 21 cML_endProjug051 rIL_endProjug051 450 26 6 2984927 176351421 = (2984927, 176351421) := by decide +kernel
private theorem endProjug051_9 : pluckerChunk 154 43 43 14 197 28 21 cML_endProjug051 rIL_endProjug051 450 6 0 2984927 176351421 = (2984927, 176351421) := by decide +kernel
theorem endProjug051 : pluckerUGFast 154 43 43 14 197 28 = (2984927, 176351421) := by
  apply pluckerUGFast_of_chunk cMF_endProjug051 root_endProjug051 cm_endProjug051 rl_endProjug051
  rw [show 43 + 197 = 26 + 214 by decide, pluckerChunk_add, Nat.zero_add, endProjug051_0]
  rw [show 214 = 26 + 188 by decide, pluckerChunk_add, Nat.zero_add, endProjug051_1]
  rw [show 188 = 26 + 162 by decide, pluckerChunk_add, Nat.zero_add, endProjug051_2]
  rw [show 162 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, endProjug051_3]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, endProjug051_4]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, endProjug051_5]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, endProjug051_6]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, endProjug051_7]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, endProjug051_8]
  exact endProjug051_9

private def cML_endProjug052 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 195, 210, 225, 240, 255, 270, 285, 300, 315, 330, 345, 359, 372, 384, 395, 405, 414, 422, 429, 435, 440, 444, 447, 449]
private def rIL_endProjug052 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 191, 214, 237, 261, 285, 310, 335, 361, 387, 414, 441]
private theorem cMF_endProjug052 : cFastB 43 43 14 197 43 43 = 450 := by decide +kernel
private theorem root_endProjug052 : Nat.sqrt 450 = 21 := by decide +kernel
private theorem cm_endProjug052 : buildCMid 43 43 14 197 (nmin (154 + 1) 43) 0 = cML_endProjug052 := by decide +kernel
private theorem rl_endProjug052 : buildRInf 14 450 200 1 = rIL_endProjug052 := by decide +kernel
private theorem endProjug052_0 : pluckerChunk 154 43 43 14 197 14 21 cML_endProjug052 rIL_endProjug052 450 26 214 0 0 = (222817, 3751243) := by decide +kernel
private theorem endProjug052_1 : pluckerChunk 154 43 43 14 197 14 21 cML_endProjug052 rIL_endProjug052 450 26 188 222817 3751243 = (1298715, 26781445) := by decide +kernel
private theorem endProjug052_2 : pluckerChunk 154 43 43 14 197 14 21 cML_endProjug052 rIL_endProjug052 450 26 162 1298715 26781445 = (2372692, 71232853) := by decide +kernel
private theorem endProjug052_3 : pluckerChunk 154 43 43 14 197 14 21 cML_endProjug052 rIL_endProjug052 450 26 136 2372692 71232853 = (3142474, 123011008) := by decide +kernel
private theorem endProjug052_4 : pluckerChunk 154 43 43 14 197 14 21 cML_endProjug052 rIL_endProjug052 450 26 110 3142474 123011008 = (3608056, 166297927) := by decide +kernel
private theorem endProjug052_5 : pluckerChunk 154 43 43 14 197 14 21 cML_endProjug052 rIL_endProjug052 450 26 84 3608056 166297927 = (3773534, 185775174) := by decide +kernel
private theorem endProjug052_6 : pluckerChunk 154 43 43 14 197 14 21 cML_endProjug052 rIL_endProjug052 450 26 58 3773534 185775174 = (3778354, 186454352) := by decide +kernel
private theorem endProjug052_7 : pluckerChunk 154 43 43 14 197 14 21 cML_endProjug052 rIL_endProjug052 450 26 32 3778354 186454352 = (3778354, 186454352) := by decide +kernel
private theorem endProjug052_8 : pluckerChunk 154 43 43 14 197 14 21 cML_endProjug052 rIL_endProjug052 450 26 6 3778354 186454352 = (3778354, 186454352) := by decide +kernel
private theorem endProjug052_9 : pluckerChunk 154 43 43 14 197 14 21 cML_endProjug052 rIL_endProjug052 450 6 0 3778354 186454352 = (3778354, 186454352) := by decide +kernel
theorem endProjug052 : pluckerUGFast 154 43 43 14 197 14 = (3778354, 186454352) := by
  apply pluckerUGFast_of_chunk cMF_endProjug052 root_endProjug052 cm_endProjug052 rl_endProjug052
  rw [show 43 + 197 = 26 + 214 by decide, pluckerChunk_add, Nat.zero_add, endProjug052_0]
  rw [show 214 = 26 + 188 by decide, pluckerChunk_add, Nat.zero_add, endProjug052_1]
  rw [show 188 = 26 + 162 by decide, pluckerChunk_add, Nat.zero_add, endProjug052_2]
  rw [show 162 = 26 + 136 by decide, pluckerChunk_add, Nat.zero_add, endProjug052_3]
  rw [show 136 = 26 + 110 by decide, pluckerChunk_add, Nat.zero_add, endProjug052_4]
  rw [show 110 = 26 + 84 by decide, pluckerChunk_add, Nat.zero_add, endProjug052_5]
  rw [show 84 = 26 + 58 by decide, pluckerChunk_add, Nat.zero_add, endProjug052_6]
  rw [show 58 = 26 + 32 by decide, pluckerChunk_add, Nat.zero_add, endProjug052_7]
  rw [show 32 = 26 + 6 by decide, pluckerChunk_add, Nat.zero_add, endProjug052_8]
  exact endProjug052_9

theorem endProjstats030 : triStatsFast 73 20 20 6 = (6720, 277690, 81396) := by decide +kernel

private theorem endProjrank030_0 : triRankChunk 53 20 20 6 70 4 0 = 104909 := by decide +kernel
private theorem endProjrank030_1 : triRankChunk 53 20 20 6 4 0 104909 = 105924 := by decide +kernel
theorem endProjrank030 : triRankFastB 53 73 20 20 6 = 105924 := by
  apply triRankFastB_of_chunk
  rw [show 73 + 1 = 70 + 4 by decide, triRankChunk_add, Nat.zero_add, endProjrank030_0]
  exact endProjrank030_1

private def cML_endProjug053 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 77, 84, 90, 95, 99, 102, 104]
private def rIL_endProjug053 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101]
private theorem cMF_endProjug053 : cFastB 20 20 6 93 20 20 = 105 := by decide +kernel
private theorem root_endProjug053 : Nat.sqrt 105 = 10 := by decide +kernel
private theorem cm_endProjug053 : buildCMid 20 20 6 93 (nmin (73 + 1) 20) 0 = cML_endProjug053 := by decide +kernel
private theorem rl_endProjug053 : buildRInf 2 105 200 1 = rIL_endProjug053 := by decide +kernel
private theorem endProjug053_0 : pluckerChunk 73 20 20 6 93 2 10 cML_endProjug053 rIL_endProjug053 105 26 87 0 0 = (85201, 485619) := by decide +kernel
private theorem endProjug053_1 : pluckerChunk 73 20 20 6 93 2 10 cML_endProjug053 rIL_endProjug053 105 26 61 85201 485619 = (200070, 2860468) := by decide +kernel
private theorem endProjug053_2 : pluckerChunk 73 20 20 6 93 2 10 cML_endProjug053 rIL_endProjug053 105 26 35 200070 2860468 = (244236, 4829046) := by decide +kernel
private theorem endProjug053_3 : pluckerChunk 73 20 20 6 93 2 10 cML_endProjug053 rIL_endProjug053 105 26 9 244236 4829046 = (245536, 4912501) := by decide +kernel
private theorem endProjug053_4 : pluckerChunk 73 20 20 6 93 2 10 cML_endProjug053 rIL_endProjug053 105 9 0 245536 4912501 = (245536, 4912501) := by decide +kernel
theorem endProjug053 : pluckerUGFast 73 20 20 6 93 2 = (245536, 4912501) := by
  apply pluckerUGFast_of_chunk cMF_endProjug053 root_endProjug053 cm_endProjug053 rl_endProjug053
  rw [show 20 + 93 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, endProjug053_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, endProjug053_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, endProjug053_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, endProjug053_3]
  exact endProjug053_4

private def cML_endProjug054 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 77, 84, 90, 95, 99, 102, 104]
private def rIL_endProjug054 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93]
private theorem cMF_endProjug054 : cFastB 20 20 6 93 20 20 = 105 := by decide +kernel
private theorem root_endProjug054 : Nat.sqrt 105 = 10 := by decide +kernel
private theorem cm_endProjug054 : buildCMid 20 20 6 93 (nmin (73 + 1) 20) 0 = cML_endProjug054 := by decide +kernel
private theorem rl_endProjug054 : buildRInf 6 105 200 1 = rIL_endProjug054 := by decide +kernel
private theorem endProjug054_0 : pluckerChunk 73 20 20 6 93 6 10 cML_endProjug054 rIL_endProjug054 105 26 87 0 0 = (79098, 787986) := by decide +kernel
private theorem endProjug054_1 : pluckerChunk 73 20 20 6 93 6 10 cML_endProjug054 rIL_endProjug054 105 26 61 79098 787986 = (177859, 3399803) := by decide +kernel
private theorem endProjug054_2 : pluckerChunk 73 20 20 6 93 6 10 cML_endProjug054 rIL_endProjug054 105 26 35 177859 3399803 = (206540, 4814821) := by decide +kernel
private theorem endProjug054_3 : pluckerChunk 73 20 20 6 93 6 10 cML_endProjug054 rIL_endProjug054 105 26 9 206540 4814821 = (206552, 4815676) := by decide +kernel
private theorem endProjug054_4 : pluckerChunk 73 20 20 6 93 6 10 cML_endProjug054 rIL_endProjug054 105 9 0 206552 4815676 = (206552, 4815676) := by decide +kernel
theorem endProjug054 : pluckerUGFast 73 20 20 6 93 6 = (206552, 4815676) := by
  apply pluckerUGFast_of_chunk cMF_endProjug054 root_endProjug054 cm_endProjug054 rl_endProjug054
  rw [show 20 + 93 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, endProjug054_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, endProjug054_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, endProjug054_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, endProjug054_3]
  exact endProjug054_4

theorem endProjstats031 : triStatsFast 66 18 18 6 = (5278, 197106, 58450) := by decide +kernel

private theorem endProjrank031_0 : triRankChunk 48 18 18 6 67 0 0 = 75607 := by decide +kernel
theorem endProjrank031 : triRankFastB 48 66 18 18 6 = 75607 := by
  apply triRankFastB_of_chunk
  exact endProjrank031_0

private def cML_endProjug055 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 76, 81, 85, 88, 90]
private def rIL_endProjug055 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81]
private theorem cMF_endProjug055 : cFastB 18 18 6 84 18 18 = 91 := by decide +kernel
private theorem root_endProjug055 : Nat.sqrt 91 = 9 := by decide +kernel
private theorem cm_endProjug055 : buildCMid 18 18 6 84 (nmin (66 + 1) 18) 0 = cML_endProjug055 := by decide +kernel
private theorem rl_endProjug055 : buildRInf 2 91 200 1 = rIL_endProjug055 := by decide +kernel
private theorem endProjug055_0 : pluckerChunk 66 18 18 6 84 2 9 cML_endProjug055 rIL_endProjug055 91 26 76 0 0 = (70657, 425940) := by decide +kernel
private theorem endProjug055_1 : pluckerChunk 66 18 18 6 84 2 9 cML_endProjug055 rIL_endProjug055 91 26 50 70657 425940 = (151697, 2221367) := by decide +kernel
private theorem endProjug055_2 : pluckerChunk 66 18 18 6 84 2 9 cML_endProjug055 rIL_endProjug055 91 26 24 151697 2221367 = (172922, 3163994) := by decide +kernel
private theorem endProjug055_3 : pluckerChunk 66 18 18 6 84 2 9 cML_endProjug055 rIL_endProjug055 91 24 0 172922 3163994 = (172922, 3163994) := by decide +kernel
theorem endProjug055 : pluckerUGFast 66 18 18 6 84 2 = (172922, 3163994) := by
  apply pluckerUGFast_of_chunk cMF_endProjug055 root_endProjug055 cm_endProjug055 rl_endProjug055
  rw [show 18 + 84 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, endProjug055_0]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, endProjug055_1]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, endProjug055_2]
  exact endProjug055_3


end Koala7039.Projection

end BundlePiece8

section BundlePiece9

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private def cML_endProjug056 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 76, 81, 85, 88, 90]
private def rIL_endProjug056 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81]
private theorem cMF_endProjug056 : cFastB 18 18 6 84 18 18 = 91 := by decide +kernel
private theorem root_endProjug056 : Nat.sqrt 91 = 9 := by decide +kernel
private theorem cm_endProjug056 : buildCMid 18 18 6 84 (nmin (66 + 1) 18) 0 = cML_endProjug056 := by decide +kernel
private theorem rl_endProjug056 : buildRInf 6 91 200 1 = rIL_endProjug056 := by decide +kernel
private theorem endProjug056_0 : pluckerChunk 66 18 18 6 84 6 9 cML_endProjug056 rIL_endProjug056 91 26 76 0 0 = (64712, 675408) := by decide +kernel
private theorem endProjug056_1 : pluckerChunk 66 18 18 6 84 6 9 cML_endProjug056 rIL_endProjug056 91 26 50 64712 675408 = (132221, 2543391) := by decide +kernel
private theorem endProjug056_2 : pluckerChunk 66 18 18 6 84 6 9 cML_endProjug056 rIL_endProjug056 91 26 24 132221 2543391 = (143552, 3093699) := by decide +kernel
private theorem endProjug056_3 : pluckerChunk 66 18 18 6 84 6 9 cML_endProjug056 rIL_endProjug056 91 24 0 143552 3093699 = (143552, 3093699) := by decide +kernel
theorem endProjug056 : pluckerUGFast 66 18 18 6 84 6 = (143552, 3093699) := by
  apply pluckerUGFast_of_chunk cMF_endProjug056 root_endProjug056 cm_endProjug056 rl_endProjug056
  rw [show 18 + 84 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, endProjug056_0]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, endProjug056_1]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, endProjug056_2]
  exact endProjug056_3

theorem endProjstats032 : triStatsFast 63 18 18 6 = (5005, 179361, 55342) := w141stats058

theorem endProjrank032 : triRankFastB 46 63 18 18 6 = 68600 := w141rank058

theorem endProjug057 : pluckerUGFast 63 18 18 6 81 1 = (166532, 2732166) := w141ug117

private def cML_endProjug058 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 76, 81, 85, 88, 90]
private def rIL_endProjug058 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81]
private theorem cMF_endProjug058 : cFastB 18 18 6 81 18 18 = 91 := by decide +kernel
private theorem root_endProjug058 : Nat.sqrt 91 = 9 := by decide +kernel
private theorem cm_endProjug058 : buildCMid 18 18 6 81 (nmin (63 + 1) 18) 0 = cML_endProjug058 := by decide +kernel
private theorem rl_endProjug058 : buildRInf 6 91 200 1 = rIL_endProjug058 := by decide +kernel
private theorem endProjug058_0 : pluckerChunk 63 18 18 6 81 6 9 cML_endProjug058 rIL_endProjug058 91 26 73 0 0 = (60722, 633210) := by decide +kernel
private theorem endProjug058_1 : pluckerChunk 63 18 18 6 81 6 9 cML_endProjug058 rIL_endProjug058 91 26 47 60722 633210 = (121133, 2292036) := by decide +kernel
private theorem endProjug058_2 : pluckerChunk 63 18 18 6 81 6 9 cML_endProjug058 rIL_endProjug058 91 26 21 121133 2292036 = (128633, 2650229) := by decide +kernel
private theorem endProjug058_3 : pluckerChunk 63 18 18 6 81 6 9 cML_endProjug058 rIL_endProjug058 91 21 0 128633 2650229 = (128633, 2650229) := by decide +kernel
theorem endProjug058 : pluckerUGFast 63 18 18 6 81 6 = (128633, 2650229) := by
  apply pluckerUGFast_of_chunk cMF_endProjug058 root_endProjug058 cm_endProjug058 rl_endProjug058
  rw [show 18 + 81 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, endProjug058_0]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, endProjug058_1]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, endProjug058_2]
  exact endProjug058_3

theorem endProjstats033 : triStatsFast 66 18 18 5 = (4872, 181895, 52388) := by decide +kernel

private theorem endProjrank033_0 : triRankChunk 48 18 18 5 67 0 0 = 69930 := by decide +kernel
theorem endProjrank033 : triRankFastB 48 66 18 18 5 = 69930 := by
  apply triRankFastB_of_chunk
  exact endProjrank033_0

private def cML_endProjug059 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 57, 63, 69, 74, 78, 81, 83]
private def rIL_endProjug059 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78]
private theorem cMF_endProjug059 : cFastB 18 18 5 84 18 18 = 84 := by decide +kernel
private theorem root_endProjug059 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_endProjug059 : buildCMid 18 18 5 84 (nmin (66 + 1) 18) 0 = cML_endProjug059 := by decide +kernel
private theorem rl_endProjug059 : buildRInf 1 84 200 1 = rIL_endProjug059 := by decide +kernel
private theorem endProjug059_0 : pluckerChunk 66 18 18 5 84 1 9 cML_endProjug059 rIL_endProjug059 84 26 76 0 0 = (67897, 342193) := by decide +kernel
private theorem endProjug059_1 : pluckerChunk 66 18 18 5 84 1 9 cML_endProjug059 rIL_endProjug059 84 26 50 67897 342193 = (146074, 1959739) := by decide +kernel
private theorem endProjug059_2 : pluckerChunk 66 18 18 5 84 1 9 cML_endProjug059 rIL_endProjug059 84 26 24 146074 1959739 = (168594, 2935619) := by decide +kernel
private theorem endProjug059_3 : pluckerChunk 66 18 18 5 84 1 9 cML_endProjug059 rIL_endProjug059 84 24 0 168594 2935619 = (168621, 2937339) := by decide +kernel
theorem endProjug059 : pluckerUGFast 66 18 18 5 84 1 = (168621, 2937339) := by
  apply pluckerUGFast_of_chunk cMF_endProjug059 root_endProjug059 cm_endProjug059 rl_endProjug059
  rw [show 18 + 84 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, endProjug059_0]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, endProjug059_1]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, endProjug059_2]
  exact endProjug059_3

private def cML_endProjug060 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 57, 63, 69, 74, 78, 81, 83]
private def rIL_endProjug060 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76]
private theorem cMF_endProjug060 : cFastB 18 18 5 84 18 18 = 84 := by decide +kernel
private theorem root_endProjug060 : Nat.sqrt 84 = 9 := by decide +kernel
private theorem cm_endProjug060 : buildCMid 18 18 5 84 (nmin (66 + 1) 18) 0 = cML_endProjug060 := by decide +kernel
private theorem rl_endProjug060 : buildRInf 5 84 200 1 = rIL_endProjug060 := by decide +kernel
private theorem endProjug060_0 : pluckerChunk 66 18 18 5 84 5 9 cML_endProjug060 rIL_endProjug060 84 26 76 0 0 = (62144, 593807) := by decide +kernel
private theorem endProjug060_1 : pluckerChunk 66 18 18 5 84 5 9 cML_endProjug060 rIL_endProjug060 84 26 50 62144 593807 = (126312, 2319349) := by decide +kernel
private theorem endProjug060_2 : pluckerChunk 66 18 18 5 84 5 9 cML_endProjug060 rIL_endProjug060 84 26 24 126312 2319349 = (137912, 2876355) := by decide +kernel
private theorem endProjug060_3 : pluckerChunk 66 18 18 5 84 5 9 cML_endProjug060 rIL_endProjug060 84 24 0 137912 2876355 = (137912, 2876355) := by decide +kernel
theorem endProjug060 : pluckerUGFast 66 18 18 5 84 5 = (137912, 2876355) := by
  apply pluckerUGFast_of_chunk cMF_endProjug060 root_endProjug060 cm_endProjug060 rl_endProjug060
  rw [show 18 + 84 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, endProjug060_0]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, endProjug060_1]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, endProjug060_2]
  exact endProjug060_3

theorem endProjstats034 : triStatsFast 65 17 17 5 = (4485, 164164, 46003) := by decide +kernel

private theorem endProjrank034_0 : triRankChunk 47 17 17 5 66 0 0 = 62958 := by decide +kernel
theorem endProjrank034 : triRankFastB 47 65 17 17 5 = 62958 := by
  apply triRankFastB_of_chunk
  exact endProjrank034_0

private def cML_endProjug061 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 57, 63, 68, 72, 75, 77]
private def rIL_endProjug061 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem cMF_endProjug061 : cFastB 17 17 5 82 17 17 = 78 := by decide +kernel
private theorem root_endProjug061 : Nat.sqrt 78 = 8 := by decide +kernel
private theorem cm_endProjug061 : buildCMid 17 17 5 82 (nmin (65 + 1) 17) 0 = cML_endProjug061 := by decide +kernel
private theorem rl_endProjug061 : buildRInf 1 78 200 1 = rIL_endProjug061 := by decide +kernel
private theorem endProjug061_0 : pluckerChunk 65 17 17 5 82 1 8 cML_endProjug061 rIL_endProjug061 78 26 73 0 0 = (64220, 334621) := by decide +kernel
private theorem endProjug061_1 : pluckerChunk 65 17 17 5 82 1 8 cML_endProjug061 rIL_endProjug061 78 26 47 64220 334621 = (133937, 1834885) := by decide +kernel
private theorem endProjug061_2 : pluckerChunk 65 17 17 5 82 1 8 cML_endProjug061 rIL_endProjug061 78 26 21 133937 1834885 = (152341, 2640486) := by decide +kernel
private theorem endProjug061_3 : pluckerChunk 65 17 17 5 82 1 8 cML_endProjug061 rIL_endProjug061 78 21 0 152341 2640486 = (152341, 2640486) := by decide +kernel
theorem endProjug061 : pluckerUGFast 65 17 17 5 82 1 = (152341, 2640486) := by
  apply pluckerUGFast_of_chunk cMF_endProjug061 root_endProjug061 cm_endProjug061 rl_endProjug061
  rw [show 17 + 82 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, endProjug061_0]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, endProjug061_1]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, endProjug061_2]
  exact endProjug061_3

private def cML_endProjug062 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 57, 63, 68, 72, 75, 77]
private def rIL_endProjug062 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76]
private theorem cMF_endProjug062 : cFastB 17 17 5 82 17 17 = 78 := by decide +kernel
private theorem root_endProjug062 : Nat.sqrt 78 = 8 := by decide +kernel
private theorem cm_endProjug062 : buildCMid 17 17 5 82 (nmin (65 + 1) 17) 0 = cML_endProjug062 := by decide +kernel
private theorem rl_endProjug062 : buildRInf 5 78 200 1 = rIL_endProjug062 := by decide +kernel
private theorem endProjug062_0 : pluckerChunk 65 17 17 5 82 5 8 cML_endProjug062 rIL_endProjug062 78 26 73 0 0 = (58554, 574964) := by decide +kernel
private theorem endProjug062_1 : pluckerChunk 65 17 17 5 82 5 8 cML_endProjug062 rIL_endProjug062 78 26 47 58554 574964 = (115468, 2145871) := by decide +kernel
private theorem endProjug062_2 : pluckerChunk 65 17 17 5 82 5 8 cML_endProjug062 rIL_endProjug062 78 26 21 115468 2145871 = (124594, 2587152) := by decide +kernel
private theorem endProjug062_3 : pluckerChunk 65 17 17 5 82 5 8 cML_endProjug062 rIL_endProjug062 78 21 0 124594 2587152 = (124594, 2587152) := by decide +kernel
theorem endProjug062 : pluckerUGFast 65 17 17 5 82 5 = (124594, 2587152) := by
  apply pluckerUGFast_of_chunk cMF_endProjug062 root_endProjug062 cm_endProjug062 rl_endProjug062
  rw [show 17 + 82 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, endProjug062_0]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, endProjug062_1]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, endProjug062_2]
  exact endProjug062_3


end Koala7039.Projection

end BundlePiece9

section BundlePiece10

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private def cML_endProjug063 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 63, 70, 77, 84, 90, 95, 99, 102, 104]
private def rIL_endProjug063 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97]
private theorem cMF_endProjug063 : cFastB 20 20 6 93 20 20 = 105 := by decide +kernel
private theorem root_endProjug063 : Nat.sqrt 105 = 10 := by decide +kernel
private theorem cm_endProjug063 : buildCMid 20 20 6 93 (nmin (73 + 1) 20) 0 = cML_endProjug063 := by decide +kernel
private theorem rl_endProjug063 : buildRInf 1 105 200 1 = rIL_endProjug063 := by decide +kernel
private theorem endProjug063_0 : pluckerChunk 73 20 20 6 93 1 10 cML_endProjug063 rIL_endProjug063 105 26 87 0 0 = (86808, 397545) := by decide +kernel
private theorem endProjug063_1 : pluckerChunk 73 20 20 6 93 1 10 cML_endProjug063 rIL_endProjug063 105 26 61 86808 397545 = (207135, 2652484) := by decide +kernel
private theorem endProjug063_2 : pluckerChunk 73 20 20 6 93 1 10 cML_endProjug063 rIL_endProjug063 105 26 35 207135 2652484 = (256900, 4781055) := by decide +kernel
private theorem endProjug063_3 : pluckerChunk 73 20 20 6 93 1 10 cML_endProjug063 rIL_endProjug063 105 26 9 256900 4781055 = (259333, 4932661) := by decide +kernel
private theorem endProjug063_4 : pluckerChunk 73 20 20 6 93 1 10 cML_endProjug063 rIL_endProjug063 105 9 0 259333 4932661 = (259333, 4932661) := by decide +kernel
theorem endProjug063 : pluckerUGFast 73 20 20 6 93 1 = (259333, 4932661) := by
  apply pluckerUGFast_of_chunk cMF_endProjug063 root_endProjug063 cm_endProjug063 rl_endProjug063
  rw [show 20 + 93 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, endProjug063_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, endProjug063_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, endProjug063_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, endProjug063_3]
  exact endProjug063_4

theorem endProjstats035 : triStatsFast 85 24 24 8 = (11322, 546771, 167580) := by decide +kernel

private theorem endProjrank035_0 : triRankChunk 62 24 24 8 70 16 0 = 170967 := by decide +kernel
private theorem endProjrank035_1 : triRankChunk 62 24 24 8 16 0 170967 = 208305 := by decide +kernel
theorem endProjrank035 : triRankFastB 62 85 24 24 8 = 208305 := by
  apply triRankFastB_of_chunk
  rw [show 85 + 1 = 70 + 16 by decide, triRankChunk_add, Nat.zero_add, endProjrank035_0]
  exact endProjrank035_1

private def cML_endProjug064 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 117, 125, 132, 138, 143, 147, 150, 152]
private def rIL_endProjug064 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141]
private theorem cMF_endProjug064 : cFastB 24 24 8 109 24 24 = 153 := by decide +kernel
private theorem root_endProjug064 : Nat.sqrt 153 = 12 := by decide +kernel
private theorem cm_endProjug064 : buildCMid 24 24 8 109 (nmin (85 + 1) 24) 0 = cML_endProjug064 := by decide +kernel
private theorem rl_endProjug064 : buildRInf 10 153 200 1 = rIL_endProjug064 := by decide +kernel
private theorem endProjug064_0 : pluckerChunk 85 24 24 8 109 10 12 cML_endProjug064 rIL_endProjug064 153 26 107 0 0 = (105205, 1380238) := by decide +kernel
private theorem endProjug064_1 : pluckerChunk 85 24 24 8 109 10 12 cML_endProjug064 rIL_endProjug064 153 26 81 105205 1380238 = (286515, 6346610) := by decide +kernel
private theorem endProjug064_2 : pluckerChunk 85 24 24 8 109 10 12 cML_endProjug064 rIL_endProjug064 153 26 55 286515 6346610 = (364403, 10398560) := by decide +kernel
private theorem endProjug064_3 : pluckerChunk 85 24 24 8 109 10 12 cML_endProjug064 rIL_endProjug064 153 26 29 364403 10398560 = (368609, 10703291) := by decide +kernel
private theorem endProjug064_4 : pluckerChunk 85 24 24 8 109 10 12 cML_endProjug064 rIL_endProjug064 153 26 3 368609 10703291 = (368609, 10703291) := by decide +kernel
private theorem endProjug064_5 : pluckerChunk 85 24 24 8 109 10 12 cML_endProjug064 rIL_endProjug064 153 3 0 368609 10703291 = (368609, 10703291) := by decide +kernel
theorem endProjug064 : pluckerUGFast 85 24 24 8 109 10 = (368609, 10703291) := by
  apply pluckerUGFast_of_chunk cMF_endProjug064 root_endProjug064 cm_endProjug064 rl_endProjug064
  rw [show 24 + 109 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, endProjug064_0]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, endProjug064_1]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, endProjug064_2]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, endProjug064_3]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, endProjug064_4]
  exact endProjug064_5

private def cML_endProjug065 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 117, 125, 132, 138, 143, 147, 150, 152]
private def rIL_endProjug065 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148]
private theorem cMF_endProjug065 : cFastB 24 24 8 109 24 24 = 153 := by decide +kernel
private theorem root_endProjug065 : Nat.sqrt 153 = 12 := by decide +kernel
private theorem cm_endProjug065 : buildCMid 24 24 8 109 (nmin (85 + 1) 24) 0 = cML_endProjug065 := by decide +kernel
private theorem rl_endProjug065 : buildRInf 8 153 200 1 = rIL_endProjug065 := by decide +kernel
private theorem endProjug065_0 : pluckerChunk 85 24 24 8 109 8 12 cML_endProjug065 rIL_endProjug065 153 26 107 0 0 = (108514, 1205941) := by decide +kernel
private theorem endProjug065_1 : pluckerChunk 85 24 24 8 109 8 12 cML_endProjug065 rIL_endProjug065 153 26 81 108514 1205941 = (298532, 6001671) := by decide +kernel
private theorem endProjug065_2 : pluckerChunk 85 24 24 8 109 8 12 cML_endProjug065 rIL_endProjug065 153 26 55 298532 6001671 = (385151, 10335592) := by decide +kernel
private theorem endProjug065_3 : pluckerChunk 85 24 24 8 109 8 12 cML_endProjug065 rIL_endProjug065 153 26 29 385151 10335592 = (392046, 10821735) := by decide +kernel
private theorem endProjug065_4 : pluckerChunk 85 24 24 8 109 8 12 cML_endProjug065 rIL_endProjug065 153 26 3 392046 10821735 = (392046, 10821735) := by decide +kernel
private theorem endProjug065_5 : pluckerChunk 85 24 24 8 109 8 12 cML_endProjug065 rIL_endProjug065 153 3 0 392046 10821735 = (392046, 10821735) := by decide +kernel
theorem endProjug065 : pluckerUGFast 85 24 24 8 109 8 = (392046, 10821735) := by
  apply pluckerUGFast_of_chunk cMF_endProjug065 root_endProjug065 cm_endProjug065 rl_endProjug065
  rw [show 24 + 109 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, endProjug065_0]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, endProjug065_1]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, endProjug065_2]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, endProjug065_3]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, endProjug065_4]
  exact endProjug065_5

theorem endProjstats036 : triStatsFast 99 31 31 13 = (22477, 1280657, 443744) := w141stats029

theorem endProjrank036 : triRankFastB 73 99 31 31 13 = 483574 := w141rank029

private def cML_endProjug066 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_endProjug066 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159, 177, 196, 215, 235, 255]
private theorem cMF_endProjug066 : cFastB 31 31 13 130 31 31 = 266 := by decide +kernel
private theorem root_endProjug066 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_endProjug066 : buildCMid 31 31 13 130 (nmin (99 + 1) 31) 0 = cML_endProjug066 := by decide +kernel
private theorem rl_endProjug066 : buildRInf 10 266 200 1 = rIL_endProjug066 := by decide +kernel
private theorem endProjug066_0 : pluckerChunk 99 31 31 13 130 10 16 cML_endProjug066 rIL_endProjug066 266 26 135 0 0 = (134638, 1730070) := by decide +kernel
private theorem endProjug066_1 : pluckerChunk 99 31 31 13 130 10 16 cML_endProjug066 rIL_endProjug066 266 26 109 134638 1730070 = (553032, 10845977) := by decide +kernel
private theorem endProjug066_2 : pluckerChunk 99 31 31 13 130 10 16 cML_endProjug066 rIL_endProjug066 266 26 83 553032 10845977 = (809054, 22689302) := by decide +kernel
private theorem endProjug066_3 : pluckerChunk 99 31 31 13 130 10 16 cML_endProjug066 rIL_endProjug066 266 26 57 809054 22689302 = (888409, 28229561) := by decide +kernel
private theorem endProjug066_4 : pluckerChunk 99 31 31 13 130 10 16 cML_endProjug066 rIL_endProjug066 266 26 31 888409 28229561 = (888970, 28281203) := by decide +kernel
private theorem endProjug066_5 : pluckerChunk 99 31 31 13 130 10 16 cML_endProjug066 rIL_endProjug066 266 26 5 888970 28281203 = (888970, 28281203) := by decide +kernel
private theorem endProjug066_6 : pluckerChunk 99 31 31 13 130 10 16 cML_endProjug066 rIL_endProjug066 266 5 0 888970 28281203 = (888970, 28281203) := by decide +kernel
theorem endProjug066 : pluckerUGFast 99 31 31 13 130 10 = (888970, 28281203) := by
  apply pluckerUGFast_of_chunk cMF_endProjug066 root_endProjug066 cm_endProjug066 rl_endProjug066
  rw [show 31 + 130 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, endProjug066_0]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, endProjug066_1]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, endProjug066_2]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, endProjug066_3]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, endProjug066_4]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, endProjug066_5]
  exact endProjug066_6

theorem endProjug067 : pluckerUGFast 99 31 31 13 130 2 = (1167354, 29254706) := w141ug056

theorem endProjstats037 : triStatsFast 71 22 22 9 = (8540, 348425, 118875) := w141stats028

theorem endProjrank037 : triRankFastB 52 71 22 22 9 = 130596 := w141rank028

private def cML_endProjug068 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_endProjug068 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138]
private theorem cMF_endProjug068 : cFastB 22 22 9 93 22 22 = 140 := by decide +kernel
private theorem root_endProjug068 : Nat.sqrt 140 = 11 := by decide +kernel
private theorem cm_endProjug068 : buildCMid 22 22 9 93 (nmin (71 + 1) 22) 0 = cML_endProjug068 := by decide +kernel
private theorem rl_endProjug068 : buildRInf 3 140 200 1 = rIL_endProjug068 := by decide +kernel
private theorem endProjug068_0 : pluckerChunk 71 22 22 9 93 3 11 cML_endProjug068 rIL_endProjug068 140 26 89 0 0 = (93133, 573112) := by decide +kernel
private theorem endProjug068_1 : pluckerChunk 71 22 22 9 93 3 11 cML_endProjug068 rIL_endProjug068 140 26 63 93133 573112 = (239000, 3436127) := by decide +kernel
private theorem endProjug068_2 : pluckerChunk 71 22 22 9 93 3 11 cML_endProjug068 rIL_endProjug068 140 26 37 239000 3436127 = (291191, 5685680) := by decide +kernel
private theorem endProjug068_3 : pluckerChunk 71 22 22 9 93 3 11 cML_endProjug068 rIL_endProjug068 140 26 11 291191 5685680 = (292225, 5750631) := by decide +kernel
private theorem endProjug068_4 : pluckerChunk 71 22 22 9 93 3 11 cML_endProjug068 rIL_endProjug068 140 11 0 292225 5750631 = (292225, 5750631) := by decide +kernel
theorem endProjug068 : pluckerUGFast 71 22 22 9 93 3 = (292225, 5750631) := by
  apply pluckerUGFast_of_chunk cMF_endProjug068 root_endProjug068 cm_endProjug068 rl_endProjug068
  rw [show 22 + 93 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, endProjug068_0]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, endProjug068_1]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, endProjug068_2]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, endProjug068_3]
  exact endProjug068_4

theorem endProjug069 : pluckerUGFast 71 22 22 9 93 1 = (326533, 5805474) := w141ug053


end Koala7039.Projection

end BundlePiece10

section BundlePiece11

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem endProjstats038 : triStatsFast 53 16 16 6 = (3542, 107492, 35308) := w141stats062

theorem endProjrank038 : triRankFastB 39 53 16 16 6 = 41306 := w141rank062

private def cML_endProjug070 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_endProjug070 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem cMF_endProjug070 : cFastB 16 16 6 69 16 16 = 77 := by decide +kernel
private theorem root_endProjug070 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_endProjug070 : buildCMid 16 16 6 69 (nmin (53 + 1) 16) 0 = cML_endProjug070 := by decide +kernel
private theorem rl_endProjug070 : buildRInf 1 77 200 1 = rIL_endProjug070 := by decide +kernel
private theorem endProjug070_0 : pluckerChunk 53 16 16 6 69 1 8 cML_endProjug070 rIL_endProjug070 77 26 59 0 0 = (50273, 262381) := by decide +kernel
private theorem endProjug070_1 : pluckerChunk 53 16 16 6 69 1 8 cML_endProjug070 rIL_endProjug070 77 26 33 50273 262381 = (94949, 1207189) := by decide +kernel
private theorem endProjug070_2 : pluckerChunk 53 16 16 6 69 1 8 cML_endProjug070 rIL_endProjug070 77 26 7 94949 1207189 = (98848, 1365534) := by decide +kernel
private theorem endProjug070_3 : pluckerChunk 53 16 16 6 69 1 8 cML_endProjug070 rIL_endProjug070 77 7 0 98848 1365534 = (98848, 1365534) := by decide +kernel
theorem endProjug070 : pluckerUGFast 53 16 16 6 69 1 = (98848, 1365534) := by
  apply pluckerUGFast_of_chunk cMF_endProjug070 root_endProjug070 cm_endProjug070 rl_endProjug070
  rw [show 16 + 69 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, endProjug070_0]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, endProjug070_1]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, endProjug070_2]
  exact endProjug070_3

theorem endProjstats039 : triStatsFast 96 27 27 10 = (16533, 901527, 280181) := by decide +kernel

private theorem endProjrank039_0 : triRankChunk 70 27 27 10 70 27 0 = 204677 := by decide +kernel
private theorem endProjrank039_1 : triRankChunk 70 27 27 10 27 0 204677 = 342650 := by decide +kernel
theorem endProjrank039 : triRankFastB 70 96 27 27 10 = 342650 := by
  apply triRankFastB_of_chunk
  rw [show 96 + 1 = 70 + 27 by decide, triRankChunk_add, Nat.zero_add, endProjrank039_0]
  exact endProjrank039_1

private def cML_endProjug071 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 153, 162, 170, 177, 183, 188, 192, 195, 197]
private def rIL_endProjug071 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192]
private theorem cMF_endProjug071 : cFastB 27 27 10 123 27 27 = 198 := by decide +kernel
private theorem root_endProjug071 : Nat.sqrt 198 = 14 := by decide +kernel
private theorem cm_endProjug071 : buildCMid 27 27 10 123 (nmin (96 + 1) 27) 0 = cML_endProjug071 := by decide +kernel
private theorem rl_endProjug071 : buildRInf 18 198 200 1 = rIL_endProjug071 := by decide +kernel
private theorem endProjug071_0 : pluckerChunk 96 27 27 10 123 18 14 cML_endProjug071 rIL_endProjug071 198 26 124 0 0 = (114711, 2397358) := by decide +kernel
private theorem endProjug071_1 : pluckerChunk 96 27 27 10 123 18 14 cML_endProjug071 rIL_endProjug071 198 26 98 114711 2397358 = (370480, 10794377) := by decide +kernel
private theorem endProjug071_2 : pluckerChunk 96 27 27 10 123 18 14 cML_endProjug071 rIL_endProjug071 198 26 72 370480 10794377 = (493122, 17880164) := by decide +kernel
private theorem endProjug071_3 : pluckerChunk 96 27 27 10 123 18 14 cML_endProjug071 rIL_endProjug071 198 26 46 493122 17880164 = (506162, 18906440) := by decide +kernel
private theorem endProjug071_4 : pluckerChunk 96 27 27 10 123 18 14 cML_endProjug071 rIL_endProjug071 198 26 20 506162 18906440 = (506162, 18906440) := by decide +kernel
private theorem endProjug071_5 : pluckerChunk 96 27 27 10 123 18 14 cML_endProjug071 rIL_endProjug071 198 20 0 506162 18906440 = (506162, 18906440) := by decide +kernel
theorem endProjug071 : pluckerUGFast 96 27 27 10 123 18 = (506162, 18906440) := by
  apply pluckerUGFast_of_chunk cMF_endProjug071 root_endProjug071 cm_endProjug071 rl_endProjug071
  rw [show 27 + 123 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, endProjug071_0]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, endProjug071_1]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, endProjug071_2]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, endProjug071_3]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, endProjug071_4]
  exact endProjug071_5

private def cML_endProjug072 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 153, 162, 170, 177, 183, 188, 192, 195, 197]
private def rIL_endProjug072 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187]
private theorem cMF_endProjug072 : cFastB 27 27 10 123 27 27 = 198 := by decide +kernel
private theorem root_endProjug072 : Nat.sqrt 198 = 14 := by decide +kernel
private theorem cm_endProjug072 : buildCMid 27 27 10 123 (nmin (96 + 1) 27) 0 = cML_endProjug072 := by decide +kernel
private theorem rl_endProjug072 : buildRInf 2 198 200 1 = rIL_endProjug072 := by decide +kernel
private theorem endProjug072_0 : pluckerChunk 96 27 27 10 123 2 14 cML_endProjug072 rIL_endProjug072 198 26 124 0 0 = (142179, 694386) := by decide +kernel
private theorem endProjug072_1 : pluckerChunk 96 27 27 10 123 2 14 cML_endProjug072 rIL_endProjug072 198 26 98 142179 694386 = (495200, 5735568) := by decide +kernel
private theorem endProjug072_2 : pluckerChunk 96 27 27 10 123 2 14 cML_endProjug072 rIL_endProjug072 198 26 72 495200 5735568 = (721114, 14394959) := by decide +kernel
private theorem endProjug072_3 : pluckerChunk 96 27 27 10 123 2 14 cML_endProjug072 rIL_endProjug072 198 26 46 721114 14394959 = (813679, 20184115) := by decide +kernel
private theorem endProjug072_4 : pluckerChunk 96 27 27 10 123 2 14 cML_endProjug072 rIL_endProjug072 198 26 20 813679 20184115 = (819195, 20639793) := by decide +kernel
private theorem endProjug072_5 : pluckerChunk 96 27 27 10 123 2 14 cML_endProjug072 rIL_endProjug072 198 20 0 819195 20639793 = (819195, 20639793) := by decide +kernel
theorem endProjug072 : pluckerUGFast 96 27 27 10 123 2 = (819195, 20639793) := by
  apply pluckerUGFast_of_chunk cMF_endProjug072 root_endProjug072 cm_endProjug072 rl_endProjug072
  rw [show 27 + 123 = 26 + 124 by decide, pluckerChunk_add, Nat.zero_add, endProjug072_0]
  rw [show 124 = 26 + 98 by decide, pluckerChunk_add, Nat.zero_add, endProjug072_1]
  rw [show 98 = 26 + 72 by decide, pluckerChunk_add, Nat.zero_add, endProjug072_2]
  rw [show 72 = 26 + 46 by decide, pluckerChunk_add, Nat.zero_add, endProjug072_3]
  rw [show 46 = 26 + 20 by decide, pluckerChunk_add, Nat.zero_add, endProjug072_4]
  exact endProjug072_5

theorem endProjstats040 : triStatsFast 56 16 16 6 = (3773, 120197, 37681) := w141stats061

theorem endProjrank040 : triRankFastB 41 56 16 16 6 = 46312 := w141rank061

private def cML_endProjug073 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_endProjug073 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72]
private theorem cMF_endProjug073 : cFastB 16 16 6 72 16 16 = 77 := by decide +kernel
private theorem root_endProjug073 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_endProjug073 : buildCMid 16 16 6 72 (nmin (56 + 1) 16) 0 = cML_endProjug073 := by decide +kernel
private theorem rl_endProjug073 : buildRInf 2 77 200 1 = rIL_endProjug073 := by decide +kernel
private theorem endProjug073_0 : pluckerChunk 56 16 16 6 72 2 8 cML_endProjug073 rIL_endProjug073 77 26 62 0 0 = (52328, 339522) := by decide +kernel
private theorem endProjug073_1 : pluckerChunk 56 16 16 6 72 2 8 cML_endProjug073 rIL_endProjug073 77 26 36 52328 339522 = (99089, 1427674) := by decide +kernel
private theorem endProjug073_2 : pluckerChunk 56 16 16 6 72 2 8 cML_endProjug073 rIL_endProjug073 77 26 10 99089 1427674 = (103679, 1624767) := by decide +kernel
private theorem endProjug073_3 : pluckerChunk 56 16 16 6 72 2 8 cML_endProjug073 rIL_endProjug073 77 10 0 103679 1624767 = (103679, 1624767) := by decide +kernel
theorem endProjug073 : pluckerUGFast 56 16 16 6 72 2 = (103679, 1624767) := by
  apply pluckerUGFast_of_chunk cMF_endProjug073 root_endProjug073 cm_endProjug073 rl_endProjug073
  rw [show 16 + 72 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, endProjug073_0]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, endProjug073_1]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, endProjug073_2]
  exact endProjug073_3

private def cML_endProjug074 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_endProjug074 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69]
private theorem cMF_endProjug074 : cFastB 16 16 6 72 16 16 = 77 := by decide +kernel
private theorem root_endProjug074 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_endProjug074 : buildCMid 16 16 6 72 (nmin (56 + 1) 16) 0 = cML_endProjug074 := by decide +kernel
private theorem rl_endProjug074 : buildRInf 1 77 200 1 = rIL_endProjug074 := by decide +kernel
private theorem endProjug074_0 : pluckerChunk 56 16 16 6 72 1 8 cML_endProjug074 rIL_endProjug074 77 26 62 0 0 = (53906, 281914) := by decide +kernel
private theorem endProjug074_1 : pluckerChunk 56 16 16 6 72 1 8 cML_endProjug074 rIL_endProjug074 77 26 36 53906 281914 = (104588, 1368970) := by decide +kernel
private theorem endProjug074_2 : pluckerChunk 56 16 16 6 72 1 8 cML_endProjug074 rIL_endProjug074 77 26 10 104588 1368970 = (110986, 1634177) := by decide +kernel
private theorem endProjug074_3 : pluckerChunk 56 16 16 6 72 1 8 cML_endProjug074 rIL_endProjug074 77 10 0 110986 1634177 = (110986, 1634177) := by decide +kernel
theorem endProjug074 : pluckerUGFast 56 16 16 6 72 1 = (110986, 1634177) := by
  apply pluckerUGFast_of_chunk cMF_endProjug074 root_endProjug074 cm_endProjug074 rl_endProjug074
  rw [show 16 + 72 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, endProjug074_0]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, endProjug074_1]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, endProjug074_2]
  exact endProjug074_3

private def cML_endProjug075 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 104, 112, 119, 125, 130, 134, 137, 139]
private def rIL_endProjug075 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124]
private theorem cMF_endProjug075 : cFastB 22 22 9 93 22 22 = 140 := by decide +kernel
private theorem root_endProjug075 : Nat.sqrt 140 = 11 := by decide +kernel
private theorem cm_endProjug075 : buildCMid 22 22 9 93 (nmin (71 + 1) 22) 0 = cML_endProjug075 := by decide +kernel
private theorem rl_endProjug075 : buildRInf 10 140 200 1 = rIL_endProjug075 := by decide +kernel
private theorem endProjug075_0 : pluckerChunk 71 22 22 9 93 10 11 cML_endProjug075 rIL_endProjug075 140 26 89 0 0 = (81409, 1083636) := by decide +kernel
private theorem endProjug075_1 : pluckerChunk 71 22 22 9 93 10 11 cML_endProjug075 rIL_endProjug075 140 26 63 81409 1083636 = (194717, 4288162) := by decide +kernel
private theorem endProjug075_2 : pluckerChunk 71 22 22 9 93 10 11 cML_endProjug075 rIL_endProjug075 140 26 37 194717 4288162 = (218457, 5474791) := by decide +kernel
private theorem endProjug075_3 : pluckerChunk 71 22 22 9 93 10 11 cML_endProjug075 rIL_endProjug075 140 26 11 218457 5474791 = (218457, 5474791) := by decide +kernel
private theorem endProjug075_4 : pluckerChunk 71 22 22 9 93 10 11 cML_endProjug075 rIL_endProjug075 140 11 0 218457 5474791 = (218457, 5474791) := by decide +kernel
theorem endProjug075 : pluckerUGFast 71 22 22 9 93 10 = (218457, 5474791) := by
  apply pluckerUGFast_of_chunk cMF_endProjug075 root_endProjug075 cm_endProjug075 rl_endProjug075
  rw [show 22 + 93 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, endProjug075_0]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, endProjug075_1]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, endProjug075_2]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, endProjug075_3]
  exact endProjug075_4

theorem endProjstats041 : triStatsFast 82 25 25 10 = (12408, 583528, 196130) := w141stats027


end Koala7039.Projection

end BundlePiece11

section BundlePiece12

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem endProjrank041 : triRankFastB 60 82 25 25 10 = 218786 := w141rank027

private def cML_endProjug076 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 131, 140, 148, 155, 161, 166, 170, 173, 175]
private def rIL_endProjug076 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148, 164]
private theorem cMF_endProjug076 : cFastB 25 25 10 107 25 25 = 176 := by decide +kernel
private theorem root_endProjug076 : Nat.sqrt 176 = 13 := by decide +kernel
private theorem cm_endProjug076 : buildCMid 25 25 10 107 (nmin (82 + 1) 25) 0 = cML_endProjug076 := by decide +kernel
private theorem rl_endProjug076 : buildRInf 8 176 200 1 = rIL_endProjug076 := by decide +kernel
private theorem endProjug076_0 : pluckerChunk 82 25 25 10 107 8 13 cML_endProjug076 rIL_endProjug076 176 26 106 0 0 = (107847, 1175724) := by decide +kernel
private theorem endProjug076_1 : pluckerChunk 82 25 25 10 107 8 13 cML_endProjug076 rIL_endProjug076 176 26 80 107847 1175724 = (316372, 6153765) := by decide +kernel
private theorem endProjug076_2 : pluckerChunk 82 25 25 10 107 8 13 cML_endProjug076 rIL_endProjug076 176 26 54 316372 6153765 = (406036, 10495259) := by decide +kernel
private theorem endProjug076_3 : pluckerChunk 82 25 25 10 107 8 13 cML_endProjug076 rIL_endProjug076 176 26 28 406036 10495259 = (411238, 10853086) := by decide +kernel
private theorem endProjug076_4 : pluckerChunk 82 25 25 10 107 8 13 cML_endProjug076 rIL_endProjug076 176 26 2 411238 10853086 = (411238, 10853086) := by decide +kernel
private theorem endProjug076_5 : pluckerChunk 82 25 25 10 107 8 13 cML_endProjug076 rIL_endProjug076 176 2 0 411238 10853086 = (411238, 10853086) := by decide +kernel
theorem endProjug076 : pluckerUGFast 82 25 25 10 107 8 = (411238, 10853086) := by
  apply pluckerUGFast_of_chunk cMF_endProjug076 root_endProjug076 cm_endProjug076 rl_endProjug076
  rw [show 25 + 107 = 26 + 106 by decide, pluckerChunk_add, Nat.zero_add, endProjug076_0]
  rw [show 106 = 26 + 80 by decide, pluckerChunk_add, Nat.zero_add, endProjug076_1]
  rw [show 80 = 26 + 54 by decide, pluckerChunk_add, Nat.zero_add, endProjug076_2]
  rw [show 54 = 26 + 28 by decide, pluckerChunk_add, Nat.zero_add, endProjug076_3]
  rw [show 28 = 26 + 2 by decide, pluckerChunk_add, Nat.zero_add, endProjug076_4]
  exact endProjug076_5

theorem endProjug077 : pluckerUGFast 82 25 25 10 107 2 = (523246, 11189361) := w141ug052

theorem endProjstats042 : triStatsFast 111 32 32 13 = (26880, 1699950, 547260) := w141stats034

theorem endProjrank042 : triRankFastB 81 111 32 32 13 = 641164 := w141rank034

theorem endProjug078 : pluckerUGFast 111 32 32 13 143 22 = (920445, 40270701) := w141ug064

private def cML_endProjug079 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_endProjug079 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126, 138, 151, 164, 178, 192, 207, 222, 238, 254, 271]
private theorem cMF_endProjug079 : cFastB 32 32 13 143 32 32 = 280 := by decide +kernel
private theorem root_endProjug079 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_endProjug079 : buildCMid 32 32 13 143 (nmin (111 + 1) 32) 0 = cML_endProjug079 := by decide +kernel
private theorem rl_endProjug079 : buildRInf 3 280 200 1 = rIL_endProjug079 := by decide +kernel
private theorem endProjug079_0 : pluckerChunk 111 32 32 13 143 3 16 cML_endProjug079 rIL_endProjug079 280 26 149 0 0 = (167489, 978592) := by decide +kernel
private theorem endProjug079_1 : pluckerChunk 111 32 32 13 143 3 16 cML_endProjug079 rIL_endProjug079 280 26 123 167489 978592 = (750487, 8346028) := by decide +kernel
private theorem endProjug079_2 : pluckerChunk 111 32 32 13 143 3 16 cML_endProjug079 rIL_endProjug079 280 26 97 750487 8346028 = (1188286, 23635389) := by decide +kernel
private theorem endProjug079_3 : pluckerChunk 111 32 32 13 143 3 16 cML_endProjug079 rIL_endProjug079 280 26 71 1188286 23635389 = (1436820, 38598051) := by decide +kernel
private theorem endProjug079_4 : pluckerChunk 111 32 32 13 143 3 16 cML_endProjug079 rIL_endProjug079 280 26 45 1436820 38598051 = (1505870, 44339465) := by decide +kernel
private theorem endProjug079_5 : pluckerChunk 111 32 32 13 143 3 16 cML_endProjug079 rIL_endProjug079 280 26 19 1505870 44339465 = (1506334, 44387958) := by decide +kernel
private theorem endProjug079_6 : pluckerChunk 111 32 32 13 143 3 16 cML_endProjug079 rIL_endProjug079 280 19 0 1506334 44387958 = (1506334, 44387958) := by decide +kernel
theorem endProjug079 : pluckerUGFast 111 32 32 13 143 3 = (1506334, 44387958) := by
  apply pluckerUGFast_of_chunk cMF_endProjug079 root_endProjug079 cm_endProjug079 rl_endProjug079
  rw [show 32 + 143 = 26 + 149 by decide, pluckerChunk_add, Nat.zero_add, endProjug079_0]
  rw [show 149 = 26 + 123 by decide, pluckerChunk_add, Nat.zero_add, endProjug079_1]
  rw [show 123 = 26 + 97 by decide, pluckerChunk_add, Nat.zero_add, endProjug079_2]
  rw [show 97 = 26 + 71 by decide, pluckerChunk_add, Nat.zero_add, endProjug079_3]
  rw [show 71 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, endProjug079_4]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, endProjug079_5]
  exact endProjug079_6

theorem endProjstats043 : triStatsFast 140 39 39 16 = (49572, 3938696, 1234744) := by decide +kernel

private theorem endProjrank043_0 : triRankChunk 102 39 39 16 70 71 0 = 273595 := by decide +kernel
private theorem endProjrank043_1 : triRankChunk 102 39 39 16 70 1 273595 = 1491206 := by decide +kernel
private theorem endProjrank043_2 : triRankChunk 102 39 39 16 1 0 1491206 = 1491308 := by decide +kernel
theorem endProjrank043 : triRankFastB 102 140 39 39 16 = 1491308 := by
  apply triRankFastB_of_chunk
  rw [show 140 + 1 = 70 + 71 by decide, triRankChunk_add, Nat.zero_add, endProjrank043_0]
  rw [show 71 = 70 + 1 by decide, triRankChunk_add, Nat.zero_add, endProjrank043_1]
  exact endProjrank043_2

private def cML_endProjug080 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 288, 303, 317, 330, 342, 353, 363, 372, 380, 387, 393, 398, 402, 405, 407]
private def rIL_endProjug080 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243, 271, 300, 331, 363, 397]
private theorem cMF_endProjug080 : cFastB 39 39 16 179 39 39 = 408 := by decide +kernel
private theorem root_endProjug080 : Nat.sqrt 408 = 20 := by decide +kernel
private theorem cm_endProjug080 : buildCMid 39 39 16 179 (nmin (140 + 1) 39) 0 = cML_endProjug080 := by decide +kernel
private theorem rl_endProjug080 : buildRInf 23 408 200 1 = rIL_endProjug080 := by decide +kernel
private theorem endProjug080_0 : pluckerChunk 140 39 39 16 179 23 20 cML_endProjug080 rIL_endProjug080 408 26 192 0 0 = (183050, 4730060) := by decide +kernel
private theorem endProjug080_1 : pluckerChunk 140 39 39 16 179 23 20 cML_endProjug080 rIL_endProjug080 408 26 166 183050 4730060 = (1012014, 30788233) := by decide +kernel
private theorem endProjug080_2 : pluckerChunk 140 39 39 16 179 23 20 cML_endProjug080 rIL_endProjug080 408 26 140 1012014 30788233 = (1728522, 69070269) := by decide +kernel
private theorem endProjug080_3 : pluckerChunk 140 39 39 16 179 23 20 cML_endProjug080 rIL_endProjug080 408 26 114 1728522 69070269 = (2169222, 103929041) := by decide +kernel
private theorem endProjug080_4 : pluckerChunk 140 39 39 16 179 23 20 cML_endProjug080 rIL_endProjug080 408 26 88 2169222 103929041 = (2335899, 121218547) := by decide +kernel
private theorem endProjug080_5 : pluckerChunk 140 39 39 16 179 23 20 cML_endProjug080 rIL_endProjug080 408 26 62 2335899 121218547 = (2341584, 121936171) := by decide +kernel
private theorem endProjug080_6 : pluckerChunk 140 39 39 16 179 23 20 cML_endProjug080 rIL_endProjug080 408 26 36 2341584 121936171 = (2341584, 121936171) := by decide +kernel
private theorem endProjug080_7 : pluckerChunk 140 39 39 16 179 23 20 cML_endProjug080 rIL_endProjug080 408 26 10 2341584 121936171 = (2341584, 121936171) := by decide +kernel
private theorem endProjug080_8 : pluckerChunk 140 39 39 16 179 23 20 cML_endProjug080 rIL_endProjug080 408 10 0 2341584 121936171 = (2341584, 121936171) := by decide +kernel
theorem endProjug080 : pluckerUGFast 140 39 39 16 179 23 = (2341584, 121936171) := by
  apply pluckerUGFast_of_chunk cMF_endProjug080 root_endProjug080 cm_endProjug080 rl_endProjug080
  rw [show 39 + 179 = 26 + 192 by decide, pluckerChunk_add, Nat.zero_add, endProjug080_0]
  rw [show 192 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, endProjug080_1]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, endProjug080_2]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, endProjug080_3]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, endProjug080_4]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, endProjug080_5]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, endProjug080_6]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, endProjug080_7]
  exact endProjug080_8

private def cML_endProjug081 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 136, 153, 170, 187, 204, 221, 238, 255, 272, 288, 303, 317, 330, 342, 353, 363, 372, 380, 387, 393, 398, 402, 405, 407]
private def rIL_endProjug081 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268, 294, 321, 348, 376, 404]
private theorem cMF_endProjug081 : cFastB 39 39 16 179 39 39 = 408 := by decide +kernel
private theorem root_endProjug081 : Nat.sqrt 408 = 20 := by decide +kernel
private theorem cm_endProjug081 : buildCMid 39 39 16 179 (nmin (140 + 1) 39) 0 = cML_endProjug081 := by decide +kernel
private theorem rl_endProjug081 : buildRInf 16 408 200 1 = rIL_endProjug081 := by decide +kernel
private theorem endProjug081_0 : pluckerChunk 140 39 39 16 179 16 20 cML_endProjug081 rIL_endProjug081 408 26 192 0 0 = (195153, 3676413) := by decide +kernel
private theorem endProjug081_1 : pluckerChunk 140 39 39 16 179 16 20 cML_endProjug081 rIL_endProjug081 408 26 166 195153 3676413 = (1088358, 25444365) := by decide +kernel
private theorem endProjug081_2 : pluckerChunk 140 39 39 16 179 16 20 cML_endProjug081 rIL_endProjug081 408 26 140 1088358 25444365 = (1880682, 62144717) := by decide +kernel
private theorem endProjug081_3 : pluckerChunk 140 39 39 16 179 16 20 cML_endProjug081 rIL_endProjug081 408 26 114 1880682 62144717 = (2397198, 99364237) := by decide +kernel
private theorem endProjug081_4 : pluckerChunk 140 39 39 16 179 16 20 cML_endProjug081 rIL_endProjug081 408 26 88 2397198 99364237 = (2637987, 122768694) := by decide +kernel
private theorem endProjug081_5 : pluckerChunk 140 39 39 16 179 16 20 cML_endProjug081 rIL_endProjug081 408 26 62 2637987 122768694 = (2663592, 125824325) := by decide +kernel
private theorem endProjug081_6 : pluckerChunk 140 39 39 16 179 16 20 cML_endProjug081 rIL_endProjug081 408 26 36 2663592 125824325 = (2663592, 125824325) := by decide +kernel
private theorem endProjug081_7 : pluckerChunk 140 39 39 16 179 16 20 cML_endProjug081 rIL_endProjug081 408 26 10 2663592 125824325 = (2663592, 125824325) := by decide +kernel
private theorem endProjug081_8 : pluckerChunk 140 39 39 16 179 16 20 cML_endProjug081 rIL_endProjug081 408 10 0 2663592 125824325 = (2663592, 125824325) := by decide +kernel
theorem endProjug081 : pluckerUGFast 140 39 39 16 179 16 = (2663592, 125824325) := by
  apply pluckerUGFast_of_chunk cMF_endProjug081 root_endProjug081 cm_endProjug081 rl_endProjug081
  rw [show 39 + 179 = 26 + 192 by decide, pluckerChunk_add, Nat.zero_add, endProjug081_0]
  rw [show 192 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, endProjug081_1]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, endProjug081_2]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, endProjug081_3]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, endProjug081_4]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, endProjug081_5]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, endProjug081_6]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, endProjug081_7]
  exact endProjug081_8

private def cML_endProjug082 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 188, 200, 211, 221, 230, 238, 245, 251, 256, 260, 263, 265]
private def rIL_endProjug082 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265]
private theorem cMF_endProjug082 : cFastB 31 31 13 130 31 31 = 266 := by decide +kernel
private theorem root_endProjug082 : Nat.sqrt 266 = 16 := by decide +kernel
private theorem cm_endProjug082 : buildCMid 31 31 13 130 (nmin (99 + 1) 31) 0 = cML_endProjug082 := by decide +kernel
private theorem rl_endProjug082 : buildRInf 9 266 200 1 = rIL_endProjug082 := by decide +kernel
private theorem endProjug082_0 : pluckerChunk 99 31 31 13 130 9 16 cML_endProjug082 rIL_endProjug082 266 26 135 0 0 = (136367, 1615858) := by decide +kernel
private theorem endProjug082_1 : pluckerChunk 99 31 31 13 130 9 16 cML_endProjug082 rIL_endProjug082 266 26 109 136367 1615858 = (562412, 10419642) := by decide +kernel
private theorem endProjug082_2 : pluckerChunk 99 31 31 13 130 9 16 cML_endProjug082 rIL_endProjug082 266 26 83 562412 10419642 = (826806, 22334129) := by decide +kernel
private theorem endProjug082_3 : pluckerChunk 99 31 31 13 130 9 16 cML_endProjug082 rIL_endProjug082 266 26 57 826806 22334129 = (913770, 28317828) := by decide +kernel
private theorem endProjug082_4 : pluckerChunk 99 31 31 13 130 9 16 cML_endProjug082 rIL_endProjug082 266 26 31 913770 28317828 = (914872, 28417569) := by decide +kernel
private theorem endProjug082_5 : pluckerChunk 99 31 31 13 130 9 16 cML_endProjug082 rIL_endProjug082 266 26 5 914872 28417569 = (914872, 28417569) := by decide +kernel
private theorem endProjug082_6 : pluckerChunk 99 31 31 13 130 9 16 cML_endProjug082 rIL_endProjug082 266 5 0 914872 28417569 = (914872, 28417569) := by decide +kernel
theorem endProjug082 : pluckerUGFast 99 31 31 13 130 9 = (914872, 28417569) := by
  apply pluckerUGFast_of_chunk cMF_endProjug082 root_endProjug082 cm_endProjug082 rl_endProjug082
  rw [show 31 + 130 = 26 + 135 by decide, pluckerChunk_add, Nat.zero_add, endProjug082_0]
  rw [show 135 = 26 + 109 by decide, pluckerChunk_add, Nat.zero_add, endProjug082_1]
  rw [show 109 = 26 + 83 by decide, pluckerChunk_add, Nat.zero_add, endProjug082_2]
  rw [show 83 = 26 + 57 by decide, pluckerChunk_add, Nat.zero_add, endProjug082_3]
  rw [show 57 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, endProjug082_4]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, endProjug082_5]
  exact endProjug082_6

private def cML_endProjug083 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 80, 87, 93, 98, 102, 105, 107]
private def rIL_endProjug083 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102]
private theorem cMF_endProjug083 : cFastB 19 19 8 83 19 19 = 108 := by decide +kernel
private theorem root_endProjug083 : Nat.sqrt 108 = 10 := by decide +kernel
private theorem cm_endProjug083 : buildCMid 19 19 8 83 (nmin (64 + 1) 19) 0 = cML_endProjug083 := by decide +kernel
private theorem rl_endProjug083 : buildRInf 4 108 200 1 = rIL_endProjug083 := by decide +kernel
private theorem endProjug083_0 : pluckerChunk 64 19 19 8 83 4 10 cML_endProjug083 rIL_endProjug083 108 26 76 0 0 = (71986, 562973) := by decide +kernel
private theorem endProjug083_1 : pluckerChunk 64 19 19 8 83 4 10 cML_endProjug083 rIL_endProjug083 108 26 50 71986 562973 = (156117, 2561240) := by decide +kernel
private theorem endProjug083_2 : pluckerChunk 64 19 19 8 83 4 10 cML_endProjug083 rIL_endProjug083 108 26 24 156117 2561240 = (172356, 3291624) := by decide +kernel
private theorem endProjug083_3 : pluckerChunk 64 19 19 8 83 4 10 cML_endProjug083 rIL_endProjug083 108 24 0 172356 3291624 = (172356, 3291624) := by decide +kernel
theorem endProjug083 : pluckerUGFast 64 19 19 8 83 4 = (172356, 3291624) := by
  apply pluckerUGFast_of_chunk cMF_endProjug083 root_endProjug083 cm_endProjug083 rl_endProjug083
  rw [show 19 + 83 = 26 + 76 by decide, pluckerChunk_add, Nat.zero_add, endProjug083_0]
  rw [show 76 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, endProjug083_1]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, endProjug083_2]
  exact endProjug083_3


end Koala7039.Projection

end BundlePiece12

section BundlePiece13

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem endProjstats044 : triStatsFast 48 14 14 6 = (2646, 72429, 23436) := by decide +kernel

private theorem endProjrank044_0 : triRankChunk 35 14 14 6 49 0 0 = 27566 := by decide +kernel
theorem endProjrank044 : triRankFastB 35 48 14 14 6 = 27566 := by
  apply triRankFastB_of_chunk
  exact endProjrank044_0

private def cML_endProjug084 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 48, 53, 57, 60, 62]
private def rIL_endProjug084 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61]
private theorem cMF_endProjug084 : cFastB 14 14 6 62 14 14 = 63 := by decide +kernel
private theorem root_endProjug084 : Nat.sqrt 63 = 7 := by decide +kernel
private theorem cm_endProjug084 : buildCMid 14 14 6 62 (nmin (48 + 1) 14) 0 = cML_endProjug084 := by decide +kernel
private theorem rl_endProjug084 : buildRInf 1 63 200 1 = rIL_endProjug084 := by decide +kernel
private theorem endProjug084_0 : pluckerChunk 48 14 14 6 62 1 7 cML_endProjug084 rIL_endProjug084 63 26 50 0 0 = (38903, 224120) := by decide +kernel
private theorem endProjug084_1 : pluckerChunk 48 14 14 6 62 1 7 cML_endProjug084 rIL_endProjug084 63 26 24 38903 224120 = (65574, 817822) := by decide +kernel
private theorem endProjug084_2 : pluckerChunk 48 14 14 6 62 1 7 cML_endProjug084 rIL_endProjug084 63 24 0 65574 817822 = (66238, 844996) := by decide +kernel
theorem endProjug084 : pluckerUGFast 48 14 14 6 62 1 = (66238, 844996) := by
  apply pluckerUGFast_of_chunk cMF_endProjug084 root_endProjug084 cm_endProjug084 rl_endProjug084
  rw [show 14 + 62 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, endProjug084_0]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, endProjug084_1]
  exact endProjug084_2

private def cML_endProjug085 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 48, 53, 57, 60, 62]
private def rIL_endProjug085 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem cMF_endProjug085 : cFastB 14 14 6 62 14 14 = 63 := by decide +kernel
private theorem root_endProjug085 : Nat.sqrt 63 = 7 := by decide +kernel
private theorem cm_endProjug085 : buildCMid 14 14 6 62 (nmin (48 + 1) 14) 0 = cML_endProjug085 := by decide +kernel
private theorem rl_endProjug085 : buildRInf 0 63 200 1 = rIL_endProjug085 := by decide +kernel
private theorem endProjug085_0 : pluckerChunk 48 14 14 6 62 0 7 cML_endProjug085 rIL_endProjug085 63 26 50 0 0 = (40524, 175483) := by decide +kernel
private theorem endProjug085_1 : pluckerChunk 48 14 14 6 62 0 7 cML_endProjug085 rIL_endProjug085 63 26 24 40524 175483 = (71019, 794067) := by decide +kernel
private theorem endProjug085_2 : pluckerChunk 48 14 14 6 62 0 7 cML_endProjug085 rIL_endProjug085 63 24 0 71019 794067 = (72429, 849039) := by decide +kernel
theorem endProjug085 : pluckerUGFast 48 14 14 6 62 0 = (72429, 849039) := by
  apply pluckerUGFast_of_chunk cMF_endProjug085 root_endProjug085 cm_endProjug085 rl_endProjug085
  rw [show 14 + 62 = 26 + 50 by decide, pluckerChunk_add, Nat.zero_add, endProjug085_0]
  rw [show 50 = 26 + 24 by decide, pluckerChunk_add, Nat.zero_add, endProjug085_1]
  exact endProjug085_2

theorem endProjstats045 : triStatsFast 41 12 12 5 = (1728, 40412, 13036) := by decide +kernel

private theorem endProjrank045_0 : triRankChunk 30 12 12 5 42 0 0 = 15555 := by decide +kernel
theorem endProjrank045 : triRankFastB 30 41 12 12 5 = 15555 := by
  apply triRankFastB_of_chunk
  exact endProjrank045_0

private def cML_endProjug086 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 38, 42, 45, 47]
private def rIL_endProjug086 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_endProjug086 : cFastB 12 12 5 53 12 12 = 48 := by decide +kernel
private theorem root_endProjug086 : Nat.sqrt 48 = 6 := by decide +kernel
private theorem cm_endProjug086 : buildCMid 12 12 5 53 (nmin (41 + 1) 12) 0 = cML_endProjug086 := by decide +kernel
private theorem rl_endProjug086 : buildRInf 0 48 200 1 = rIL_endProjug086 := by decide +kernel
private theorem endProjug086_0 : pluckerChunk 41 12 12 5 53 0 6 cML_endProjug086 rIL_endProjug086 48 26 39 0 0 = (27168, 134759) := by decide +kernel
private theorem endProjug086_1 : pluckerChunk 41 12 12 5 53 0 6 cML_endProjug086 rIL_endProjug086 48 26 13 27168 134759 = (40406, 408339) := by decide +kernel
private theorem endProjug086_2 : pluckerChunk 41 12 12 5 53 0 6 cML_endProjug086 rIL_endProjug086 48 13 0 40406 408339 = (40412, 408578) := by decide +kernel
theorem endProjug086 : pluckerUGFast 41 12 12 5 53 0 = (40412, 408578) := by
  apply pluckerUGFast_of_chunk cMF_endProjug086 root_endProjug086 cm_endProjug086 rl_endProjug086
  rw [show 12 + 53 = 26 + 39 by decide, pluckerChunk_add, Nat.zero_add, endProjug086_0]
  rw [show 39 = 26 + 13 by decide, pluckerChunk_add, Nat.zero_add, endProjug086_1]
  exact endProjug086_2

theorem endProjstats046 : triStatsFast 85 24 24 9 = (11840, 571880, 178430) := w141stats047

theorem endProjrank046 : triRankFastB 62 85 24 24 9 = 217615 := w141rank047

private def cML_endProjug087 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_endProjug087 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147]
private theorem cMF_endProjug087 : cFastB 24 24 9 109 24 24 = 160 := by decide +kernel
private theorem root_endProjug087 : Nat.sqrt 160 = 12 := by decide +kernel
private theorem cm_endProjug087 : buildCMid 24 24 9 109 (nmin (85 + 1) 24) 0 = cML_endProjug087 := by decide +kernel
private theorem rl_endProjug087 : buildRInf 16 160 200 1 = rIL_endProjug087 := by decide +kernel
private theorem endProjug087_0 : pluckerChunk 85 24 24 9 109 16 12 cML_endProjug087 rIL_endProjug087 160 26 107 0 0 = (97407, 1853930) := by decide +kernel
private theorem endProjug087_1 : pluckerChunk 85 24 24 9 109 16 12 cML_endProjug087 rIL_endProjug087 160 26 81 97407 1853930 = (262689, 7319884) := by decide +kernel
private theorem endProjug087_2 : pluckerChunk 85 24 24 9 109 16 12 cML_endProjug087 rIL_endProjug087 160 26 55 262689 7319884 = (320221, 10592118) := by decide +kernel
private theorem endProjug087_3 : pluckerChunk 85 24 24 9 109 16 12 cML_endProjug087 rIL_endProjug087 160 26 29 320221 10592118 = (320797, 10637052) := by decide +kernel
private theorem endProjug087_4 : pluckerChunk 85 24 24 9 109 16 12 cML_endProjug087 rIL_endProjug087 160 26 3 320797 10637052 = (320797, 10637052) := by decide +kernel
private theorem endProjug087_5 : pluckerChunk 85 24 24 9 109 16 12 cML_endProjug087 rIL_endProjug087 160 3 0 320797 10637052 = (320797, 10637052) := by decide +kernel
theorem endProjug087 : pluckerUGFast 85 24 24 9 109 16 = (320797, 10637052) := by
  apply pluckerUGFast_of_chunk cMF_endProjug087 root_endProjug087 cm_endProjug087 rl_endProjug087
  rw [show 24 + 109 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, endProjug087_0]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, endProjug087_1]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, endProjug087_2]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, endProjug087_3]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, endProjug087_4]
  exact endProjug087_5

private def cML_endProjug088 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 124, 132, 139, 145, 150, 154, 157, 159]
private def rIL_endProjug088 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153]
private theorem cMF_endProjug088 : cFastB 24 24 9 109 24 24 = 160 := by decide +kernel
private theorem root_endProjug088 : Nat.sqrt 160 = 12 := by decide +kernel
private theorem cm_endProjug088 : buildCMid 24 24 9 109 (nmin (85 + 1) 24) 0 = cML_endProjug088 := by decide +kernel
private theorem rl_endProjug088 : buildRInf 1 160 200 1 = rIL_endProjug088 := by decide +kernel
private theorem endProjug088_0 : pluckerChunk 85 24 24 9 109 1 12 cML_endProjug088 rIL_endProjug088 160 26 107 0 0 = (122816, 484900) := by decide +kernel
private theorem endProjug088_1 : pluckerChunk 85 24 24 9 109 1 12 cML_endProjug088 rIL_endProjug088 160 26 81 122816 484900 = (366380, 4070321) := by decide +kernel
private theorem endProjug088_2 : pluckerChunk 85 24 24 9 109 1 12 cML_endProjug088 rIL_endProjug088 160 26 55 366380 4070321 = (504986, 9467765) := by decide +kernel
private theorem endProjug088_3 : pluckerChunk 85 24 24 9 109 1 12 cML_endProjug088 rIL_endProjug088 160 26 29 504986 9467765 = (540587, 11649105) := by decide +kernel
private theorem endProjug088_4 : pluckerChunk 85 24 24 9 109 1 12 cML_endProjug088 rIL_endProjug088 160 26 3 540587 11649105 = (540620, 11651825) := by decide +kernel
private theorem endProjug088_5 : pluckerChunk 85 24 24 9 109 1 12 cML_endProjug088 rIL_endProjug088 160 3 0 540620 11651825 = (540620, 11651825) := by decide +kernel
theorem endProjug088 : pluckerUGFast 85 24 24 9 109 1 = (540620, 11651825) := by
  apply pluckerUGFast_of_chunk cMF_endProjug088 root_endProjug088 cm_endProjug088 rl_endProjug088
  rw [show 24 + 109 = 26 + 107 by decide, pluckerChunk_add, Nat.zero_add, endProjug088_0]
  rw [show 107 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, endProjug088_1]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, endProjug088_2]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, endProjug088_3]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, endProjug088_4]
  exact endProjug088_5

theorem endProjstats047 : triStatsFast 63 19 19 7 = (5668, 204464, 67104) := w141stats033

theorem endProjrank047 : triRankFastB 46 63 19 19 7 = 76935 := w141rank033


end Koala7039.Projection

end BundlePiece13

section BundlePiece14

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private def cML_endProjug089 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 83, 89, 94, 98, 101, 103]
private def rIL_endProjug089 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102]
private theorem cMF_endProjug089 : cFastB 19 19 7 82 19 19 = 104 := by decide +kernel
private theorem root_endProjug089 : Nat.sqrt 104 = 10 := by decide +kernel
private theorem cm_endProjug089 : buildCMid 19 19 7 82 (nmin (63 + 1) 19) 0 = cML_endProjug089 := by decide +kernel
private theorem rl_endProjug089 : buildRInf 8 104 200 1 = rIL_endProjug089 := by decide +kernel
private theorem endProjug089_0 : pluckerChunk 63 19 19 7 82 8 10 cML_endProjug089 rIL_endProjug089 104 26 75 0 0 = (62714, 759445) := by decide +kernel
private theorem endProjug089_1 : pluckerChunk 63 19 19 7 82 8 10 cML_endProjug089 rIL_endProjug089 104 26 49 62714 759445 = (127324, 2599569) := by decide +kernel
private theorem endProjug089_2 : pluckerChunk 63 19 19 7 82 8 10 cML_endProjug089 rIL_endProjug089 104 26 23 127324 2599569 = (133910, 2919481) := by decide +kernel
private theorem endProjug089_3 : pluckerChunk 63 19 19 7 82 8 10 cML_endProjug089 rIL_endProjug089 104 23 0 133910 2919481 = (133910, 2919481) := by decide +kernel
theorem endProjug089 : pluckerUGFast 63 19 19 7 82 8 = (133910, 2919481) := by
  apply pluckerUGFast_of_chunk cMF_endProjug089 root_endProjug089 cm_endProjug089 rl_endProjug089
  rw [show 19 + 82 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, endProjug089_0]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, endProjug089_1]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, endProjug089_2]
  exact endProjug089_3

theorem endProjug090 : pluckerUGFast 63 19 19 7 82 1 = (190095, 3064835) := w141ug063

private def cML_endProjug091 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_endProjug091 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76]
private theorem cMF_endProjug091 : cFastB 16 16 6 69 16 16 = 77 := by decide +kernel
private theorem root_endProjug091 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_endProjug091 : buildCMid 16 16 6 69 (nmin (53 + 1) 16) 0 = cML_endProjug091 := by decide +kernel
private theorem rl_endProjug091 : buildRInf 5 77 200 1 = rIL_endProjug091 := by decide +kernel
private theorem endProjug091_0 : pluckerChunk 53 16 16 6 69 5 8 cML_endProjug091 rIL_endProjug091 77 26 59 0 0 = (44418, 440054) := by decide +kernel
private theorem endProjug091_1 : pluckerChunk 53 16 16 6 69 5 8 cML_endProjug091 rIL_endProjug091 77 26 33 44418 440054 = (76479, 1295813) := by decide +kernel
private theorem endProjug091_2 : pluckerChunk 53 16 16 6 69 5 8 cML_endProjug091 rIL_endProjug091 77 26 7 76479 1295813 = (77077, 1323375) := by decide +kernel
private theorem endProjug091_3 : pluckerChunk 53 16 16 6 69 5 8 cML_endProjug091 rIL_endProjug091 77 7 0 77077 1323375 = (77077, 1323375) := by decide +kernel
theorem endProjug091 : pluckerUGFast 53 16 16 6 69 5 = (77077, 1323375) := by
  apply pluckerUGFast_of_chunk cMF_endProjug091 root_endProjug091 cm_endProjug091 rl_endProjug091
  rw [show 16 + 69 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, endProjug091_0]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, endProjug091_1]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, endProjug091_2]
  exact endProjug091_3

theorem endProjug092 : pluckerUGFast 53 16 16 6 69 0 = (107360, 1371795) := w141ug123

theorem endProjstats048 : triStatsFast 105 31 31 12 = (23530, 1411540, 460668) := by decide +kernel

private theorem endProjrank048_0 : triRankChunk 77 31 31 12 70 36 0 = 253340 := by decide +kernel
private theorem endProjrank048_1 : triRankChunk 77 31 31 12 36 0 253340 = 535310 := by decide +kernel
theorem endProjrank048 : triRankFastB 77 105 31 31 12 = 535310 := by
  apply triRankFastB_of_chunk
  rw [show 105 + 1 = 70 + 36 by decide, triRankChunk_add, Nat.zero_add, endProjrank048_0]
  exact endProjrank048_1

private def cML_endProjug093 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 194, 205, 215, 224, 232, 239, 245, 250, 254, 257, 259]
private def rIL_endProjug093 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 243]
private theorem cMF_endProjug093 : cFastB 31 31 12 136 31 31 = 260 := by decide +kernel
private theorem root_endProjug093 : Nat.sqrt 260 = 16 := by decide +kernel
private theorem cm_endProjug093 : buildCMid 31 31 12 136 (nmin (105 + 1) 31) 0 = cML_endProjug093 := by decide +kernel
private theorem rl_endProjug093 : buildRInf 21 260 200 1 = rIL_endProjug093 := by decide +kernel
private theorem endProjug093_0 : pluckerChunk 105 31 31 12 136 21 16 cML_endProjug093 rIL_endProjug093 260 26 141 0 0 = (125993, 3005218) := by decide +kernel
private theorem endProjug093_1 : pluckerChunk 105 31 31 12 136 21 16 cML_endProjug093 rIL_endProjug093 260 26 115 125993 3005218 = (499771, 15410599) := by decide +kernel
private theorem endProjug093_2 : pluckerChunk 105 31 31 12 136 21 16 cML_endProjug093 rIL_endProjug093 260 26 89 499771 15410599 = (712087, 27669755) := by decide +kernel
private theorem endProjug093_3 : pluckerChunk 105 31 31 12 136 21 16 cML_endProjug093 rIL_endProjug093 260 26 63 712087 27669755 = (758632, 31403293) := by decide +kernel
private theorem endProjug093_4 : pluckerChunk 105 31 31 12 136 21 16 cML_endProjug093 rIL_endProjug093 260 26 37 758632 31403293 = (758632, 31403293) := by decide +kernel
private theorem endProjug093_5 : pluckerChunk 105 31 31 12 136 21 16 cML_endProjug093 rIL_endProjug093 260 26 11 758632 31403293 = (758632, 31403293) := by decide +kernel
private theorem endProjug093_6 : pluckerChunk 105 31 31 12 136 21 16 cML_endProjug093 rIL_endProjug093 260 11 0 758632 31403293 = (758632, 31403293) := by decide +kernel
theorem endProjug093 : pluckerUGFast 105 31 31 12 136 21 = (758632, 31403293) := by
  apply pluckerUGFast_of_chunk cMF_endProjug093 root_endProjug093 cm_endProjug093 rl_endProjug093
  rw [show 31 + 136 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, endProjug093_0]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, endProjug093_1]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, endProjug093_2]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, endProjug093_3]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, endProjug093_4]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, endProjug093_5]
  exact endProjug093_6

private def cML_endProjug094 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 194, 205, 215, 224, 232, 239, 245, 250, 254, 257, 259]
private def rIL_endProjug094 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63, 72, 81, 91, 101, 112, 123, 135, 147, 160, 173, 187, 201, 216, 231, 247]
private theorem cMF_endProjug094 : cFastB 31 31 12 136 31 31 = 260 := by decide +kernel
private theorem root_endProjug094 : Nat.sqrt 260 = 16 := by decide +kernel
private theorem cm_endProjug094 : buildCMid 31 31 12 136 (nmin (105 + 1) 31) 0 = cML_endProjug094 := by decide +kernel
private theorem rl_endProjug094 : buildRInf 2 260 200 1 = rIL_endProjug094 := by decide +kernel
private theorem endProjug094_0 : pluckerChunk 105 31 31 12 136 2 16 cML_endProjug094 rIL_endProjug094 260 26 141 0 0 = (158844, 769488) := by decide +kernel
private theorem endProjug094_1 : pluckerChunk 105 31 31 12 136 2 16 cML_endProjug094 rIL_endProjug094 260 26 115 158844 769488 = (675489, 6860628) := by decide +kernel
private theorem endProjug094_2 : pluckerChunk 105 31 31 12 136 2 16 cML_endProjug094 rIL_endProjug094 260 26 89 675489 6860628 = (1050628, 19601435) := by decide +kernel
private theorem endProjug094_3 : pluckerChunk 105 31 31 12 136 2 16 cML_endProjug094 rIL_endProjug094 260 26 63 1050628 19601435 = (1250022, 31373403) := by decide +kernel
private theorem endProjug094_4 : pluckerChunk 105 31 31 12 136 2 16 cML_endProjug094 rIL_endProjug094 260 26 37 1250022 31373403 = (1291921, 34768914) := by decide +kernel
private theorem endProjug094_5 : pluckerChunk 105 31 31 12 136 2 16 cML_endProjug094 rIL_endProjug094 260 26 11 1291921 34768914 = (1291921, 34768914) := by decide +kernel
private theorem endProjug094_6 : pluckerChunk 105 31 31 12 136 2 16 cML_endProjug094 rIL_endProjug094 260 11 0 1291921 34768914 = (1291921, 34768914) := by decide +kernel
theorem endProjug094 : pluckerUGFast 105 31 31 12 136 2 = (1291921, 34768914) := by
  apply pluckerUGFast_of_chunk cMF_endProjug094 root_endProjug094 cm_endProjug094 rl_endProjug094
  rw [show 31 + 136 = 26 + 141 by decide, pluckerChunk_add, Nat.zero_add, endProjug094_0]
  rw [show 141 = 26 + 115 by decide, pluckerChunk_add, Nat.zero_add, endProjug094_1]
  rw [show 115 = 26 + 89 by decide, pluckerChunk_add, Nat.zero_add, endProjug094_2]
  rw [show 89 = 26 + 63 by decide, pluckerChunk_add, Nat.zero_add, endProjug094_3]
  rw [show 63 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, endProjug094_4]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, endProjug094_5]
  exact endProjug094_6

theorem endProjstats049 : triStatsFast 102 32 32 14 = (24795, 1455970, 507695) := w141stats030

theorem endProjrank049 : triRankFastB 75 102 32 32 14 = 545544 := w141rank030

private def cML_endProjug095 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_endProjug095 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192, 217, 242, 268]
private theorem cMF_endProjug095 : cFastB 32 32 14 134 32 32 = 285 := by decide +kernel
private theorem root_endProjug095 : Nat.sqrt 285 = 16 := by decide +kernel
private theorem cm_endProjug095 : buildCMid 32 32 14 134 (nmin (102 + 1) 32) 0 = cML_endProjug095 := by decide +kernel
private theorem rl_endProjug095 : buildRInf 16 285 200 1 = rIL_endProjug095 := by decide +kernel
private theorem endProjug095_0 : pluckerChunk 102 32 32 14 134 16 16 cML_endProjug095 rIL_endProjug095 285 26 140 0 0 = (129451, 2440311) := by decide +kernel
private theorem endProjug095_1 : pluckerChunk 102 32 32 14 134 16 16 cML_endProjug095 rIL_endProjug095 285 26 114 129451 2440311 = (550354, 13998128) := by decide +kernel
private theorem endProjug095_2 : pluckerChunk 102 32 32 14 134 16 16 cML_endProjug095 rIL_endProjug095 285 26 88 550354 13998128 = (802333, 27034736) := by decide +kernel
private theorem endProjug095_3 : pluckerChunk 102 32 32 14 134 16 16 cML_endProjug095 rIL_endProjug095 285 26 62 802333 27034736 = (868213, 31961989) := by decide +kernel
private theorem endProjug095_4 : pluckerChunk 102 32 32 14 134 16 16 cML_endProjug095 rIL_endProjug095 285 26 36 868213 31961989 = (868230, 31963687) := by decide +kernel
private theorem endProjug095_5 : pluckerChunk 102 32 32 14 134 16 16 cML_endProjug095 rIL_endProjug095 285 26 10 868230 31963687 = (868230, 31963687) := by decide +kernel
private theorem endProjug095_6 : pluckerChunk 102 32 32 14 134 16 16 cML_endProjug095 rIL_endProjug095 285 10 0 868230 31963687 = (868230, 31963687) := by decide +kernel
theorem endProjug095 : pluckerUGFast 102 32 32 14 134 16 = (868230, 31963687) := by
  apply pluckerUGFast_of_chunk cMF_endProjug095 root_endProjug095 cm_endProjug095 rl_endProjug095
  rw [show 32 + 134 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, endProjug095_0]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, endProjug095_1]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, endProjug095_2]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, endProjug095_3]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, endProjug095_4]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, endProjug095_5]
  exact endProjug095_6

private def cML_endProjug096 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 120, 135, 150, 165, 180, 194, 207, 219, 230, 240, 249, 257, 264, 270, 275, 279, 282, 284]
private def rIL_endProjug096 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141, 153, 166, 179, 193, 207, 222, 237, 253, 269]
private theorem cMF_endProjug096 : cFastB 32 32 14 134 32 32 = 285 := by decide +kernel
private theorem root_endProjug096 : Nat.sqrt 285 = 16 := by decide +kernel
private theorem cm_endProjug096 : buildCMid 32 32 14 134 (nmin (102 + 1) 32) 0 = cML_endProjug096 := by decide +kernel
private theorem rl_endProjug096 : buildRInf 1 285 200 1 = rIL_endProjug096 := by decide +kernel
private theorem endProjug096_0 : pluckerChunk 102 32 32 14 134 1 16 cML_endProjug096 rIL_endProjug096 285 26 140 0 0 = (155386, 597456) := by decide +kernel
private theorem endProjug096_1 : pluckerChunk 102 32 32 14 134 1 16 cML_endProjug096 rIL_endProjug096 285 26 114 155386 597456 = (705695, 5883094) := by decide +kernel
private theorem endProjug096_2 : pluckerChunk 102 32 32 14 134 1 16 cML_endProjug096 rIL_endProjug096 285 26 88 705695 5883094 = (1119313, 18327013) := by decide +kernel
private theorem endProjug096_3 : pluckerChunk 102 32 32 14 134 1 16 cML_endProjug096 rIL_endProjug096 285 26 62 1119313 18327013 = (1340513, 30508103) := by decide +kernel
private theorem endProjug096_4 : pluckerChunk 102 32 32 14 134 1 16 cML_endProjug096 rIL_endProjug096 285 26 36 1340513 30508103 = (1389497, 34286589) := by decide +kernel
private theorem endProjug096_5 : pluckerChunk 102 32 32 14 134 1 16 cML_endProjug096 rIL_endProjug096 285 26 10 1389497 34286589 = (1389513, 34288188) := by decide +kernel
private theorem endProjug096_6 : pluckerChunk 102 32 32 14 134 1 16 cML_endProjug096 rIL_endProjug096 285 10 0 1389513 34288188 = (1389513, 34288188) := by decide +kernel
theorem endProjug096 : pluckerUGFast 102 32 32 14 134 1 = (1389513, 34288188) := by
  apply pluckerUGFast_of_chunk cMF_endProjug096 root_endProjug096 cm_endProjug096 rl_endProjug096
  rw [show 32 + 134 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, endProjug096_0]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, endProjug096_1]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, endProjug096_2]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, endProjug096_3]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, endProjug096_4]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, endProjug096_5]
  exact endProjug096_6

theorem endProjstats050 : triStatsFast 71 21 21 8 = (7749, 314328, 102093) := w141stats038


end Koala7039.Projection

end BundlePiece14

section BundlePiece15

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem endProjrank050 : triRankFastB 52 71 21 21 8 = 119474 := w141rank038

private def cML_endProjug097 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_endProjug097 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124]
private theorem cMF_endProjug097 : cFastB 21 21 8 92 21 21 = 126 := by decide +kernel
private theorem root_endProjug097 : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_endProjug097 : buildCMid 21 21 8 92 (nmin (71 + 1) 21) 0 = cML_endProjug097 := by decide +kernel
private theorem rl_endProjug097 : buildRInf 5 126 200 1 = rIL_endProjug097 := by decide +kernel
private theorem endProjug097_0 : pluckerChunk 71 21 21 8 92 5 11 cML_endProjug097 rIL_endProjug097 126 26 87 0 0 = (86090, 728195) := by decide +kernel
private theorem endProjug097_1 : pluckerChunk 71 21 21 8 92 5 11 cML_endProjug097 rIL_endProjug097 126 26 61 86090 728195 = (205356, 3551589) := by decide +kernel
private theorem endProjug097_2 : pluckerChunk 71 21 21 8 92 5 11 cML_endProjug097 rIL_endProjug097 126 26 35 205356 3551589 = (240694, 5198183) := by decide +kernel
private theorem endProjug097_3 : pluckerChunk 71 21 21 8 92 5 11 cML_endProjug097 rIL_endProjug097 126 26 9 240694 5198183 = (240757, 5202448) := by decide +kernel
private theorem endProjug097_4 : pluckerChunk 71 21 21 8 92 5 11 cML_endProjug097 rIL_endProjug097 126 9 0 240757 5202448 = (240757, 5202448) := by decide +kernel
theorem endProjug097 : pluckerUGFast 71 21 21 8 92 5 = (240757, 5202448) := by
  apply pluckerUGFast_of_chunk cMF_endProjug097 root_endProjug097 cm_endProjug097 rl_endProjug097
  rw [show 21 + 92 = 26 + 87 by decide, pluckerChunk_add, Nat.zero_add, endProjug097_0]
  rw [show 87 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, endProjug097_1]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, endProjug097_2]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, endProjug097_3]
  exact endProjug097_4

theorem endProjug098 : pluckerUGFast 71 21 21 8 92 0 = (313918, 5326452) := w141ug074

theorem endProjstats051 : triStatsFast 49 14 14 5 = (2580, 71905, 22335) := by decide +kernel

private theorem endProjrank051_0 : triRankChunk 36 14 14 5 50 0 0 = 28020 := by decide +kernel
theorem endProjrank051 : triRankFastB 36 49 14 14 5 = 28020 := by
  apply triRankFastB_of_chunk
  exact endProjrank051_0

private def cML_endProjug099 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_endProjug099 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53]
private theorem cMF_endProjug099 : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem root_endProjug099 : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_endProjug099 : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_endProjug099 := by decide +kernel
private theorem rl_endProjug099 : buildRInf 1 60 200 1 = rIL_endProjug099 := by decide +kernel
private theorem endProjug099_0 : pluckerChunk 49 14 14 5 63 1 7 cML_endProjug099 rIL_endProjug099 60 26 51 0 0 = (38402, 225891) := by decide +kernel
private theorem endProjug099_1 : pluckerChunk 49 14 14 5 63 1 7 cML_endProjug099 rIL_endProjug099 60 26 25 38402 225891 = (64963, 828344) := by decide +kernel
private theorem endProjug099_2 : pluckerChunk 49 14 14 5 63 1 7 cML_endProjug099 rIL_endProjug099 60 25 0 64963 828344 = (65757, 861247) := by decide +kernel
theorem endProjug099 : pluckerUGFast 49 14 14 5 63 1 = (65757, 861247) := by
  apply pluckerUGFast_of_chunk cMF_endProjug099 root_endProjug099 cm_endProjug099 rl_endProjug099
  rw [show 14 + 63 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, endProjug099_0]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, endProjug099_1]
  exact endProjug099_2

private def cML_endProjug100 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_endProjug100 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56]
private theorem cMF_endProjug100 : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem root_endProjug100 : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_endProjug100 : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_endProjug100 := by decide +kernel
private theorem rl_endProjug100 : buildRInf 0 60 200 1 = rIL_endProjug100 := by decide +kernel
private theorem endProjug100_0 : pluckerChunk 49 14 14 5 63 0 7 cML_endProjug100 rIL_endProjug100 60 26 51 0 0 = (39963, 177812) := by decide +kernel
private theorem endProjug100_1 : pluckerChunk 49 14 14 5 63 0 7 cML_endProjug100 rIL_endProjug100 60 26 25 39963 177812 = (70178, 802479) := by decide +kernel
private theorem endProjug100_2 : pluckerChunk 49 14 14 5 63 0 7 cML_endProjug100 rIL_endProjug100 60 25 0 70178 802479 = (71782, 865907) := by decide +kernel
theorem endProjug100 : pluckerUGFast 49 14 14 5 63 0 = (71782, 865907) := by
  apply pluckerUGFast_of_chunk cMF_endProjug100 root_endProjug100 cm_endProjug100 rl_endProjug100
  rw [show 14 + 63 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, endProjug100_0]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, endProjug100_1]
  exact endProjug100_2

theorem endProjstats052 : triStatsFast 41 11 11 4 = (1460, 33800, 9930) := by decide +kernel

private theorem endProjrank052_0 : triRankChunk 30 11 11 4 42 0 0 = 13330 := by decide +kernel
theorem endProjrank052 : triRankFastB 30 41 11 11 4 = 13330 := by
  apply triRankFastB_of_chunk
  exact endProjrank052_0

private def cML_endProjug101 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 34, 37, 39]
private def rIL_endProjug101 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36]
private theorem cMF_endProjug101 : cFastB 11 11 4 52 11 11 = 40 := by decide +kernel
private theorem root_endProjug101 : Nat.sqrt 40 = 6 := by decide +kernel
private theorem cm_endProjug101 : buildCMid 11 11 4 52 (nmin (41 + 1) 11) 0 = cML_endProjug101 := by decide +kernel
private theorem rl_endProjug101 : buildRInf 0 40 200 1 = rIL_endProjug101 := by decide +kernel
private theorem endProjug101_0 : pluckerChunk 41 11 11 4 52 0 6 cML_endProjug101 rIL_endProjug101 40 26 37 0 0 = (23491, 127342) := by decide +kernel
private theorem endProjug101_1 : pluckerChunk 41 11 11 4 52 0 6 cML_endProjug101 rIL_endProjug101 40 26 11 23491 127342 = (33765, 350227) := by decide +kernel
private theorem endProjug101_2 : pluckerChunk 41 11 11 4 52 0 6 cML_endProjug101 rIL_endProjug101 40 11 0 33765 350227 = (33765, 350227) := by decide +kernel
theorem endProjug101 : pluckerUGFast 41 11 11 4 52 0 = (33765, 350227) := by
  apply pluckerUGFast_of_chunk cMF_endProjug101 root_endProjug101 cm_endProjug101 rl_endProjug101
  rw [show 11 + 52 = 26 + 37 by decide, pluckerChunk_add, Nat.zero_add, endProjug101_0]
  rw [show 37 = 26 + 11 by decide, pluckerChunk_add, Nat.zero_add, endProjug101_1]
  exact endProjug101_2

theorem endProjstats053 : triStatsFast 81 23 23 8 = (10152, 467520, 144876) := by decide +kernel

private theorem endProjrank053_0 : triRankChunk 59 23 23 8 70 12 0 = 159312 := by decide +kernel
private theorem endProjrank053_1 : triRankChunk 59 23 23 8 12 0 159312 = 177300 := by decide +kernel
theorem endProjrank053 : triRankFastB 59 81 23 23 8 = 177300 := by
  apply triRankFastB_of_chunk
  rw [show 81 + 1 = 70 + 12 by decide, triRankChunk_add, Nat.zero_add, endProjrank053_0]
  exact endProjrank053_1

private def cML_endProjug102 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_endProjug102 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127]
private theorem cMF_endProjug102 : cFastB 23 23 8 104 23 23 = 144 := by decide +kernel
private theorem root_endProjug102 : Nat.sqrt 144 = 12 := by decide +kernel
private theorem cm_endProjug102 : buildCMid 23 23 8 104 (nmin (81 + 1) 23) 0 = cML_endProjug102 := by decide +kernel
private theorem rl_endProjug102 : buildRInf 15 144 200 1 = rIL_endProjug102 := by decide +kernel
private theorem endProjug102_0 : pluckerChunk 81 23 23 8 104 15 12 cML_endProjug102 rIL_endProjug102 144 26 101 0 0 = (89352, 1629689) := by decide +kernel
private theorem endProjug102_1 : pluckerChunk 81 23 23 8 104 15 12 cML_endProjug102 rIL_endProjug102 144 26 75 89352 1629689 = (224968, 6099479) := by decide +kernel
private theorem endProjug102_2 : pluckerChunk 81 23 23 8 104 15 12 cML_endProjug102 rIL_endProjug102 144 26 49 224968 6099479 = (264536, 8315178) := by decide +kernel
private theorem endProjug102_3 : pluckerChunk 81 23 23 8 104 15 12 cML_endProjug102 rIL_endProjug102 144 26 23 264536 8315178 = (264553, 8316519) := by decide +kernel
private theorem endProjug102_4 : pluckerChunk 81 23 23 8 104 15 12 cML_endProjug102 rIL_endProjug102 144 23 0 264553 8316519 = (264553, 8316519) := by decide +kernel
theorem endProjug102 : pluckerUGFast 81 23 23 8 104 15 = (264553, 8316519) := by
  apply pluckerUGFast_of_chunk cMF_endProjug102 root_endProjug102 cm_endProjug102 rl_endProjug102
  rw [show 23 + 104 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, endProjug102_0]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, endProjug102_1]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, endProjug102_2]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, endProjug102_3]
  exact endProjug102_4


end Koala7039.Projection

end BundlePiece15

section BundlePiece16

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private def cML_endProjug103 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 116, 123, 129, 134, 138, 141, 143]
private def rIL_endProjug103 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53, 61, 69, 78, 87, 97, 107, 118, 129, 141]
private theorem cMF_endProjug103 : cFastB 23 23 8 104 23 23 = 144 := by decide +kernel
private theorem root_endProjug103 : Nat.sqrt 144 = 12 := by decide +kernel
private theorem cm_endProjug103 : buildCMid 23 23 8 104 (nmin (81 + 1) 23) 0 = cML_endProjug103 := by decide +kernel
private theorem rl_endProjug103 : buildRInf 1 144 200 1 = rIL_endProjug103 := by decide +kernel
private theorem endProjug103_0 : pluckerChunk 81 23 23 8 104 1 12 cML_endProjug103 rIL_endProjug103 144 26 101 0 0 = (112485, 457703) := by decide +kernel
private theorem endProjug103_1 : pluckerChunk 81 23 23 8 104 1 12 cML_endProjug103 rIL_endProjug103 144 26 75 112485 457703 = (314404, 3632348) := by decide +kernel
private theorem endProjug103_2 : pluckerChunk 81 23 23 8 104 1 12 cML_endProjug103 rIL_endProjug103 144 26 49 314404 3632348 = (421004, 7898896) := by decide +kernel
private theorem endProjug103_3 : pluckerChunk 81 23 23 8 104 1 12 cML_endProjug103 rIL_endProjug103 144 26 23 421004 7898896 = (440330, 9081902) := by decide +kernel
private theorem endProjug103_4 : pluckerChunk 81 23 23 8 104 1 12 cML_endProjug103 rIL_endProjug103 144 23 0 440330 9081902 = (440330, 9081902) := by decide +kernel
theorem endProjug103 : pluckerUGFast 81 23 23 8 104 1 = (440330, 9081902) := by
  apply pluckerUGFast_of_chunk cMF_endProjug103 root_endProjug103 cm_endProjug103 rl_endProjug103
  rw [show 23 + 104 = 26 + 101 by decide, pluckerChunk_add, Nat.zero_add, endProjug103_0]
  rw [show 101 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, endProjug103_1]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, endProjug103_2]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, endProjug103_3]
  exact endProjug103_4

theorem endProjstats054 : triStatsFast 45 13 13 5 = (2133, 54666, 17297) := by decide +kernel

private theorem endProjrank054_0 : triRankChunk 33 13 13 5 46 0 0 = 21180 := by decide +kernel
theorem endProjrank054 : triRankFastB 33 45 13 13 5 = 21180 := by
  apply triRankFastB_of_chunk
  exact endProjrank054_0

private def cML_endProjug104 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_endProjug104 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_endProjug104 : cFastB 13 13 5 58 13 13 = 54 := by decide +kernel
private theorem root_endProjug104 : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_endProjug104 : buildCMid 13 13 5 58 (nmin (45 + 1) 13) 0 = cML_endProjug104 := by decide +kernel
private theorem rl_endProjug104 : buildRInf 0 54 200 1 = rIL_endProjug104 := by decide +kernel
private theorem endProjug104_0 : pluckerChunk 45 13 13 5 58 0 7 cML_endProjug104 rIL_endProjug104 54 26 45 0 0 = (33396, 156656) := by decide +kernel
private theorem endProjug104_1 : pluckerChunk 45 13 13 5 58 0 7 cML_endProjug104 rIL_endProjug104 54 26 19 33396 156656 = (54302, 592623) := by decide +kernel
private theorem endProjug104_2 : pluckerChunk 45 13 13 5 58 0 7 cML_endProjug104 rIL_endProjug104 54 19 0 54302 592623 = (54628, 605457) := by decide +kernel
theorem endProjug104 : pluckerUGFast 45 13 13 5 58 0 = (54628, 605457) := by
  apply pluckerUGFast_of_chunk cMF_endProjug104 root_endProjug104 cm_endProjug104 rl_endProjug104
  rw [show 13 + 58 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, endProjug104_0]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, endProjug104_1]
  exact endProjug104_2

theorem endProjstats055 : triStatsFast 55 16 16 6 = (3696, 115885, 36890) := w141stats045

theorem endProjrank055 : triRankFastB 40 55 16 16 6 = 43771 := w141rank045

private def cML_endProjug105 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_endProjug105 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72]
private theorem cMF_endProjug105 : cFastB 16 16 6 71 16 16 = 77 := by decide +kernel
private theorem root_endProjug105 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_endProjug105 : buildCMid 16 16 6 71 (nmin (55 + 1) 16) 0 = cML_endProjug105 := by decide +kernel
private theorem rl_endProjug105 : buildRInf 7 77 200 1 = rIL_endProjug105 := by decide +kernel
private theorem endProjug105_0 : pluckerChunk 55 16 16 6 71 7 8 cML_endProjug105 rIL_endProjug105 77 26 61 0 0 = (44283, 531625) := by decide +kernel
private theorem endProjug105_1 : pluckerChunk 55 16 16 6 71 7 8 cML_endProjug105 rIL_endProjug105 77 26 35 44283 531625 = (75902, 1445420) := by decide +kernel
private theorem endProjug105_2 : pluckerChunk 55 16 16 6 71 7 8 cML_endProjug105 rIL_endProjug105 77 26 9 75902 1445420 = (76411, 1470056) := by decide +kernel
private theorem endProjug105_3 : pluckerChunk 55 16 16 6 71 7 8 cML_endProjug105 rIL_endProjug105 77 9 0 76411 1470056 = (76411, 1470056) := by decide +kernel
theorem endProjug105 : pluckerUGFast 55 16 16 6 71 7 = (76411, 1470056) := by
  apply pluckerUGFast_of_chunk cMF_endProjug105 root_endProjug105 cm_endProjug105 rl_endProjug105
  rw [show 16 + 71 = 26 + 61 by decide, pluckerChunk_add, Nat.zero_add, endProjug105_0]
  rw [show 61 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, endProjug105_1]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, endProjug105_2]
  exact endProjug105_3

theorem endProjug106 : pluckerUGFast 55 16 16 6 71 0 = (115747, 1547490) := w141ug089

theorem endProjstats056 : triStatsFast 37 10 10 4 = (1155, 24150, 7215) := by decide +kernel

private theorem endProjrank056_0 : triRankChunk 27 10 10 4 38 0 0 = 9470 := by decide +kernel
theorem endProjrank056 : triRankFastB 27 37 10 10 4 = 9470 := by
  apply triRankFastB_of_chunk
  exact endProjrank056_0

private def cML_endProjug107 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 29, 32, 34]
private def rIL_endProjug107 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30]
private theorem cMF_endProjug107 : cFastB 10 10 4 47 10 10 = 35 := by decide +kernel
private theorem root_endProjug107 : Nat.sqrt 35 = 5 := by decide +kernel
private theorem cm_endProjug107 : buildCMid 10 10 4 47 (nmin (37 + 1) 10) 0 = cML_endProjug107 := by decide +kernel
private theorem rl_endProjug107 : buildRInf 0 35 200 1 = rIL_endProjug107 := by decide +kernel
private theorem endProjug107_0 : pluckerChunk 37 10 10 4 47 0 5 cML_endProjug107 rIL_endProjug107 35 26 31 0 0 = (18395, 104737) := by decide +kernel
private theorem endProjug107_1 : pluckerChunk 37 10 10 4 47 0 5 cML_endProjug107 rIL_endProjug107 35 26 5 18395 104737 = (24150, 226866) := by decide +kernel
private theorem endProjug107_2 : pluckerChunk 37 10 10 4 47 0 5 cML_endProjug107 rIL_endProjug107 35 5 0 24150 226866 = (24150, 226866) := by decide +kernel
theorem endProjug107 : pluckerUGFast 37 10 10 4 47 0 = (24150, 226866) := by
  apply pluckerUGFast_of_chunk cMF_endProjug107 root_endProjug107 cm_endProjug107 rl_endProjug107
  rw [show 10 + 47 = 26 + 31 by decide, pluckerChunk_add, Nat.zero_add, endProjug107_0]
  rw [show 31 = 26 + 5 by decide, pluckerChunk_add, Nat.zero_add, endProjug107_1]
  exact endProjug107_2

private def cML_endProjug108 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 50, 54, 57, 59]
private def rIL_endProjug108 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51]
private theorem cMF_endProjug108 : cFastB 14 14 5 63 14 14 = 60 := by decide +kernel
private theorem root_endProjug108 : Nat.sqrt 60 = 7 := by decide +kernel
private theorem cm_endProjug108 : buildCMid 14 14 5 63 (nmin (49 + 1) 14) 0 = cML_endProjug108 := by decide +kernel
private theorem rl_endProjug108 : buildRInf 4 60 200 1 = rIL_endProjug108 := by decide +kernel
private theorem endProjug108_0 : pluckerChunk 49 14 14 5 63 4 7 cML_endProjug108 rIL_endProjug108 60 26 51 0 0 = (34466, 329170) := by decide +kernel
private theorem endProjug108_1 : pluckerChunk 49 14 14 5 63 4 7 cML_endProjug108 rIL_endProjug108 60 26 25 34466 329170 = (53725, 839142) := by decide +kernel
private theorem endProjug108_2 : pluckerChunk 49 14 14 5 63 4 7 cML_endProjug108 rIL_endProjug108 60 25 0 53725 839142 = (53761, 840811) := by decide +kernel
theorem endProjug108 : pluckerUGFast 49 14 14 5 63 4 = (53761, 840811) := by
  apply pluckerUGFast_of_chunk cMF_endProjug108 root_endProjug108 cm_endProjug108 rl_endProjug108
  rw [show 14 + 63 = 26 + 51 by decide, pluckerChunk_add, Nat.zero_add, endProjug108_0]
  rw [show 51 = 26 + 25 by decide, pluckerChunk_add, Nat.zero_add, endProjug108_1]
  exact endProjug108_2

theorem endProjstats057 : triStatsFast 93 27 27 10 = (15939, 845097, 269852) := w141stats041


end Koala7039.Projection

end BundlePiece16

section BundlePiece17

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem endProjrank057 : triRankFastB 68 93 27 27 10 = 320473 := w141rank041

private def cML_endProjug109 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 121, 132, 143, 153, 162, 170, 177, 183, 188, 192, 195, 197]
private def rIL_endProjug109 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 147, 169, 192]
private theorem cMF_endProjug109 : cFastB 27 27 10 120 27 27 = 198 := by decide +kernel
private theorem root_endProjug109 : Nat.sqrt 198 = 14 := by decide +kernel
private theorem cm_endProjug109 : buildCMid 27 27 10 120 (nmin (93 + 1) 27) 0 = cML_endProjug109 := by decide +kernel
private theorem rl_endProjug109 : buildRInf 18 198 200 1 = rIL_endProjug109 := by decide +kernel
private theorem endProjug109_0 : pluckerChunk 93 27 27 10 120 18 14 cML_endProjug109 rIL_endProjug109 198 26 121 0 0 = (109563, 2289985) := by decide +kernel
private theorem endProjug109_1 : pluckerChunk 93 27 27 10 120 18 14 cML_endProjug109 rIL_endProjug109 198 26 95 109563 2289985 = (349921, 10167212) := by decide +kernel
private theorem endProjug109_2 : pluckerChunk 93 27 27 10 120 18 14 cML_endProjug109 rIL_endProjug109 198 26 69 349921 10167212 = (457124, 16331596) := by decide +kernel
private theorem endProjug109_3 : pluckerChunk 93 27 27 10 120 18 14 cML_endProjug109 rIL_endProjug109 198 26 43 457124 16331596 = (464621, 16918208) := by decide +kernel
private theorem endProjug109_4 : pluckerChunk 93 27 27 10 120 18 14 cML_endProjug109 rIL_endProjug109 198 26 17 464621 16918208 = (464621, 16918208) := by decide +kernel
private theorem endProjug109_5 : pluckerChunk 93 27 27 10 120 18 14 cML_endProjug109 rIL_endProjug109 198 17 0 464621 16918208 = (464621, 16918208) := by decide +kernel
theorem endProjug109 : pluckerUGFast 93 27 27 10 120 18 = (464621, 16918208) := by
  apply pluckerUGFast_of_chunk cMF_endProjug109 root_endProjug109 cm_endProjug109 rl_endProjug109
  rw [show 27 + 120 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, endProjug109_0]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, endProjug109_1]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, endProjug109_2]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, endProjug109_3]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, endProjug109_4]
  exact endProjug109_5

theorem endProjug110 : pluckerUGFast 93 27 27 10 120 1 = (801967, 18640133) := w141ug080

theorem endProjstats058 : triStatsFast 144 46 46 20 = (69174, 5748435, 2039674) := w141stats043

theorem endProjrank058 : triRankFastB 106 144 46 46 20 = 2139837 := w141rank043

theorem endProjug111 : pluckerUGFast 144 46 46 20 190 30 = (2959815, 167801326) := w141ug083

theorem endProjug112 : pluckerUGFast 144 46 46 20 190 0 = (5746897, 188652840) := w141ug084

theorem endProjstats059 : triStatsFast 104 32 32 13 = (24920, 1488270, 506345) := w141stats036

theorem endProjrank059 : triRankFastB 76 104 32 32 13 = 552955 := w141rank036

private def cML_endProjug113 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 105, 119, 133, 147, 161, 175, 189, 202, 214, 225, 235, 244, 252, 259, 265, 270, 274, 277, 279]
private def rIL_endProjug113 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 127, 146, 166, 186, 207, 228, 250, 272]
private theorem cMF_endProjug113 : cFastB 32 32 13 136 32 32 = 280 := by decide +kernel
private theorem root_endProjug113 : Nat.sqrt 280 = 16 := by decide +kernel
private theorem cm_endProjug113 : buildCMid 32 32 13 136 (nmin (104 + 1) 32) 0 = cML_endProjug113 := by decide +kernel
private theorem rl_endProjug113 : buildRInf 12 280 200 1 = rIL_endProjug113 := by decide +kernel
private theorem endProjug113_0 : pluckerChunk 104 32 32 13 136 12 16 cML_endProjug113 rIL_endProjug113 280 26 142 0 0 = (139825, 2076185) := by decide +kernel
private theorem endProjug113_1 : pluckerChunk 104 32 32 13 136 12 16 cML_endProjug113 rIL_endProjug113 280 26 116 139825 2076185 = (596577, 12790254) := by decide +kernel
private theorem endProjug113_2 : pluckerChunk 104 32 32 13 136 12 16 cML_endProjug113 rIL_endProjug113 280 26 90 596577 12790254 = (888531, 26751058) := by decide +kernel
private theorem endProjug113_3 : pluckerChunk 104 32 32 13 136 12 16 cML_endProjug113 rIL_endProjug113 280 26 64 888531 26751058 = (992501, 34231397) := by decide +kernel
private theorem endProjug113_4 : pluckerChunk 104 32 32 13 136 12 16 cML_endProjug113 rIL_endProjug113 280 26 38 992501 34231397 = (994591, 34427309) := by decide +kernel
private theorem endProjug113_5 : pluckerChunk 104 32 32 13 136 12 16 cML_endProjug113 rIL_endProjug113 280 26 12 994591 34427309 = (994591, 34427309) := by decide +kernel
private theorem endProjug113_6 : pluckerChunk 104 32 32 13 136 12 16 cML_endProjug113 rIL_endProjug113 280 12 0 994591 34427309 = (994591, 34427309) := by decide +kernel
theorem endProjug113 : pluckerUGFast 104 32 32 13 136 12 = (994591, 34427309) := by
  apply pluckerUGFast_of_chunk cMF_endProjug113 root_endProjug113 cm_endProjug113 rl_endProjug113
  rw [show 32 + 136 = 26 + 142 by decide, pluckerChunk_add, Nat.zero_add, endProjug113_0]
  rw [show 142 = 26 + 116 by decide, pluckerChunk_add, Nat.zero_add, endProjug113_1]
  rw [show 116 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, endProjug113_2]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, endProjug113_3]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, endProjug113_4]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, endProjug113_5]
  exact endProjug113_6

theorem endProjug114 : pluckerUGFast 104 32 32 13 136 1 = (1420770, 35949075) := w141ug070

theorem endProjstats060 : triStatsFast 64 20 20 8 = (6435, 236886, 81072) := w141stats053

theorem endProjrank060 : triRankFastB 47 64 20 20 8 = 89312 := w141rank053


end Koala7039.Projection

end BundlePiece17

section BundlePiece18

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private def cML_endProjug115 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_endProjug115 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114]
private theorem cMF_endProjug115 : cFastB 20 20 8 84 20 20 = 117 := by decide +kernel
private theorem root_endProjug115 : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_endProjug115 : buildCMid 20 20 8 84 (nmin (64 + 1) 20) 0 = cML_endProjug115 := by decide +kernel
private theorem rl_endProjug115 : buildRInf 4 117 200 1 = rIL_endProjug115 := by decide +kernel
private theorem endProjug115_0 : pluckerChunk 64 20 20 8 84 4 10 cML_endProjug115 rIL_endProjug115 117 26 78 0 0 = (74606, 566514) := by decide +kernel
private theorem endProjug115_1 : pluckerChunk 64 20 20 8 84 4 10 cML_endProjug115 rIL_endProjug115 117 26 52 74606 566514 = (167102, 2679909) := by decide +kernel
private theorem endProjug115_2 : pluckerChunk 64 20 20 8 84 4 10 cML_endProjug115 rIL_endProjug115 117 26 26 167102 2679909 = (185687, 3502084) := by decide +kernel
private theorem endProjug115_3 : pluckerChunk 64 20 20 8 84 4 10 cML_endProjug115 rIL_endProjug115 117 26 0 185687 3502084 = (185687, 3502084) := by decide +kernel
theorem endProjug115 : pluckerUGFast 64 20 20 8 84 4 = (185687, 3502084) := by
  apply pluckerUGFast_of_chunk cMF_endProjug115 root_endProjug115 cm_endProjug115 rl_endProjug115
  rw [show 20 + 84 = 26 + 78 by decide, pluckerChunk_add, Nat.zero_add, endProjug115_0]
  rw [show 78 = 26 + 52 by decide, pluckerChunk_add, Nat.zero_add, endProjug115_1]
  rw [show 52 = 26 + 26 by decide, pluckerChunk_add, Nat.zero_add, endProjug115_2]
  exact endProjug115_3

theorem endProjug116 : pluckerUGFast 64 20 20 8 84 0 = (236727, 3576883) := w141ug108

private def cML_endProjug117 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_endProjug117 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53]
private theorem cMF_endProjug117 : cFastB 13 13 5 58 13 13 = 54 := by decide +kernel
private theorem root_endProjug117 : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_endProjug117 : buildCMid 13 13 5 58 (nmin (45 + 1) 13) 0 = cML_endProjug117 := by decide +kernel
private theorem rl_endProjug117 : buildRInf 1 54 200 1 = rIL_endProjug117 := by decide +kernel
private theorem endProjug117_0 : pluckerChunk 45 13 13 5 58 1 7 cML_endProjug117 rIL_endProjug117 54 26 45 0 0 = (31878, 196574) := by decide +kernel
private theorem endProjug117_1 : pluckerChunk 45 13 13 5 58 1 7 cML_endProjug117 rIL_endProjug117 54 26 19 31878 196574 = (49640, 598663) := by decide +kernel
private theorem endProjug117_2 : pluckerChunk 45 13 13 5 58 1 7 cML_endProjug117 rIL_endProjug117 54 19 0 49640 598663 = (49719, 601944) := by decide +kernel
theorem endProjug117 : pluckerUGFast 45 13 13 5 58 1 = (49719, 601944) := by
  apply pluckerUGFast_of_chunk cMF_endProjug117 root_endProjug117 cm_endProjug117 rl_endProjug117
  rw [show 13 + 58 = 26 + 45 by decide, pluckerChunk_add, Nat.zero_add, endProjug117_0]
  rw [show 45 = 26 + 19 by decide, pluckerChunk_add, Nat.zero_add, endProjug117_1]
  exact endProjug117_2

theorem endProjstats061 : triStatsFast 40 10 10 3 = (1152, 25816, 6920) := by decide +kernel

private theorem endProjrank061_0 : triRankChunk 29 10 10 3 41 0 0 = 10180 := by decide +kernel
theorem endProjrank061 : triRankFastB 29 40 10 10 3 = 10180 := by
  apply triRankFastB_of_chunk
  exact endProjrank061_0

private def cML_endProjug118 : List ℕ := [1, 3, 6, 10, 14, 18, 22, 26, 29, 31]
private def rIL_endProjug118 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30]
private theorem cMF_endProjug118 : cFastB 10 10 3 50 10 10 = 32 := by decide +kernel
private theorem root_endProjug118 : Nat.sqrt 32 = 5 := by decide +kernel
private theorem cm_endProjug118 : buildCMid 10 10 3 50 (nmin (40 + 1) 10) 0 = cML_endProjug118 := by decide +kernel
private theorem rl_endProjug118 : buildRInf 0 32 200 1 = rIL_endProjug118 := by decide +kernel
private theorem endProjug118_0 : pluckerChunk 40 10 10 3 50 0 5 cML_endProjug118 rIL_endProjug118 32 26 34 0 0 = (18819, 111806) := by decide +kernel
private theorem endProjug118_1 : pluckerChunk 40 10 10 3 50 0 5 cML_endProjug118 rIL_endProjug118 32 26 8 18819 111806 = (25714, 266691) := by decide +kernel
private theorem endProjug118_2 : pluckerChunk 40 10 10 3 50 0 5 cML_endProjug118 rIL_endProjug118 32 8 0 25714 266691 = (25714, 266691) := by decide +kernel
theorem endProjug118 : pluckerUGFast 40 10 10 3 50 0 = (25714, 266691) := by
  apply pluckerUGFast_of_chunk cMF_endProjug118 root_endProjug118 cm_endProjug118 rl_endProjug118
  rw [show 10 + 50 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, endProjug118_0]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, endProjug118_1]
  exact endProjug118_2

theorem endProjstats062 : triStatsFast 74 21 21 8 = (8127, 341922, 107214) := by decide +kernel

private theorem endProjrank062_0 : triRankChunk 54 21 21 8 70 5 0 = 128526 := by decide +kernel
private theorem endProjrank062_1 : triRankChunk 54 21 21 8 5 0 128526 = 130311 := by decide +kernel
theorem endProjrank062 : triRankFastB 54 74 21 21 8 = 130311 := by
  apply triRankFastB_of_chunk
  rw [show 74 + 1 = 70 + 5 by decide, triRankChunk_add, Nat.zero_add, endProjrank062_0]
  exact endProjrank062_1

private def cML_endProjug119 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_endProjug119 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108]
private theorem cMF_endProjug119 : cFastB 21 21 8 95 21 21 = 126 := by decide +kernel
private theorem root_endProjug119 : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_endProjug119 : buildCMid 21 21 8 95 (nmin (74 + 1) 21) 0 = cML_endProjug119 := by decide +kernel
private theorem rl_endProjug119 : buildRInf 14 126 200 1 = rIL_endProjug119 := by decide +kernel
private theorem endProjug119_0 : pluckerChunk 74 21 21 8 95 14 11 cML_endProjug119 rIL_endProjug119 126 26 90 0 0 = (76453, 1344513) := by decide +kernel
private theorem endProjug119_1 : pluckerChunk 74 21 21 8 95 14 11 cML_endProjug119 rIL_endProjug119 126 26 64 76453 1344513 = (173485, 4566576) := by decide +kernel
private theorem endProjug119_2 : pluckerChunk 74 21 21 8 95 14 11 cML_endProjug119 rIL_endProjug119 126 26 38 173485 4566576 = (191461, 5546578) := by decide +kernel
private theorem endProjug119_3 : pluckerChunk 74 21 21 8 95 14 11 cML_endProjug119 rIL_endProjug119 126 26 12 191461 5546578 = (191461, 5546578) := by decide +kernel
private theorem endProjug119_4 : pluckerChunk 74 21 21 8 95 14 11 cML_endProjug119 rIL_endProjug119 126 12 0 191461 5546578 = (191461, 5546578) := by decide +kernel
theorem endProjug119 : pluckerUGFast 74 21 21 8 95 14 = (191461, 5546578) := by
  apply pluckerUGFast_of_chunk cMF_endProjug119 root_endProjug119 cm_endProjug119 rl_endProjug119
  rw [show 21 + 95 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, endProjug119_0]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, endProjug119_1]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, endProjug119_2]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, endProjug119_3]
  exact endProjug119_4

private def cML_endProjug120 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 98, 105, 111, 116, 120, 123, 125]
private def rIL_endProjug120 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64, 72, 81, 90, 100, 110, 121]
private theorem cMF_endProjug120 : cFastB 21 21 8 95 21 21 = 126 := by decide +kernel
private theorem root_endProjug120 : Nat.sqrt 126 = 11 := by decide +kernel
private theorem cm_endProjug120 : buildCMid 21 21 8 95 (nmin (74 + 1) 21) 0 = cML_endProjug120 := by decide +kernel
private theorem rl_endProjug120 : buildRInf 0 126 200 1 = rIL_endProjug120 := by decide +kernel
private theorem endProjug120_0 : pluckerChunk 74 21 21 8 95 0 11 cML_endProjug120 rIL_endProjug120 126 26 90 0 0 = (99223, 309542) := by decide +kernel
private theorem endProjug120_1 : pluckerChunk 74 21 21 8 95 0 11 cML_endProjug120 rIL_endProjug120 126 26 64 99223 309542 = (258133, 2692183) := by decide +kernel
private theorem endProjug120_2 : pluckerChunk 74 21 21 8 95 0 11 cML_endProjug120 rIL_endProjug120 126 26 38 258133 2692183 = (333466, 5626685) := by decide +kernel
private theorem endProjug120_3 : pluckerChunk 74 21 21 8 95 0 11 cML_endProjug120 rIL_endProjug120 126 26 12 333466 5626685 = (341491, 6099219) := by decide +kernel
private theorem endProjug120_4 : pluckerChunk 74 21 21 8 95 0 11 cML_endProjug120 rIL_endProjug120 126 12 0 341491 6099219 = (341491, 6099219) := by decide +kernel
theorem endProjug120 : pluckerUGFast 74 21 21 8 95 0 = (341491, 6099219) := by
  apply pluckerUGFast_of_chunk cMF_endProjug120 root_endProjug120 cm_endProjug120 rl_endProjug120
  rw [show 21 + 95 = 26 + 90 by decide, pluckerChunk_add, Nat.zero_add, endProjug120_0]
  rw [show 90 = 26 + 64 by decide, pluckerChunk_add, Nat.zero_add, endProjug120_1]
  rw [show 64 = 26 + 38 by decide, pluckerChunk_add, Nat.zero_add, endProjug120_2]
  rw [show 38 = 26 + 12 by decide, pluckerChunk_add, Nat.zero_add, endProjug120_3]
  exact endProjug120_4

theorem endProjstats063 : triStatsFast 45 12 12 4 = (1800, 45705, 13210) := by decide +kernel

private theorem endProjrank063_0 : triRankChunk 33 12 12 4 46 0 0 = 18115 := by decide +kernel
theorem endProjrank063 : triRankFastB 33 45 12 12 4 = 18115 := by
  apply triRankFastB_of_chunk
  exact endProjrank063_0

private def cML_endProjug121 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_endProjug121 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39]
private theorem cMF_endProjug121 : cFastB 12 12 4 57 12 12 = 45 := by decide +kernel
private theorem root_endProjug121 : Nat.sqrt 45 = 6 := by decide +kernel
private theorem cm_endProjug121 : buildCMid 12 12 4 57 (nmin (45 + 1) 12) 0 = cML_endProjug121 := by decide +kernel
private theorem rl_endProjug121 : buildRInf 1 45 200 1 = rIL_endProjug121 := by decide +kernel
private theorem endProjug121_0 : pluckerChunk 45 12 12 4 57 1 6 cML_endProjug121 rIL_endProjug121 45 26 43 0 0 = (27618, 184069) := by decide +kernel
private theorem endProjug121_1 : pluckerChunk 45 12 12 4 57 1 6 cML_endProjug121 rIL_endProjug121 45 26 17 27618 184069 = (41519, 513779) := by decide +kernel
private theorem endProjug121_2 : pluckerChunk 45 12 12 4 57 1 6 cML_endProjug121 rIL_endProjug121 45 17 0 41519 513779 = (41543, 514807) := by decide +kernel
theorem endProjug121 : pluckerUGFast 45 12 12 4 57 1 = (41543, 514807) := by
  apply pluckerUGFast_of_chunk cMF_endProjug121 root_endProjug121 cm_endProjug121 rl_endProjug121
  rw [show 12 + 57 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, endProjug121_0]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, endProjug121_1]
  exact endProjug121_2


end Koala7039.Projection

end BundlePiece18

section BundlePiece19

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private def cML_endProjug122 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_endProjug122 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_endProjug122 : cFastB 12 12 4 57 12 12 = 45 := by decide +kernel
private theorem root_endProjug122 : Nat.sqrt 45 = 6 := by decide +kernel
private theorem cm_endProjug122 : buildCMid 12 12 4 57 (nmin (45 + 1) 12) 0 = cML_endProjug122 := by decide +kernel
private theorem rl_endProjug122 : buildRInf 0 45 200 1 = rIL_endProjug122 := by decide +kernel
private theorem endProjug122_0 : pluckerChunk 45 12 12 4 57 0 6 cML_endProjug122 rIL_endProjug122 45 26 43 0 0 = (28983, 149259) := by decide +kernel
private theorem endProjug122_1 : pluckerChunk 45 12 12 4 57 0 6 cML_endProjug122 rIL_endProjug122 45 26 17 28983 149259 = (45430, 511318) := by decide +kernel
private theorem endProjug122_2 : pluckerChunk 45 12 12 4 57 0 6 cML_endProjug122 rIL_endProjug122 45 17 0 45430 511318 = (45591, 517846) := by decide +kernel
theorem endProjug122 : pluckerUGFast 45 12 12 4 57 0 = (45591, 517846) := by
  apply pluckerUGFast_of_chunk cMF_endProjug122 root_endProjug122 cm_endProjug122 rl_endProjug122
  rw [show 12 + 57 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, endProjug122_0]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, endProjug122_1]
  exact endProjug122_2

theorem endProjstats064 : triStatsFast 52 15 15 6 = (3185, 94325, 30037) := w141stats011

theorem endProjrank064 : triRankFastB 38 52 15 15 6 = 36134 := w141rank011

private def cML_endProjug123 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 55, 60, 64, 67, 69]
private def rIL_endProjug123 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60]
private theorem cMF_endProjug123 : cFastB 15 15 6 67 15 15 = 70 := by decide +kernel
private theorem root_endProjug123 : Nat.sqrt 70 = 8 := by decide +kernel
private theorem cm_endProjug123 : buildCMid 15 15 6 67 (nmin (52 + 1) 15) 0 = cML_endProjug123 := by decide +kernel
private theorem rl_endProjug123 : buildRInf 7 70 200 1 = rIL_endProjug123 := by decide +kernel
private theorem endProjug123_0 : pluckerChunk 52 15 15 6 67 7 8 cML_endProjug123 rIL_endProjug123 70 26 56 0 0 = (38256, 470673) := by decide +kernel
private theorem endProjug123_1 : pluckerChunk 52 15 15 6 67 7 8 cML_endProjug123 rIL_endProjug123 70 26 30 38256 470673 = (61052, 1129302) := by decide +kernel
private theorem endProjug123_2 : pluckerChunk 52 15 15 6 67 7 8 cML_endProjug123 rIL_endProjug123 70 26 4 61052 1129302 = (61094, 1131368) := by decide +kernel
private theorem endProjug123_3 : pluckerChunk 52 15 15 6 67 7 8 cML_endProjug123 rIL_endProjug123 70 4 0 61094 1131368 = (61094, 1131368) := by decide +kernel
theorem endProjug123 : pluckerUGFast 52 15 15 6 67 7 = (61094, 1131368) := by
  apply pluckerUGFast_of_chunk cMF_endProjug123 root_endProjug123 cm_endProjug123 rl_endProjug123
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, endProjug123_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, endProjug123_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, endProjug123_2]
  exact endProjug123_3

theorem endProjug124 : pluckerUGFast 52 15 15 6 67 0 = (94281, 1196578) := w141ug020

theorem endProjug125 : pluckerUGFast 85 24 24 9 109 0 = (570966, 11673088) := w141ug093

theorem endProjstats065 : triStatsFast 93 29 29 12 = (18603, 995124, 342849) := w141stats049

theorem endProjrank065 : triRankFastB 68 93 29 29 12 = 369255 := w141rank049

private def cML_endProjug126 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 168, 179, 189, 198, 206, 213, 219, 224, 228, 231, 233]
private def rIL_endProjug126 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222]
private theorem cMF_endProjug126 : cFastB 29 29 12 122 29 29 = 234 := by decide +kernel
private theorem root_endProjug126 : Nat.sqrt 234 = 15 := by decide +kernel
private theorem cm_endProjug126 : buildCMid 29 29 12 122 (nmin (93 + 1) 29) 0 = cML_endProjug126 := by decide +kernel
private theorem rl_endProjug126 : buildRInf 11 234 200 1 = rIL_endProjug126 := by decide +kernel
private theorem endProjug126_0 : pluckerChunk 93 29 29 12 122 11 15 cML_endProjug126 rIL_endProjug126 234 26 125 0 0 = (122535, 1697520) := by decide +kernel
private theorem endProjug126_1 : pluckerChunk 93 29 29 12 122 11 15 cML_endProjug126 rIL_endProjug126 234 26 99 122535 1697520 = (451209, 9626125) := by decide +kernel
private theorem endProjug126_2 : pluckerChunk 93 29 29 12 122 11 15 cML_endProjug126 rIL_endProjug126 234 26 73 451209 9626125 = (627463, 18255460) := by decide +kernel
private theorem endProjug126_3 : pluckerChunk 93 29 29 12 122 11 15 cML_endProjug126 rIL_endProjug126 234 26 47 627463 18255460 = (659540, 20525513) := by decide +kernel
private theorem endProjug126_4 : pluckerChunk 93 29 29 12 122 11 15 cML_endProjug126 rIL_endProjug126 234 26 21 659540 20525513 = (659540, 20525513) := by decide +kernel
private theorem endProjug126_5 : pluckerChunk 93 29 29 12 122 11 15 cML_endProjug126 rIL_endProjug126 234 21 0 659540 20525513 = (659540, 20525513) := by decide +kernel
theorem endProjug126 : pluckerUGFast 93 29 29 12 122 11 = (659540, 20525513) := by
  apply pluckerUGFast_of_chunk cMF_endProjug126 root_endProjug126 cm_endProjug126 rl_endProjug126
  rw [show 29 + 122 = 26 + 125 by decide, pluckerChunk_add, Nat.zero_add, endProjug126_0]
  rw [show 125 = 26 + 99 by decide, pluckerChunk_add, Nat.zero_add, endProjug126_1]
  rw [show 99 = 26 + 73 by decide, pluckerChunk_add, Nat.zero_add, endProjug126_2]
  rw [show 73 = 26 + 47 by decide, pluckerChunk_add, Nat.zero_add, endProjug126_3]
  rw [show 47 = 26 + 21 by decide, pluckerChunk_add, Nat.zero_add, endProjug126_4]
  exact endProjug126_5

theorem endProjug127 : pluckerUGFast 93 29 29 12 122 0 = (994588, 21510846) := w141ug099

theorem endProjstats066 : triStatsFast 78 24 24 10 = (11055, 495110, 168465) := w141stats051

theorem endProjrank066 : triRankFastB 57 78 24 24 10 = 184686 := w141rank051

private def cML_endProjug128 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 77, 88, 99, 110, 120, 129, 137, 144, 150, 155, 159, 162, 164]
private def rIL_endProjug128 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 107, 124, 141, 159]
private theorem cMF_endProjug128 : cFastB 24 24 10 102 24 24 = 165 := by decide +kernel
private theorem root_endProjug128 : Nat.sqrt 165 = 12 := by decide +kernel
private theorem cm_endProjug128 : buildCMid 24 24 10 102 (nmin (78 + 1) 24) 0 = cML_endProjug128 := by decide +kernel
private theorem rl_endProjug128 : buildRInf 10 165 200 1 = rIL_endProjug128 := by decide +kernel
private theorem endProjug128_0 : pluckerChunk 78 24 24 10 102 10 12 cML_endProjug128 rIL_endProjug128 165 26 100 0 0 = (96920, 1257105) := by decide +kernel
private theorem endProjug128_1 : pluckerChunk 78 24 24 10 102 10 12 cML_endProjug128 rIL_endProjug128 165 26 74 96920 1257105 = (264112, 5734553) := by decide +kernel
private theorem endProjug128_2 : pluckerChunk 78 24 24 10 102 10 12 cML_endProjug128 rIL_endProjug128 165 26 48 264112 5734553 = (320390, 8571471) := by decide +kernel
private theorem endProjug128_3 : pluckerChunk 78 24 24 10 102 10 12 cML_endProjug128 rIL_endProjug128 165 26 22 320390 8571471 = (320829, 8602902) := by decide +kernel
private theorem endProjug128_4 : pluckerChunk 78 24 24 10 102 10 12 cML_endProjug128 rIL_endProjug128 165 22 0 320829 8602902 = (320829, 8602902) := by decide +kernel
theorem endProjug128 : pluckerUGFast 78 24 24 10 102 10 = (320829, 8602902) := by
  apply pluckerUGFast_of_chunk cMF_endProjug128 root_endProjug128 cm_endProjug128 rl_endProjug128
  rw [show 24 + 102 = 26 + 100 by decide, pluckerChunk_add, Nat.zero_add, endProjug128_0]
  rw [show 100 = 26 + 74 by decide, pluckerChunk_add, Nat.zero_add, endProjug128_1]
  rw [show 74 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, endProjug128_2]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, endProjug128_3]
  exact endProjug128_4


end Koala7039.Projection

end BundlePiece19

section BundlePiece20

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

theorem endProjug129 : pluckerUGFast 78 24 24 10 102 0 = (494915, 9068902) := w141ug103

theorem endProjstats067 : triStatsFast 63 19 19 8 = (5886, 212364, 70914) := w141stats054

theorem endProjrank067 : triRankFastB 46 63 19 19 8 = 79829 := w141rank054

private def cML_endProjug130 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 80, 87, 93, 98, 102, 105, 107]
private def rIL_endProjug130 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58, 69, 81, 93, 106]
private theorem cMF_endProjug130 : cFastB 19 19 8 82 19 19 = 108 := by decide +kernel
private theorem root_endProjug130 : Nat.sqrt 108 = 10 := by decide +kernel
private theorem cm_endProjug130 : buildCMid 19 19 8 82 (nmin (63 + 1) 19) 0 = cML_endProjug130 := by decide +kernel
private theorem rl_endProjug130 : buildRInf 6 108 200 1 = rIL_endProjug130 := by decide +kernel
private theorem endProjug130_0 : pluckerChunk 63 19 19 8 82 6 10 cML_endProjug130 rIL_endProjug130 108 26 75 0 0 = (67333, 670840) := by decide +kernel
private theorem endProjug130_1 : pluckerChunk 63 19 19 8 82 6 10 cML_endProjug130 rIL_endProjug130 108 26 49 67333 670840 = (141225, 2607216) := by decide +kernel
private theorem endProjug130_2 : pluckerChunk 63 19 19 8 82 6 10 cML_endProjug130 rIL_endProjug130 108 26 23 141225 2607216 = (151328, 3078681) := by decide +kernel
private theorem endProjug130_3 : pluckerChunk 63 19 19 8 82 6 10 cML_endProjug130 rIL_endProjug130 108 23 0 151328 3078681 = (151328, 3078681) := by decide +kernel
theorem endProjug130 : pluckerUGFast 63 19 19 8 82 6 = (151328, 3078681) := by
  apply pluckerUGFast_of_chunk cMF_endProjug130 root_endProjug130 cm_endProjug130 rl_endProjug130
  rw [show 19 + 82 = 26 + 75 by decide, pluckerChunk_add, Nat.zero_add, endProjug130_0]
  rw [show 75 = 26 + 49 by decide, pluckerChunk_add, Nat.zero_add, endProjug130_1]
  rw [show 49 = 26 + 23 by decide, pluckerChunk_add, Nat.zero_add, endProjug130_2]
  exact endProjug130_3

theorem endProjug131 : pluckerUGFast 63 19 19 8 82 0 = (212311, 3189456) := w141ug110

private def cML_endProjug132 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 35, 42, 49, 56, 62, 67, 71, 74, 76]
private def rIL_endProjug132 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72]
private theorem cMF_endProjug132 : cFastB 16 16 6 69 16 16 = 77 := by decide +kernel
private theorem root_endProjug132 : Nat.sqrt 77 = 8 := by decide +kernel
private theorem cm_endProjug132 : buildCMid 16 16 6 69 (nmin (53 + 1) 16) 0 = cML_endProjug132 := by decide +kernel
private theorem rl_endProjug132 : buildRInf 3 77 200 1 = rIL_endProjug132 := by decide +kernel
private theorem endProjug132_0 : pluckerChunk 53 16 16 6 69 3 8 cML_endProjug132 rIL_endProjug132 77 26 59 0 0 = (47201, 361908) := by decide +kernel
private theorem endProjug132_1 : pluckerChunk 53 16 16 6 69 3 8 cML_endProjug132 rIL_endProjug132 77 26 33 47201 361908 = (84655, 1275314) := by decide +kernel
private theorem endProjug132_2 : pluckerChunk 53 16 16 6 69 3 8 cML_endProjug132 rIL_endProjug132 77 26 7 84655 1275314 = (86285, 1346351) := by decide +kernel
private theorem endProjug132_3 : pluckerChunk 53 16 16 6 69 3 8 cML_endProjug132 rIL_endProjug132 77 7 0 86285 1346351 = (86285, 1346351) := by decide +kernel
theorem endProjug132 : pluckerUGFast 53 16 16 6 69 3 = (86285, 1346351) := by
  apply pluckerUGFast_of_chunk cMF_endProjug132 root_endProjug132 cm_endProjug132 rl_endProjug132
  rw [show 16 + 69 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, endProjug132_0]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, endProjug132_1]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, endProjug132_2]
  exact endProjug132_3

theorem endProjstats068 : triStatsFast 48 13 13 5 = (2295, 62280, 18650) := by decide +kernel

private theorem endProjrank068_0 : triRankChunk 35 13 13 5 49 0 0 = 24204 := by decide +kernel
theorem endProjrank068 : triRankFastB 35 48 13 13 5 = 24204 := by
  apply triRankFastB_of_chunk
  exact endProjrank068_0

private def cML_endProjug133 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_endProjug133 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39, 46, 53]
private theorem cMF_endProjug133 : cFastB 13 13 5 61 13 13 = 54 := by decide +kernel
private theorem root_endProjug133 : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_endProjug133 : buildCMid 13 13 5 61 (nmin (48 + 1) 13) 0 = cML_endProjug133 := by decide +kernel
private theorem rl_endProjug133 : buildRInf 1 54 200 1 = rIL_endProjug133 := by decide +kernel
private theorem endProjug133_0 : pluckerChunk 48 13 13 5 61 1 7 cML_endProjug133 rIL_endProjug133 54 26 48 0 0 = (34737, 215423) := by decide +kernel
private theorem endProjug133_1 : pluckerChunk 48 13 13 5 61 1 7 cML_endProjug133 rIL_endProjug133 54 26 22 34737 215423 = (56559, 725309) := by decide +kernel
private theorem endProjug133_2 : pluckerChunk 48 13 13 5 61 1 7 cML_endProjug133 rIL_endProjug133 54 22 0 56559 725309 = (56955, 741930) := by decide +kernel
theorem endProjug133 : pluckerUGFast 48 13 13 5 61 1 = (56955, 741930) := by
  apply pluckerUGFast_of_chunk cMF_endProjug133 root_endProjug133 cm_endProjug133 rl_endProjug133
  rw [show 13 + 61 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, endProjug133_0]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, endProjug133_1]
  exact endProjug133_2

private def cML_endProjug134 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_endProjug134 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49]
private theorem cMF_endProjug134 : cFastB 13 13 5 61 13 13 = 54 := by decide +kernel
private theorem root_endProjug134 : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_endProjug134 : buildCMid 13 13 5 61 (nmin (48 + 1) 13) 0 = cML_endProjug134 := by decide +kernel
private theorem rl_endProjug134 : buildRInf 0 54 200 1 = rIL_endProjug134 := by decide +kernel
private theorem endProjug134_0 : pluckerChunk 48 13 13 5 61 0 7 cML_endProjug134 rIL_endProjug134 54 26 48 0 0 = (36255, 170951) := by decide +kernel
private theorem endProjug134_1 : pluckerChunk 48 13 13 5 61 0 7 cML_endProjug134 rIL_endProjug134 54 26 22 36255 170951 = (61304, 708255) := by decide +kernel
private theorem endProjug134_2 : pluckerChunk 48 13 13 5 61 0 7 cML_endProjug134 rIL_endProjug134 54 22 0 61304 708255 = (62239, 745707) := by decide +kernel
theorem endProjug134 : pluckerUGFast 48 13 13 5 61 0 = (62239, 745707) := by
  apply pluckerUGFast_of_chunk cMF_endProjug134 root_endProjug134 cm_endProjug134 rl_endProjug134
  rw [show 13 + 61 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, endProjug134_0]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, endProjug134_1]
  exact endProjug134_2

theorem endProjstats069 : triStatsFast 42 12 12 4 = (1665, 39765, 12190) := by decide +kernel

private theorem endProjrank069_0 : triRankChunk 31 12 12 4 43 0 0 = 15730 := by decide +kernel
theorem endProjrank069 : triRankFastB 31 42 12 12 4 = 15730 := by
  apply triRankFastB_of_chunk
  exact endProjrank069_0

private def cML_endProjug135 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_endProjug135 : List ℕ := [1, 3, 6, 9, 13, 17, 22, 27, 33, 39]
private theorem cMF_endProjug135 : cFastB 12 12 4 54 12 12 = 45 := by decide +kernel
private theorem root_endProjug135 : Nat.sqrt 45 = 6 := by decide +kernel
private theorem cm_endProjug135 : buildCMid 12 12 4 54 (nmin (42 + 1) 12) 0 = cML_endProjug135 := by decide +kernel
private theorem rl_endProjug135 : buildRInf 1 45 200 1 = rIL_endProjug135 := by decide +kernel
private theorem endProjug135_0 : pluckerChunk 42 12 12 4 54 1 6 cML_endProjug135 rIL_endProjug135 45 26 40 0 0 = (25128, 166153) := by decide +kernel
private theorem endProjug135_1 : pluckerChunk 42 12 12 4 54 1 6 cML_endProjug135 rIL_endProjug135 45 26 14 25128 166153 = (35918, 411976) := by decide +kernel
private theorem endProjug135_2 : pluckerChunk 42 12 12 4 54 1 6 cML_endProjug135 rIL_endProjug135 45 14 0 35918 411976 = (35918, 411976) := by decide +kernel
theorem endProjug135 : pluckerUGFast 42 12 12 4 54 1 = (35918, 411976) := by
  apply pluckerUGFast_of_chunk cMF_endProjug135 root_endProjug135 cm_endProjug135 rl_endProjug135
  rw [show 12 + 54 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, endProjug135_0]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, endProjug135_1]
  exact endProjug135_2


end Koala7039.Projection

end BundlePiece20

section BundlePiece21

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private def cML_endProjug136 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 35, 39, 42, 44]
private def rIL_endProjug136 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42]
private theorem cMF_endProjug136 : cFastB 12 12 4 54 12 12 = 45 := by decide +kernel
private theorem root_endProjug136 : Nat.sqrt 45 = 6 := by decide +kernel
private theorem cm_endProjug136 : buildCMid 12 12 4 54 (nmin (42 + 1) 12) 0 = cML_endProjug136 := by decide +kernel
private theorem rl_endProjug136 : buildRInf 0 45 200 1 = rIL_endProjug136 := by decide +kernel
private theorem endProjug136_0 : pluckerChunk 42 12 12 4 54 0 6 cML_endProjug136 rIL_endProjug136 45 26 40 0 0 = (26493, 135438) := by decide +kernel
private theorem endProjug136_1 : pluckerChunk 42 12 12 4 54 0 6 cML_endProjug136 rIL_endProjug136 45 26 14 26493 135438 = (39645, 414183) := by decide +kernel
private theorem endProjug136_2 : pluckerChunk 42 12 12 4 54 0 6 cML_endProjug136 rIL_endProjug136 45 14 0 39645 414183 = (39660, 414787) := by decide +kernel
theorem endProjug136 : pluckerUGFast 42 12 12 4 54 0 = (39660, 414787) := by
  apply pluckerUGFast_of_chunk cMF_endProjug136 root_endProjug136 cm_endProjug136 rl_endProjug136
  rw [show 12 + 54 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, endProjug136_0]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, endProjug136_1]
  exact endProjug136_2

theorem endProjstats070 : triStatsFast 37 9 9 3 = (938, 19390, 5146) := by decide +kernel

private theorem endProjrank070_0 : triRankChunk 27 9 9 3 38 0 0 = 7820 := by decide +kernel
theorem endProjrank070 : triRankFastB 27 37 9 9 3 = 7820 := by
  apply triRankFastB_of_chunk
  exact endProjrank070_0

private def cML_endProjug137 : List ℕ := [1, 3, 6, 10, 14, 18, 22, 25, 27]
private def rIL_endProjug137 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25]
private theorem cMF_endProjug137 : cFastB 9 9 3 46 9 9 = 28 := by decide +kernel
private theorem root_endProjug137 : Nat.sqrt 28 = 5 := by decide +kernel
private theorem cm_endProjug137 : buildCMid 9 9 3 46 (nmin (37 + 1) 9) 0 = cML_endProjug137 := by decide +kernel
private theorem rl_endProjug137 : buildRInf 0 28 200 1 = rIL_endProjug137 := by decide +kernel
private theorem endProjug137_0 : pluckerChunk 37 9 9 3 46 0 5 cML_endProjug137 rIL_endProjug137 28 26 29 0 0 = (15178, 94354) := by decide +kernel
private theorem endProjug137_1 : pluckerChunk 37 9 9 3 46 0 5 cML_endProjug137 rIL_endProjug137 28 26 3 15178 94354 = (19358, 187447) := by decide +kernel
private theorem endProjug137_2 : pluckerChunk 37 9 9 3 46 0 5 cML_endProjug137 rIL_endProjug137 28 3 0 19358 187447 = (19358, 187447) := by decide +kernel
theorem endProjug137 : pluckerUGFast 37 9 9 3 46 0 = (19358, 187447) := by
  apply pluckerUGFast_of_chunk cMF_endProjug137 root_endProjug137 cm_endProjug137 rl_endProjug137
  rw [show 9 + 46 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, endProjug137_0]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, endProjug137_1]
  exact endProjug137_2

theorem endProjstats071 : triStatsFast 52 15 15 5 = (3003, 88913, 27585) := by decide +kernel

private theorem endProjrank071_0 : triRankChunk 38 15 15 5 53 0 0 = 34116 := by decide +kernel
theorem endProjrank071 : triRankFastB 38 52 15 15 5 = 34116 := by
  apply triRankFastB_of_chunk
  exact endProjrank071_0

private def cML_endProjug138 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_endProjug138 : List ℕ := [1, 3, 7, 11, 16, 21, 27, 33, 40, 47, 55, 63]
private theorem cMF_endProjug138 : cFastB 15 15 5 67 15 15 = 66 := by decide +kernel
private theorem root_endProjug138 : Nat.sqrt 66 = 8 := by decide +kernel
private theorem cm_endProjug138 : buildCMid 15 15 5 67 (nmin (52 + 1) 15) 0 = cML_endProjug138 := by decide +kernel
private theorem rl_endProjug138 : buildRInf 2 66 200 1 = rIL_endProjug138 := by decide +kernel
private theorem endProjug138_0 : pluckerChunk 52 15 15 5 67 2 8 cML_endProjug138 rIL_endProjug138 66 26 56 0 0 = (42654, 294478) := by decide +kernel
private theorem endProjug138_1 : pluckerChunk 52 15 15 5 67 2 8 cML_endProjug138 rIL_endProjug138 66 26 30 42654 294478 = (74557, 1058670) := by decide +kernel
private theorem endProjug138_2 : pluckerChunk 52 15 15 5 67 2 8 cML_endProjug138 rIL_endProjug138 66 26 4 74557 1058670 = (75912, 1116963) := by decide +kernel
private theorem endProjug138_3 : pluckerChunk 52 15 15 5 67 2 8 cML_endProjug138 rIL_endProjug138 66 4 0 75912 1116963 = (75912, 1116963) := by decide +kernel
theorem endProjug138 : pluckerUGFast 52 15 15 5 67 2 = (75912, 1116963) := by
  apply pluckerUGFast_of_chunk cMF_endProjug138 root_endProjug138 cm_endProjug138 rl_endProjug138
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, endProjug138_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, endProjug138_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, endProjug138_2]
  exact endProjug138_3

private def cML_endProjug139 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_endProjug139 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36, 42, 49, 56, 64]
private theorem cMF_endProjug139 : cFastB 15 15 5 67 15 15 = 66 := by decide +kernel
private theorem root_endProjug139 : Nat.sqrt 66 = 8 := by decide +kernel
private theorem cm_endProjug139 : buildCMid 15 15 5 67 (nmin (52 + 1) 15) 0 = cML_endProjug139 := by decide +kernel
private theorem rl_endProjug139 : buildRInf 0 66 200 1 = rIL_endProjug139 := by decide +kernel
private theorem endProjug139_0 : pluckerChunk 52 15 15 5 67 0 8 cML_endProjug139 rIL_endProjug139 66 26 56 0 0 = (45707, 193583) := by decide +kernel
private theorem endProjug139_1 : pluckerChunk 52 15 15 5 67 0 8 cML_endProjug139 rIL_endProjug139 66 26 30 45707 193583 = (84931, 983916) := by decide +kernel
private theorem endProjug139_2 : pluckerChunk 52 15 15 5 67 0 8 cML_endProjug139 rIL_endProjug139 66 26 4 84931 983916 = (88615, 1129891) := by decide +kernel
private theorem endProjug139_3 : pluckerChunk 52 15 15 5 67 0 8 cML_endProjug139 rIL_endProjug139 66 4 0 88615 1129891 = (88615, 1129891) := by decide +kernel
theorem endProjug139 : pluckerUGFast 52 15 15 5 67 0 = (88615, 1129891) := by
  apply pluckerUGFast_of_chunk cMF_endProjug139 root_endProjug139 cm_endProjug139 rl_endProjug139
  rw [show 15 + 67 = 26 + 56 by decide, pluckerChunk_add, Nat.zero_add, endProjug139_0]
  rw [show 56 = 26 + 30 by decide, pluckerChunk_add, Nat.zero_add, endProjug139_1]
  rw [show 30 = 26 + 4 by decide, pluckerChunk_add, Nat.zero_add, endProjug139_2]
  exact endProjug139_3

theorem endProjstats072 : triStatsFast 39 11 11 4 = (1380, 30560, 9370) := by decide +kernel

private theorem endProjrank072_0 : triRankChunk 29 11 11 4 40 0 0 = 12350 := by decide +kernel
theorem endProjrank072 : triRankFastB 29 39 11 11 4 = 12350 := by
  apply triRankFastB_of_chunk
  exact endProjrank072_0

private def cML_endProjug140 : List ℕ := [1, 3, 6, 10, 15, 20, 25, 30, 34, 37, 39]
private def rIL_endProjug140 : List ℕ := [1, 2, 4, 6, 9, 12, 16, 20, 25, 30, 36]
private theorem cMF_endProjug140 : cFastB 11 11 4 50 11 11 = 40 := by decide +kernel
private theorem root_endProjug140 : Nat.sqrt 40 = 6 := by decide +kernel
private theorem cm_endProjug140 : buildCMid 11 11 4 50 (nmin (39 + 1) 11) 0 = cML_endProjug140 := by decide +kernel
private theorem rl_endProjug140 : buildRInf 0 40 200 1 = rIL_endProjug140 := by decide +kernel
private theorem endProjug140_0 : pluckerChunk 39 11 11 4 50 0 6 cML_endProjug140 rIL_endProjug140 40 26 35 0 0 = (21971, 118264) := by decide +kernel
private theorem endProjug140_1 : pluckerChunk 39 11 11 4 50 0 6 cML_endProjug140 rIL_endProjug140 40 26 9 21971 118264 = (30527, 298317) := by decide +kernel
private theorem endProjug140_2 : pluckerChunk 39 11 11 4 50 0 6 cML_endProjug140 rIL_endProjug140 40 9 0 30527 298317 = (30527, 298317) := by decide +kernel
theorem endProjug140 : pluckerUGFast 39 11 11 4 50 0 = (30527, 298317) := by
  apply pluckerUGFast_of_chunk cMF_endProjug140 root_endProjug140 cm_endProjug140 rl_endProjug140
  rw [show 11 + 50 = 26 + 35 by decide, pluckerChunk_add, Nat.zero_add, endProjug140_0]
  rw [show 35 = 26 + 9 by decide, pluckerChunk_add, Nat.zero_add, endProjug140_1]
  exact endProjug140_2

theorem endProjstats073 : triStatsFast 55 15 15 5 = (3201, 99605, 29460) := w141stats064

theorem endProjrank073 : triRankFastB 40 55 15 15 5 = 38340 := w141rank064


end Koala7039.Projection

end BundlePiece21

section BundlePiece22

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private def cML_endProjug141 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 45, 51, 56, 60, 63, 65]
private def rIL_endProjug141 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 47, 58]
private theorem cMF_endProjug141 : cFastB 15 15 5 70 15 15 = 66 := by decide +kernel
private theorem root_endProjug141 : Nat.sqrt 66 = 8 := by decide +kernel
private theorem cm_endProjug141 : buildCMid 15 15 5 70 (nmin (55 + 1) 15) 0 = cML_endProjug141 := by decide +kernel
private theorem rl_endProjug141 : buildRInf 6 66 200 1 = rIL_endProjug141 := by decide +kernel
private theorem endProjug141_0 : pluckerChunk 55 15 15 5 70 6 8 cML_endProjug141 rIL_endProjug141 66 26 59 0 0 = (40908, 466676) := by decide +kernel
private theorem endProjug141_1 : pluckerChunk 55 15 15 5 70 6 8 cML_endProjug141 rIL_endProjug141 66 26 33 40908 466676 = (68889, 1277391) := by decide +kernel
private theorem endProjug141_2 : pluckerChunk 55 15 15 5 70 6 8 cML_endProjug141 rIL_endProjug141 66 26 7 68889 1277391 = (69413, 1302718) := by decide +kernel
private theorem endProjug141_3 : pluckerChunk 55 15 15 5 70 6 8 cML_endProjug141 rIL_endProjug141 66 7 0 69413 1302718 = (69413, 1302718) := by decide +kernel
theorem endProjug141 : pluckerUGFast 55 15 15 5 70 6 = (69413, 1302718) := by
  apply pluckerUGFast_of_chunk cMF_endProjug141 root_endProjug141 cm_endProjug141 rl_endProjug141
  rw [show 15 + 70 = 26 + 59 by decide, pluckerChunk_add, Nat.zero_add, endProjug141_0]
  rw [show 59 = 26 + 33 by decide, pluckerChunk_add, Nat.zero_add, endProjug141_1]
  rw [show 33 = 26 + 7 by decide, pluckerChunk_add, Nat.zero_add, endProjug141_2]
  exact endProjug141_3

theorem endProjug142 : pluckerUGFast 55 15 15 5 70 0 = (99286, 1355110) := w141ug125

private def cML_endProjug143 : List ℕ := [1, 3, 6, 10, 15, 21, 27, 33, 39, 44, 48, 51, 53]
private def rIL_endProjug143 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51]
private theorem cMF_endProjug143 : cFastB 13 13 5 61 13 13 = 54 := by decide +kernel
private theorem root_endProjug143 : Nat.sqrt 54 = 7 := by decide +kernel
private theorem cm_endProjug143 : buildCMid 13 13 5 61 (nmin (48 + 1) 13) 0 = cML_endProjug143 := by decide +kernel
private theorem rl_endProjug143 : buildRInf 4 54 200 1 = rIL_endProjug143 := by decide +kernel
private theorem endProjug143_0 : pluckerChunk 48 13 13 5 61 4 7 cML_endProjug143 rIL_endProjug143 54 26 48 0 0 = (31049, 307023) := by decide +kernel
private theorem endProjug143_1 : pluckerChunk 48 13 13 5 61 4 7 cML_endProjug143 rIL_endProjug143 54 26 22 31049 307023 = (46588, 724830) := by decide +kernel
private theorem endProjug143_2 : pluckerChunk 48 13 13 5 61 4 7 cML_endProjug143 rIL_endProjug143 54 22 0 46588 724830 = (46591, 724972) := by decide +kernel
theorem endProjug143 : pluckerUGFast 48 13 13 5 61 4 = (46591, 724972) := by
  apply pluckerUGFast_of_chunk cMF_endProjug143 root_endProjug143 cm_endProjug143 rl_endProjug143
  rw [show 13 + 61 = 26 + 48 by decide, pluckerChunk_add, Nat.zero_add, endProjug143_0]
  rw [show 48 = 26 + 22 by decide, pluckerChunk_add, Nat.zero_add, endProjug143_1]
  exact endProjug143_2

theorem endProjstats074 : triStatsFast 67 20 20 8 = (6786, 260052, 85626) := w141stats009

theorem endProjrank074 : triRankFastB 49 67 20 20 8 = 98324 := w141rank009

private def cML_endProjug144 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 89, 96, 102, 107, 111, 114, 116]
private def rIL_endProjug144 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114]
private theorem cMF_endProjug144 : cFastB 20 20 8 87 20 20 = 117 := by decide +kernel
private theorem root_endProjug144 : Nat.sqrt 117 = 10 := by decide +kernel
private theorem cm_endProjug144 : buildCMid 20 20 8 87 (nmin (67 + 1) 20) 0 = cML_endProjug144 := by decide +kernel
private theorem rl_endProjug144 : buildRInf 4 117 200 1 = rIL_endProjug144 := by decide +kernel
private theorem endProjug144_0 : pluckerChunk 67 20 20 8 87 4 10 cML_endProjug144 rIL_endProjug144 117 26 81 0 0 = (79178, 601410) := by decide +kernel
private theorem endProjug144_1 : pluckerChunk 67 20 20 8 87 4 10 cML_endProjug144 rIL_endProjug144 117 26 55 79178 601410 = (180800, 2939247) := by decide +kernel
private theorem endProjug144_2 : pluckerChunk 67 20 20 8 87 4 10 cML_endProjug144 rIL_endProjug144 117 26 29 180800 2939247 = (206024, 4077469) := by decide +kernel
private theorem endProjug144_3 : pluckerChunk 67 20 20 8 87 4 10 cML_endProjug144 rIL_endProjug144 117 26 3 206024 4077469 = (206024, 4077469) := by decide +kernel
private theorem endProjug144_4 : pluckerChunk 67 20 20 8 87 4 10 cML_endProjug144 rIL_endProjug144 117 3 0 206024 4077469 = (206024, 4077469) := by decide +kernel
theorem endProjug144 : pluckerUGFast 67 20 20 8 87 4 = (206024, 4077469) := by
  apply pluckerUGFast_of_chunk cMF_endProjug144 root_endProjug144 cm_endProjug144 rl_endProjug144
  rw [show 20 + 87 = 26 + 81 by decide, pluckerChunk_add, Nat.zero_add, endProjug144_0]
  rw [show 81 = 26 + 55 by decide, pluckerChunk_add, Nat.zero_add, endProjug144_1]
  rw [show 55 = 26 + 29 by decide, pluckerChunk_add, Nat.zero_add, endProjug144_2]
  rw [show 29 = 26 + 3 by decide, pluckerChunk_add, Nat.zero_add, endProjug144_3]
  exact endProjug144_4

theorem endProjug145 : pluckerUGFast 67 20 20 8 87 1 = (242888, 4143363) := w141ug016

private def cML_endProjug146 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 91, 104, 117, 130, 143, 156, 169, 182, 195, 208, 221, 234, 246, 257, 267, 276, 284, 291, 297, 302, 306, 309, 311]
private def rIL_endProjug146 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189, 207, 226, 245, 265, 285, 306]
private theorem cMF_endProjug146 : cFastB 35 35 12 157 35 35 = 312 := by decide +kernel
private theorem root_endProjug146 : Nat.sqrt 312 = 17 := by decide +kernel
private theorem cm_endProjug146 : buildCMid 35 35 12 157 (nmin (122 + 1) 35) 0 = cML_endProjug146 := by decide +kernel
private theorem rl_endProjug146 : buildRInf 9 312 200 1 = rIL_endProjug146 := by decide +kernel
private theorem endProjug146_0 : pluckerChunk 122 35 35 12 157 9 17 cML_endProjug146 rIL_endProjug146 312 26 166 0 0 = (176134, 2085656) := by decide +kernel
private theorem endProjug146_1 : pluckerChunk 122 35 35 12 157 9 17 cML_endProjug146 rIL_endProjug146 312 26 140 176134 2085656 = (830558, 14539586) := by decide +kernel
private theorem endProjug146_2 : pluckerChunk 122 35 35 12 157 9 17 cML_endProjug146 rIL_endProjug146 312 26 114 830558 14539586 = (1338000, 35994812) := by decide +kernel
private theorem endProjug146_3 : pluckerChunk 122 35 35 12 157 9 17 cML_endProjug146 rIL_endProjug146 312 26 88 1338000 35994812 = (1634530, 56102094) := by decide +kernel
private theorem endProjug146_4 : pluckerChunk 122 35 35 12 157 9 17 cML_endProjug146 rIL_endProjug146 312 26 62 1634530 56102094 = (1725242, 64409275) := by decide +kernel
private theorem endProjug146_5 : pluckerChunk 122 35 35 12 157 9 17 cML_endProjug146 rIL_endProjug146 312 26 36 1725242 64409275 = (1726079, 64504824) := by decide +kernel
private theorem endProjug146_6 : pluckerChunk 122 35 35 12 157 9 17 cML_endProjug146 rIL_endProjug146 312 26 10 1726079 64504824 = (1726079, 64504824) := by decide +kernel
private theorem endProjug146_7 : pluckerChunk 122 35 35 12 157 9 17 cML_endProjug146 rIL_endProjug146 312 10 0 1726079 64504824 = (1726079, 64504824) := by decide +kernel
theorem endProjug146 : pluckerUGFast 122 35 35 12 157 9 = (1726079, 64504824) := by
  apply pluckerUGFast_of_chunk cMF_endProjug146 root_endProjug146 cm_endProjug146 rl_endProjug146
  rw [show 35 + 157 = 26 + 166 by decide, pluckerChunk_add, Nat.zero_add, endProjug146_0]
  rw [show 166 = 26 + 140 by decide, pluckerChunk_add, Nat.zero_add, endProjug146_1]
  rw [show 140 = 26 + 114 by decide, pluckerChunk_add, Nat.zero_add, endProjug146_2]
  rw [show 114 = 26 + 88 by decide, pluckerChunk_add, Nat.zero_add, endProjug146_3]
  rw [show 88 = 26 + 62 by decide, pluckerChunk_add, Nat.zero_add, endProjug146_4]
  rw [show 62 = 26 + 36 by decide, pluckerChunk_add, Nat.zero_add, endProjug146_5]
  rw [show 36 = 26 + 10 by decide, pluckerChunk_add, Nat.zero_add, endProjug146_6]
  exact endProjug146_7

theorem endProjstats075 : triStatsFast 108 31 31 11 = (23562, 1448832, 455818) := by decide +kernel

private theorem endProjrank075_0 : triRankChunk 79 31 31 11 70 39 0 = 235415 := by decide +kernel
private theorem endProjrank075_1 : triRankChunk 79 31 31 11 39 0 235415 = 550961 := by decide +kernel
theorem endProjrank075 : triRankFastB 79 108 31 31 11 = 550961 := by
  apply triRankFastB_of_chunk
  rw [show 108 + 1 = 70 + 39 by decide, triRankChunk_add, Nat.zero_add, endProjrank075_0]
  exact endProjrank075_1

private def cML_endProjug147 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_endProjug147 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126, 141, 156, 172, 188, 205, 222, 240]
private theorem cMF_endProjug147 : cFastB 31 31 11 139 31 31 = 252 := by decide +kernel
private theorem root_endProjug147 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_endProjug147 : buildCMid 31 31 11 139 (nmin (108 + 1) 31) 0 = cML_endProjug147 := by decide +kernel
private theorem rl_endProjug147 : buildRInf 7 252 200 1 = rIL_endProjug147 := by decide +kernel
private theorem endProjug147_0 : pluckerChunk 108 31 31 11 139 7 15 cML_endProjug147 rIL_endProjug147 252 26 144 0 0 = (155107, 1528679) := by decide +kernel
private theorem endProjug147_1 : pluckerChunk 108 31 31 11 139 7 15 cML_endProjug147 rIL_endProjug147 252 26 118 155107 1528679 = (630287, 10437286) := by decide +kernel
private theorem endProjug147_2 : pluckerChunk 108 31 31 11 139 7 15 cML_endProjug147 rIL_endProjug147 252 26 92 630287 10437286 = (954221, 24405318) := by decide +kernel
private theorem endProjug147_3 : pluckerChunk 108 31 31 11 139 7 15 cML_endProjug147 rIL_endProjug147 252 26 66 954221 24405318 = (1107808, 34861213) := by decide +kernel
private theorem endProjug147_4 : pluckerChunk 108 31 31 11 139 7 15 cML_endProjug147 rIL_endProjug147 252 26 40 1107808 34861213 = (1125127, 36408915) := by decide +kernel
private theorem endProjug147_5 : pluckerChunk 108 31 31 11 139 7 15 cML_endProjug147 rIL_endProjug147 252 26 14 1125127 36408915 = (1125127, 36408915) := by decide +kernel
private theorem endProjug147_6 : pluckerChunk 108 31 31 11 139 7 15 cML_endProjug147 rIL_endProjug147 252 14 0 1125127 36408915 = (1125127, 36408915) := by decide +kernel
theorem endProjug147 : pluckerUGFast 108 31 31 11 139 7 = (1125127, 36408915) := by
  apply pluckerUGFast_of_chunk cMF_endProjug147 root_endProjug147 cm_endProjug147 rl_endProjug147
  rw [show 31 + 139 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, endProjug147_0]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, endProjug147_1]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, endProjug147_2]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, endProjug147_3]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, endProjug147_4]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, endProjug147_5]
  exact endProjug147_6

private def cML_endProjug148 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66, 78, 90, 102, 114, 126, 138, 150, 162, 174, 186, 197, 207, 216, 224, 231, 237, 242, 246, 249, 251]
private def rIL_endProjug148 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 91, 108, 126, 144, 163, 182, 202, 222, 243]
private theorem cMF_endProjug148 : cFastB 31 31 11 139 31 31 = 252 := by decide +kernel
private theorem root_endProjug148 : Nat.sqrt 252 = 15 := by decide +kernel
private theorem cm_endProjug148 : buildCMid 31 31 11 139 (nmin (108 + 1) 31) 0 = cML_endProjug148 := by decide +kernel
private theorem rl_endProjug148 : buildRInf 11 252 200 1 = rIL_endProjug148 := by decide +kernel
private theorem endProjug148_0 : pluckerChunk 108 31 31 11 139 11 15 cML_endProjug148 rIL_endProjug148 252 26 144 0 0 = (148203, 2053663) := by decide +kernel
private theorem endProjug148_1 : pluckerChunk 108 31 31 11 139 11 15 cML_endProjug148 rIL_endProjug148 252 26 118 148203 2053663 = (593919, 12442182) := by decide +kernel
private theorem endProjug148_2 : pluckerChunk 108 31 31 11 139 11 15 cML_endProjug148 rIL_endProjug148 252 26 92 593919 12442182 = (885301, 26448070) := by decide +kernel
private theorem endProjug148_3 : pluckerChunk 108 31 31 11 139 11 15 cML_endProjug148 rIL_endProjug148 252 26 66 885301 26448070 = (1006481, 35260635) := by decide +kernel
private theorem endProjug148_4 : pluckerChunk 108 31 31 11 139 11 15 cML_endProjug148 rIL_endProjug148 252 26 40 1006481 35260635 = (1012754, 35850298) := by decide +kernel
private theorem endProjug148_5 : pluckerChunk 108 31 31 11 139 11 15 cML_endProjug148 rIL_endProjug148 252 26 14 1012754 35850298 = (1012754, 35850298) := by decide +kernel
private theorem endProjug148_6 : pluckerChunk 108 31 31 11 139 11 15 cML_endProjug148 rIL_endProjug148 252 14 0 1012754 35850298 = (1012754, 35850298) := by decide +kernel
theorem endProjug148 : pluckerUGFast 108 31 31 11 139 11 = (1012754, 35850298) := by
  apply pluckerUGFast_of_chunk cMF_endProjug148 root_endProjug148 cm_endProjug148 rl_endProjug148
  rw [show 31 + 139 = 26 + 144 by decide, pluckerChunk_add, Nat.zero_add, endProjug148_0]
  rw [show 144 = 26 + 118 by decide, pluckerChunk_add, Nat.zero_add, endProjug148_1]
  rw [show 118 = 26 + 92 by decide, pluckerChunk_add, Nat.zero_add, endProjug148_2]
  rw [show 92 = 26 + 66 by decide, pluckerChunk_add, Nat.zero_add, endProjug148_3]
  rw [show 66 = 26 + 40 by decide, pluckerChunk_add, Nat.zero_add, endProjug148_4]
  rw [show 40 = 26 + 14 by decide, pluckerChunk_add, Nat.zero_add, endProjug148_5]
  exact endProjug148_6

theorem endProjstats076 : triStatsFast 88 25 25 8 = (12393, 620028, 189864) := by decide +kernel


end Koala7039.Projection

end BundlePiece22

section BundlePiece23

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 12000000
set_option maxRecDepth 30000

namespace Koala7039.Projection
open Koala7000.MiddleBanks

private theorem endProjrank076_0 : triRankChunk 64 25 25 8 70 19 0 = 177721 := by decide +kernel
private theorem endProjrank076_1 : triRankChunk 64 25 25 8 19 0 177721 = 234225 := by decide +kernel
theorem endProjrank076 : triRankFastB 64 88 25 25 8 = 234225 := by
  apply triRankFastB_of_chunk
  rw [show 88 + 1 = 70 + 19 by decide, triRankChunk_add, Nat.zero_add, endProjrank076_0]
  exact endProjrank076_1

private def cML_endProjug149 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 117, 126, 134, 141, 147, 152, 156, 159, 161]
private def rIL_endProjug149 : List ℕ := [1, 3, 7, 12, 19, 26, 34, 42, 51, 60, 70, 80, 91, 102, 114, 126, 139, 152]
private theorem cMF_endProjug149 : cFastB 25 25 8 113 25 25 = 162 := by decide +kernel
private theorem root_endProjug149 : Nat.sqrt 162 = 12 := by decide +kernel
private theorem cm_endProjug149 : buildCMid 25 25 8 113 (nmin (88 + 1) 25) 0 = cML_endProjug149 := by decide +kernel
private theorem rl_endProjug149 : buildRInf 4 162 200 1 = rIL_endProjug149 := by decide +kernel
private theorem endProjug149_0 : pluckerChunk 88 25 25 8 113 4 12 cML_endProjug149 rIL_endProjug149 162 26 112 0 0 = (120707, 852070) := by decide +kernel
private theorem endProjug149_1 : pluckerChunk 88 25 25 8 113 4 12 cML_endProjug149 rIL_endProjug149 162 26 86 120707 852070 = (357866, 5449452) := by decide +kernel
private theorem endProjug149_2 : pluckerChunk 88 25 25 8 113 4 12 cML_endProjug149 rIL_endProjug149 162 26 60 357866 5449452 = (486462, 11146689) := by decide +kernel
private theorem endProjug149_3 : pluckerChunk 88 25 25 8 113 4 12 cML_endProjug149 rIL_endProjug149 162 26 34 486462 11146689 = (513162, 12913310) := by decide +kernel
private theorem endProjug149_4 : pluckerChunk 88 25 25 8 113 4 12 cML_endProjug149 rIL_endProjug149 162 26 8 513162 12913310 = (513162, 12913310) := by decide +kernel
private theorem endProjug149_5 : pluckerChunk 88 25 25 8 113 4 12 cML_endProjug149 rIL_endProjug149 162 8 0 513162 12913310 = (513162, 12913310) := by decide +kernel
theorem endProjug149 : pluckerUGFast 88 25 25 8 113 4 = (513162, 12913310) := by
  apply pluckerUGFast_of_chunk cMF_endProjug149 root_endProjug149 cm_endProjug149 rl_endProjug149
  rw [show 25 + 113 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, endProjug149_0]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, endProjug149_1]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, endProjug149_2]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, endProjug149_3]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, endProjug149_4]
  exact endProjug149_5

private def cML_endProjug150 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 54, 63, 72, 81, 90, 99, 108, 117, 126, 134, 141, 147, 152, 156, 159, 161]
private def rIL_endProjug150 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 74, 88, 102, 117, 132, 148]
private theorem cMF_endProjug150 : cFastB 25 25 8 113 25 25 = 162 := by decide +kernel
private theorem root_endProjug150 : Nat.sqrt 162 = 12 := by decide +kernel
private theorem cm_endProjug150 : buildCMid 25 25 8 113 (nmin (88 + 1) 25) 0 = cML_endProjug150 := by decide +kernel
private theorem rl_endProjug150 : buildRInf 8 162 200 1 = rIL_endProjug150 := by decide +kernel
private theorem endProjug150_0 : pluckerChunk 88 25 25 8 113 8 12 cML_endProjug150 rIL_endProjug150 162 26 112 0 0 = (114070, 1261823) := by decide +kernel
private theorem endProjug150_1 : pluckerChunk 88 25 25 8 113 8 12 cML_endProjug150 rIL_endProjug150 162 26 86 114070 1261823 = (329206, 6536429) := by decide +kernel
private theorem endProjug150_2 : pluckerChunk 88 25 25 8 113 8 12 cML_endProjug150 rIL_endProjug150 162 26 60 329206 6536429 = (434896, 11773050) := by decide +kernel
private theorem endProjug150_3 : pluckerChunk 88 25 25 8 113 8 12 cML_endProjug150 rIL_endProjug150 162 26 34 434896 11773050 = (447884, 12688439) := by decide +kernel
private theorem endProjug150_4 : pluckerChunk 88 25 25 8 113 8 12 cML_endProjug150 rIL_endProjug150 162 26 8 447884 12688439 = (447884, 12688439) := by decide +kernel
private theorem endProjug150_5 : pluckerChunk 88 25 25 8 113 8 12 cML_endProjug150 rIL_endProjug150 162 8 0 447884 12688439 = (447884, 12688439) := by decide +kernel
theorem endProjug150 : pluckerUGFast 88 25 25 8 113 8 = (447884, 12688439) := by
  apply pluckerUGFast_of_chunk cMF_endProjug150 root_endProjug150 cm_endProjug150 rl_endProjug150
  rw [show 25 + 113 = 26 + 112 by decide, pluckerChunk_add, Nat.zero_add, endProjug150_0]
  rw [show 112 = 26 + 86 by decide, pluckerChunk_add, Nat.zero_add, endProjug150_1]
  rw [show 86 = 26 + 60 by decide, pluckerChunk_add, Nat.zero_add, endProjug150_2]
  rw [show 60 = 26 + 34 by decide, pluckerChunk_add, Nat.zero_add, endProjug150_3]
  rw [show 34 = 26 + 8 by decide, pluckerChunk_add, Nat.zero_add, endProjug150_4]
  exact endProjug150_5

theorem endProjstats077 : triStatsFast 77 22 22 7 = (8576, 375648, 115332) := by decide +kernel

private theorem endProjrank077_0 : triRankChunk 56 22 22 7 70 8 0 = 135878 := by decide +kernel
private theorem endProjrank077_1 : triRankChunk 56 22 22 7 8 0 135878 = 141968 := by decide +kernel
theorem endProjrank077 : triRankFastB 56 77 22 22 7 = 141968 := by
  apply triRankFastB_of_chunk
  rw [show 77 + 1 = 70 + 8 by decide, triRankChunk_add, Nat.zero_add, endProjrank077_0]
  exact endProjrank077_1

private def cML_endProjug151 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 92, 100, 107, 113, 118, 122, 125, 127]
private def rIL_endProjug151 : List ℕ := [1, 3, 7, 12, 18, 24, 31, 38, 46, 54, 63, 72, 82, 92, 103, 114, 126]
private theorem cMF_endProjug151 : cFastB 22 22 7 99 22 22 = 128 := by decide +kernel
private theorem root_endProjug151 : Nat.sqrt 128 = 11 := by decide +kernel
private theorem cm_endProjug151 : buildCMid 22 22 7 99 (nmin (77 + 1) 22) 0 = cML_endProjug151 := by decide +kernel
private theorem rl_endProjug151 : buildRInf 3 128 200 1 = rIL_endProjug151 := by decide +kernel
private theorem endProjug151_0 : pluckerChunk 77 22 22 7 99 3 11 cML_endProjug151 rIL_endProjug151 128 26 95 0 0 = (97768, 622073) := by decide +kernel
private theorem endProjug151_1 : pluckerChunk 77 22 22 7 99 3 11 cML_endProjug151 rIL_endProjug151 128 26 69 97768 622073 = (249153, 3710970) := by decide +kernel
private theorem endProjug151_2 : pluckerChunk 77 22 22 7 99 3 11 cML_endProjug151 rIL_endProjug151 128 26 43 249153 3710970 = (314325, 6626483) := by decide +kernel
private theorem endProjug151_3 : pluckerChunk 77 22 22 7 99 3 11 cML_endProjug151 rIL_endProjug151 128 26 17 314325 6626483 = (318294, 6883210) := by decide +kernel
private theorem endProjug151_4 : pluckerChunk 77 22 22 7 99 3 11 cML_endProjug151 rIL_endProjug151 128 17 0 318294 6883210 = (318294, 6883210) := by decide +kernel
theorem endProjug151 : pluckerUGFast 77 22 22 7 99 3 = (318294, 6883210) := by
  apply pluckerUGFast_of_chunk cMF_endProjug151 root_endProjug151 cm_endProjug151 rl_endProjug151
  rw [show 22 + 99 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, endProjug151_0]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, endProjug151_1]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, endProjug151_2]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, endProjug151_3]
  exact endProjug151_4

private def cML_endProjug152 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 44, 52, 60, 68, 76, 84, 92, 100, 107, 113, 118, 122, 125, 127]
private def rIL_endProjug152 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 60, 72, 85, 98, 112, 126]
private theorem cMF_endProjug152 : cFastB 22 22 7 99 22 22 = 128 := by decide +kernel
private theorem root_endProjug152 : Nat.sqrt 128 = 11 := by decide +kernel
private theorem cm_endProjug152 : buildCMid 22 22 7 99 (nmin (77 + 1) 22) 0 = cML_endProjug152 := by decide +kernel
private theorem rl_endProjug152 : buildRInf 7 128 200 1 = rIL_endProjug152 := by decide +kernel
private theorem endProjug152_0 : pluckerChunk 77 22 22 7 99 7 11 cML_endProjug152 rIL_endProjug152 128 26 95 0 0 = (91366, 956354) := by decide +kernel
private theorem endProjug152_1 : pluckerChunk 77 22 22 7 99 7 11 cML_endProjug152 rIL_endProjug152 128 26 69 91366 956354 = (224404, 4389225) := by decide +kernel
private theorem endProjug152_2 : pluckerChunk 77 22 22 7 99 7 11 cML_endProjug152 rIL_endProjug152 128 26 43 224404 4389225 = (271174, 6708517) := by decide +kernel
private theorem endProjug152_3 : pluckerChunk 77 22 22 7 99 7 11 cML_endProjug152 rIL_endProjug152 128 26 17 271174 6708517 = (271695, 6745155) := by decide +kernel
private theorem endProjug152_4 : pluckerChunk 77 22 22 7 99 7 11 cML_endProjug152 rIL_endProjug152 128 17 0 271695 6745155 = (271695, 6745155) := by decide +kernel
theorem endProjug152 : pluckerUGFast 77 22 22 7 99 7 = (271695, 6745155) := by
  apply pluckerUGFast_of_chunk cMF_endProjug152 root_endProjug152 cm_endProjug152 rl_endProjug152
  rw [show 22 + 99 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, endProjug152_0]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, endProjug152_1]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, endProjug152_2]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, endProjug152_3]
  exact endProjug152_4

theorem endProjstats078 : triStatsFast 93 27 27 9 = (15295, 810825, 254760) := by decide +kernel

private theorem endProjrank078_0 : triRankChunk 68 27 27 9 70 24 0 = 204509 := by decide +kernel
private theorem endProjrank078_1 : triRankChunk 68 27 27 9 24 0 204509 = 307829 := by decide +kernel
theorem endProjrank078 : triRankFastB 68 93 27 27 9 = 307829 := by
  apply triRankFastB_of_chunk
  rw [show 93 + 1 = 70 + 24 by decide, triRankChunk_add, Nat.zero_add, endProjrank078_0]
  exact endProjrank078_1

private def cML_endProjug153 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 135, 145, 154, 162, 169, 175, 180, 184, 187, 189]
private def rIL_endProjug153 : List ℕ := [1, 3, 7, 12, 19, 27, 36, 45, 55, 65, 76, 87, 99, 111, 124, 137, 151, 165, 180]
private theorem cMF_endProjug153 : cFastB 27 27 9 120 27 27 = 190 := by decide +kernel
private theorem root_endProjug153 : Nat.sqrt 190 = 13 := by decide +kernel
private theorem cm_endProjug153 : buildCMid 27 27 9 120 (nmin (93 + 1) 27) 0 = cML_endProjug153 := by decide +kernel
private theorem rl_endProjug153 : buildRInf 5 190 200 1 = rIL_endProjug153 := by decide +kernel
private theorem endProjug153_0 : pluckerChunk 93 27 27 9 120 5 13 cML_endProjug153 rIL_endProjug153 190 26 121 0 0 = (130200, 1035980) := by decide +kernel
private theorem endProjug153_1 : pluckerChunk 93 27 27 9 120 5 13 cML_endProjug153 rIL_endProjug153 190 26 95 130200 1035980 = (429881, 6742275) := by decide +kernel
private theorem endProjug153_2 : pluckerChunk 93 27 27 9 120 5 13 cML_endProjug153 rIL_endProjug153 190 26 69 429881 6742275 = (603431, 14371910) := by decide +kernel
private theorem endProjug153_3 : pluckerChunk 93 27 27 9 120 5 13 cML_endProjug153 rIL_endProjug153 190 26 43 603431 14371910 = (652142, 17633759) := by decide +kernel
private theorem endProjug153_4 : pluckerChunk 93 27 27 9 120 5 13 cML_endProjug153 rIL_endProjug153 190 26 17 652142 17633759 = (652261, 17644333) := by decide +kernel
private theorem endProjug153_5 : pluckerChunk 93 27 27 9 120 5 13 cML_endProjug153 rIL_endProjug153 190 17 0 652261 17644333 = (652261, 17644333) := by decide +kernel
theorem endProjug153 : pluckerUGFast 93 27 27 9 120 5 = (652261, 17644333) := by
  apply pluckerUGFast_of_chunk cMF_endProjug153 root_endProjug153 cm_endProjug153 rl_endProjug153
  rw [show 27 + 120 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, endProjug153_0]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, endProjug153_1]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, endProjug153_2]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, endProjug153_3]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, endProjug153_4]
  exact endProjug153_5

private def cML_endProjug154 : List ℕ := [1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 65, 75, 85, 95, 105, 115, 125, 135, 145, 154, 162, 169, 175, 180, 184, 187, 189]
private def rIL_endProjug154 : List ℕ := [1, 3, 7, 12, 19, 27, 37, 48, 61, 75, 90, 105, 121, 137, 154, 171, 189]
private theorem cMF_endProjug154 : cFastB 27 27 9 120 27 27 = 190 := by decide +kernel
private theorem root_endProjug154 : Nat.sqrt 190 = 13 := by decide +kernel
private theorem cm_endProjug154 : buildCMid 27 27 9 120 (nmin (93 + 1) 27) 0 = cML_endProjug154 := by decide +kernel
private theorem rl_endProjug154 : buildRInf 9 190 200 1 = rIL_endProjug154 := by decide +kernel
private theorem endProjug154_0 : pluckerChunk 93 27 27 9 120 9 13 cML_endProjug154 rIL_endProjug154 190 26 121 0 0 = (123420, 1475960) := by decide +kernel
private theorem endProjug154_1 : pluckerChunk 93 27 27 9 120 9 13 cML_endProjug154 rIL_endProjug154 190 26 95 123420 1475960 = (398585, 8057154) := by decide +kernel
private theorem endProjug154_2 : pluckerChunk 93 27 27 9 120 9 13 cML_endProjug154 rIL_endProjug154 190 26 69 398585 8057154 = (546213, 15305135) := by decide +kernel
private theorem endProjug154_3 : pluckerChunk 93 27 27 9 120 9 13 cML_endProjug154 rIL_endProjug154 190 26 43 546213 15305135 = (574836, 17337182) := by decide +kernel
private theorem endProjug154_4 : pluckerChunk 93 27 27 9 120 9 13 cML_endProjug154 rIL_endProjug154 190 26 17 574836 17337182 = (574836, 17337182) := by decide +kernel
private theorem endProjug154_5 : pluckerChunk 93 27 27 9 120 9 13 cML_endProjug154 rIL_endProjug154 190 17 0 574836 17337182 = (574836, 17337182) := by decide +kernel
theorem endProjug154 : pluckerUGFast 93 27 27 9 120 9 = (574836, 17337182) := by
  apply pluckerUGFast_of_chunk cMF_endProjug154 root_endProjug154 cm_endProjug154 rl_endProjug154
  rw [show 27 + 120 = 26 + 121 by decide, pluckerChunk_add, Nat.zero_add, endProjug154_0]
  rw [show 121 = 26 + 95 by decide, pluckerChunk_add, Nat.zero_add, endProjug154_1]
  rw [show 95 = 26 + 69 by decide, pluckerChunk_add, Nat.zero_add, endProjug154_2]
  rw [show 69 = 26 + 43 by decide, pluckerChunk_add, Nat.zero_add, endProjug154_3]
  rw [show 43 = 26 + 17 by decide, pluckerChunk_add, Nat.zero_add, endProjug154_4]
  exact endProjug154_5

theorem endProjstats079 : triStatsFast 62 17 17 6 = (4578, 160706, 48258) := w141stats059

theorem endProjrank079 : triRankFastB 45 62 17 17 6 = 61306 := w141rank059


end Koala7039.Projection

end BundlePiece23
